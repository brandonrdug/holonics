#!/usr/bin/env python3
"""Verify retained adaptive-map outputs only; never execute native machinery.

Inputs are an existing log, its runtime/config/source bindings, and the original
packet. Raw Faces, matrices, paths and classes are written ONLY to --private-out.
--public-out contains aggregate counts/orders, hashes and source-slice metadata.
This program does not import a compiler, predictor or subprocess interface.
"""
from pathlib import Path
from fractions import Fraction
import argparse
import hashlib
import json
import re
import time

F = Fraction

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def require(value, message):
    if not value:
        raise ValueError(message)

def dumpable(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {str(k): dumpable(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [dumpable(v) for v in value]
    return value

class Debug:
    """Small data-only parser for the exact Rust Debug values retained here."""
    token = re.compile(r'\s*(?:(-?\d+)|([A-Za-z_][A-Za-z_0-9]*(?:::[A-Za-z_][A-Za-z_0-9]*)*)|("(?:[^"\\]|\\.)*")|([{}\[\](),:]))')

    def __init__(self, text):
        self.tokens = []
        at = 0
        while at < len(text):
            if not text[at:].strip():
                break
            m = self.token.match(text, at)
            require(m is not None, 'unsupported retained Debug token')
            self.tokens.append(next(v for v in m.groups() if v is not None))
            at = m.end()
        self.i = 0

    def peek(self):
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def take(self, expected=None):
        x = self.peek()
        require(x is not None and (expected is None or x == expected), 'malformed retained Debug value')
        self.i += 1
        return x

    def seq(self, end):
        out = []
        while self.peek() != end:
            out.append(self.value())
            if self.peek() == end:
                break
            self.take(',')
        self.take(end)
        return out

    def value(self):
        x = self.take()
        if x == '[':
            return self.seq(']')
        if x == '(':
            return tuple(self.seq(')'))
        if x == '{':
            pairs = []
            while self.peek() != '}':
                key = self.value()
                self.take(':')
                val = self.value()
                pairs.append((key, val))
                if self.peek() == '}':
                    break
                self.take(',')
            self.take('}')
            return {'$map': pairs}
        if re.fullmatch(r'-?\d+', x):
            return int(x)
        if x.startswith('"'):
            return json.loads(x)
        if x in ('true', 'false', 'None'):
            return {'true': True, 'false': False, 'None': None}[x]
        if self.peek() == '(':
            self.take('(')
            return {'$type': x, '$args': self.seq(')')}
        if self.peek() == '{':
            self.take('{')
            out = {'$type': x}
            while self.peek() != '}':
                key = self.take()
                self.take(':')
                require(key not in out, 'duplicate Debug struct field')
                out[key] = self.value()
                if self.peek() == '}':
                    break
                self.take(',')
            self.take('}')
            if x == 'Ratio':
                return F(out['numer'], out['denom'])
            return out
        return {'$enum': x}

    @classmethod
    def parse(cls, text):
        parser = cls(text)
        result = parser.value()
        require(parser.peek() is None, 'unconsumed retained Debug value')
        return result


def fields(line, names):
    """Split ONLY known top-level labels from the fixed typed log format."""
    markers = [' ' + name + '=' for name in names]
    positions = [line.index(m) for m in markers]
    require(positions == sorted(positions), 'unexpected field ordering')
    return {
        name: line[pos + len(mark): positions[i + 1] if i + 1 < len(positions) else len(line)].strip()
        for i, (name, pos, mark) in enumerate(zip(names, positions, markers))
    }

def scalars(line):
    return dict(re.findall(r'\b([A-Za-z_][A-Za-z_0-9]*)=([^ ]+)', line))

def boolean(value):
    require(value in ('true', 'false'), 'missing boolean reading')
    return value == 'true'

def only(lines, prefix):
    selected = [s for s in lines if s.startswith(prefix)]
    require(len(selected) == 1, 'missing or repeated protocol event: ' + prefix)
    return selected[0]

def some(x):
    require(isinstance(x, dict) and x.get('$type') == 'Some' and len(x['$args']) == 1, 'expected Some payload')
    return x['$args'][0]

def leader(logits):
    real = logits[::2]
    top = max(real)
    return [i for i, x in enumerate(real) if x == top]

def cell_leader(face):
    keys = [(c['carry'], c['phase']) for c in face['cells']]
    top = max(keys)
    return [i for i, x in enumerate(keys) if x == top]

def gap(face):
    require(len(face['cells']) == 2 and face['grain'] > 0, 'code comparison requires binary positive grain')
    return F(face['cells'][0]['carry'] - face['cells'][1]['carry']) + F(face['cells'][0]['phase'] - face['cells'][1]['phase'], face['grain'])

def order_counts(orders):
    return {name: orders.count(name) for name in ['fixed_shorter', 'adaptive_shorter', 'equal']}

def total_order(orders):
    counts = order_counts(orders)
    if counts['fixed_shorter'] and not counts['adaptive_shorter']:
        return 'fixed_strictly_shorter'
    if counts['adaptive_shorter'] and not counts['fixed_shorter']:
        return 'adaptive_strictly_shorter'
    if counts['equal'] == len(orders):
        return 'equal'
    return 'mixed_cell_orders_total_unresolved'


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ['log', 'config', 'runtime-result', 'source-manifest', 'prior-packet', 'public-out', 'private-out']:
        ap.add_argument('--' + name, required=True, type=Path)
    ap.add_argument('--legacy-cells', required=True, type=Path)
    ap.add_argument('--legacy-code-order', required=True, type=Path)
    a = ap.parse_args()
    started = time.monotonic_ns()
    prior = a.prior_packet
    prior_index = json.loads((prior / 'INDEX.json').read_text())
    for row in prior_index:
        f = prior / row['path']
        require(sha(f) == row['sha256'] and f.stat().st_size == row['size'], 'prior packet byte mismatch')
    association = json.loads((prior / 'SOURCE_ASSOCIATION.json').read_text())
    cfg = json.loads(a.config.read_text())
    runtime = json.loads(a.runtime_result.read_text())
    require(sha(a.log) == association['private_exact_log_sha256'] == runtime['log_sha256'], 'original log binding mismatch')
    require(sha(a.config) == association['runtime_config_sha256'], 'original configuration binding mismatch')
    require(json.loads((prior / 'RESULT.json').read_text()) == runtime, 'original runtime metadata mismatch')
    require(runtime['exit'] == 0, 'native execution did not complete')
    for key in ['source_unchanged', 'inputs_unchanged', 'binary_unchanged', 'checkpoint_not_written']:
        require(runtime[key] is True, 'original runtime integrity check failed')
    require(sha(a.source_manifest) == cfg['source_manifest_sha256'] == association['diagnostic_source_sha256'], 'source manifest mismatch')
    manifest = json.loads(a.source_manifest.read_text())
    source = Path(cfg['cwd'])
    require(all(sha(source / n) == h for n, h in manifest.items()), 'frozen source mismatch')
    require(sha(cfg['binary']['path']) == cfg['binary']['sha256'] == association['binary_sha256'], 'custody binary mismatch')
    require(all(sha(n) == h for n, h in cfg['input_binding'].items()), 'original input binding mismatch')
    lines = a.log.read_text().splitlines()

    baseline_line = only(lines, 'adaptive_baseline ')
    bf = fields(baseline_line, ['original_R', 'fixed_R', 'adaptive_R'])
    bs = scalars(baseline_line[:baseline_line.index(' original_R=')])
    equality = boolean(bs['current_fixed_equals_historical_saved64'])
    adaptive_equal = boolean(bs['current_adaptive_equals_fixed'])
    # Check the ACTUAL printed equality; never assign the expected value to a summary.
    require(equality, 'runtime printed fixed/historical constitution inequality')
    require(not adaptive_equal, 'runtime printed no adaptive material difference')
    laws = {name: some(Debug.parse(bf[name + '_R'])) for name in ['original', 'fixed', 'adaptive']}
    codecs = {name: some(law['map_codec']) for name, law in laws.items()}
    meshes = {name: codec['mesh']['exponent'] for name, codec in codecs.items()}
    require(meshes['original'] == meshes['fixed'] and meshes['adaptive'] > meshes['fixed'], 'actual final law meshes do not refine the same installed codec')
    require(all(c['grain'] == codecs['original']['grain'] for c in codecs.values()), 'receiver grain changed')
    shapes = [(law['map']['rows'], law['map']['columns'], len(law['map']['entries'])) for law in laws.values()]
    require(len(set(shapes)) == 1 and shapes[0][0] * shapes[0][1] == shapes[0][2], 'incomplete original/fixed/adaptive map shapes')
    excluded = {'map', 'map_carry', 'map_codec'}
    nonmap_equal = {k: v for k, v in laws['fixed'].items() if k not in excluded} == {k: v for k, v in laws['adaptive'].items() if k not in excluded}
    require(nonmap_equal, 'post-native Gram/chart/phase/prior state differs between representations')
    def normal_carry(law):
        encoded = law['map_carry']
        require(encoded['$type'] == 'Carry' and len(encoded['$args']) == 1, 'unknown normal Map carry representation')
        return dict(encoded['$args'][0]['$map'])
    law_carry = {name: normal_carry(law) for name, law in laws.items()}
    full_map_balance = []
    for i, (coarse, fine) in enumerate(zip(laws['fixed']['map']['entries'], laws['adaptive']['map']['entries'])):
        full_map_balance.append(coarse + law_carry['fixed'].get(i, F(0)) - fine - law_carry['adaptive'].get(i, F(0)))
    require(not any(full_map_balance), 'parsed complete normal laws violate map-plus-carry conservation')
    control = scalars(only(lines, 'adaptive_control '))
    require(boolean(control['post_native_H_chart_phase_prior_same']) == nonmap_equal,
        'normal-state runtime print disagrees with parsed complete normal laws')
    require(boolean(control['map_plus_carry_same']) == (not any(full_map_balance)),
        'carry runtime print disagrees with parsed complete normal laws')

    stations = {}
    station_order = []
    station_names = ['native_logits', 'tree', 'combined_logits', 'native_face', 'combined_face', 'native_raw_leaders', 'native_cell_leaders', 'combined_raw_leaders', 'combined_cell_leaders']
    leader_checks = []
    for text in lines:
        if not text.startswith('adaptive_station '):
            continue
        head = scalars(text[:text.index(' native_logits=')])
        arm, j = head['arm'], int(head['j'])
        require(arm in ('fixed', 'adaptive') and (arm, j) not in stations, 'duplicate or foreign station record')
        rec = {name: Debug.parse(value) for name, value in fields(text, station_names).items()}
        for family in ['native', 'combined']:
            values, face = rec[family + '_logits'], rec[family + '_face']
            require(len(values) == 2 * len(face['cells']) and all(isinstance(x, F) for x in values), 'station shape mismatch')
            require(face['grain'] == codecs[arm]['grain'], 'station/receiver grain mismatch')
            r, c = leader(values), cell_leader(face)
            require(r == rec[family + '_raw_leaders'], 'raw leader print does not match actual logits')
            require(c == rec[family + '_cell_leaders'], 'cell leader print does not match actual cells')
            leader_checks.extend([True, True])
        stations[(arm, j)] = rec
        station_order.append((arm, j))
    fixed_indices = sorted(j for arm, j in stations if arm == 'fixed')
    adaptive_indices = sorted(j for arm, j in stations if arm == 'adaptive')
    # Four is the assigned aperture/protocol shape, not an observed outcome count.
    require(fixed_indices == adaptive_indices == list(range(4)), 'missing, reordered or extra four-station payload')
    n = len(fixed_indices)
    counts = {}
    for family in ['native', 'combined']:
        counts[family + '_faces_changed'] = sum(stations[('fixed', j)][family + '_face'] != stations[('adaptive', j)][family + '_face'] for j in fixed_indices)
        counts[family + '_phase_series_changed'] = sum(stations[('fixed', j)][family + '_face']['phases'] != stations[('adaptive', j)][family + '_face']['phases'] for j in fixed_indices)
        counts[family + '_grain_cell_pairs_changed'] = sum([(x['carry'], x['phase']) for x in stations[('fixed', j)][family + '_face']['cells']] != [(x['carry'], x['phase']) for x in stations[('adaptive', j)][family + '_face']['cells']] for j in fixed_indices)
        counts[family + '_normalized_grain_code_series_changed'] = sum(gap(stations[('fixed', j)][family + '_face']) != gap(stations[('adaptive', j)][family + '_face']) for j in fixed_indices)
        for kind in ['raw', 'cell']:
            counts[family + '_' + kind + '_station_leaders_changed'] = sum(stations[('fixed', j)][family + '_' + kind + '_leaders'] != stations[('adaptive', j)][family + '_' + kind + '_leaders'] for j in fixed_indices)
    counts['tree_faces_changed'] = sum(stations[('fixed', j)]['tree'] != stations[('adaptive', j)]['tree'] for j in fixed_indices)
    matched = scalars(only(lines, 'adaptive_matched_result '))
    for printed, computed in [('native_faces_changed', 'native_faces_changed'), ('combined_faces_changed', 'combined_faces_changed'), ('trees_changed', 'tree_faces_changed')]:
        require(int(matched[printed]) == counts[computed], 'runtime outcome count disagrees with full parsed Faces')

    deltas = {}
    for text in lines:
        if not text.startswith('adaptive_same_anchor '):
            continue
        head = scalars(text[:text.index(' delta_logits=')])
        j = int(head['j'])
        df = fields(text, ['delta_logits', 'direct_deltaW_times_carrier'])
        require(j in fixed_indices and j not in deltas, 'duplicate or foreign direct-delta record')
        payload = Debug.parse(df['delta_logits'])
        expected = [b - v for v, b in zip(stations[('fixed', j)]['native_logits'], stations[('adaptive', j)]['native_logits'])]
        require(len(payload) == len(expected) and payload == expected, 'logged delta differs from actual arm logits')
        require(boolean(df['direct_deltaW_times_carrier']), 'same-anchor runtime equation not passed')
        deltas[j] = payload
    require(sorted(deltas) == fixed_indices, 'incomplete same-anchor series')
    counts['readout_delta_payloads_checked'] = len(deltas)
    # deltaW*carrier itself is a successful bound runtime assertion; carriers are
    # not dumped. Here the printed delta is independently checked against both logits.

    rf = fields(only(lines, 'adaptive_reading '), ['map_refinements', 'charts', 'refined_channels', 'vanished', 'carry_before', 'carries', 'released'])
    rr = {k: Debug.parse(v) for k, v in rf.items()}
    fam = Debug.parse(only(lines, 'adaptive_family ').split('adaptive_family ', 1)[1])
    require(len(rr['map_refinements']) == 1, 'consumer expects one installed reached receiving map')
    mr = rr['map_refinements'][0]
    ring = mr['ring']
    require(fam['locus'] == {'$type': 'ReceivingMap', '$args': [ring]}, 'family/refinement receiver mismatch')
    extent = len(fam['requested_delta'])
    require(extent == len(fam['actual_delta']) == len(mr['native_delta']) == len(mr['native_carry']) == len(mr['proposed_carry']), 'incomplete map accounting extent')
    require(extent == shapes[0][2], 'normal-law and reported accounting shapes differ')
    landings = dict(mr['landed'])
    require(len(landings) == len(mr['landed']) and all(0 <= i < extent for i in landings), 'duplicate or foreign landing index')
    def carry_map(records):
        return {entry: value for locus, carrier, entry, value in records if locus == fam['locus'] and carrier == {'$enum': 'Map'}}
    before, after, released = [carry_map(rr[k]) for k in ['carry_before', 'carries', 'released']]
    balances, precision, additional = [], [], []
    for i in range(extent):
        # Do not invent a prior term: compute and report any native non-eta contribution.
        native_term = mr['native_delta'][i] + mr['native_carry'][i] + released.get(i, F(0)) - before.get(i, F(0)) - fam['requested_delta'][i]
        additional.append(native_term)
        balances.append(before.get(i, F(0)) + fam['requested_delta'][i] + native_term - fam['actual_delta'][i] - after.get(i, F(0)) - released.get(i, F(0)))
        precision.append(mr['native_carry'][i] - landings.get(i, F(0)) - after.get(i, F(0)))
        require(mr['native_delta'][i] + landings.get(i, F(0)) == fam['actual_delta'][i], 'native plus precision is not actual displacement')
        require(after.get(i, F(0)) == mr['proposed_carry'][i], 'proposed/final carry mismatch')
        require(laws['fixed']['map']['entries'][i] - laws['original']['map']['entries'][i] == mr['native_delta'][i], 'coarse native delta disagrees with actual map records')
        require(laws['adaptive']['map']['entries'][i] - laws['original']['map']['entries'][i] == fam['actual_delta'][i], 'final delta disagrees with actual map records')
        require(law_carry['fixed'].get(i, F(0)) == mr['native_carry'][i], 'coarse native carry disagrees with normal law')
        require(law_carry['adaptive'].get(i, F(0)) == after.get(i, F(0)), 'final carry disagrees with normal law')
    require(not any(balances + precision), 'map balance residual nonzero')
    stroke_groups, group = [], []
    contexts = []
    for text in lines:
        if text.startswith('adaptive_stroke i='):
            x = scalars(text)
            residual = int(x['new_q']) * F(x['new_unit']) - int(x['old_q']) * F(x['old_unit']) - F(x['landing'])
            require(residual == 0 and boolean(x['zero_release']), 'staged unit conversion failed')
            group.append(x)
        elif text.startswith('adaptive_stroke_context '):
            require(group and sorted(int(x['i']) for x in group) == list(range(extent)), 'incomplete or duplicate live stroke extent')
            ctx = {k: boolean(v) for k, v in scalars(text).items()}
            require(all(ctx.values()), 'staged context invariant failed')
            stroke_groups.append(group)
            contexts.append(ctx)
            group = []
    require(not group and len(stroke_groups) == mr['attempts'], 'staged attempts do not match charged attempts')
    require(sum(len(g) for g in stroke_groups) == mr['entries_split'], 'encoded extent charge mismatch')

    chart_prior = [some(v['prior']) for locus, v in rr['charts'] if locus == fam['locus'] and v.get('prior') is not None]
    require(len(chart_prior) == 1, 'missing original receiving prior reading')
    prior_move = chart_prior[0]
    publication = scalars(only(lines, 'adaptive_publication '))
    for key in ['one_original_comparison', 'one_native_response', 'one_commit', 'audit_not_requested', 'source_current_carry_unchanged']:
        require(boolean(publication[key]), 'publication protocol reading failed')
    cold = {}
    for text in lines:
        if text.startswith('adaptive_cold '):
            cs = scalars(text)
            arm = cs.pop('arm')
            require(arm in ('fixed', 'adaptive') and arm not in cold, 'duplicate or foreign cold record')
            cold[arm] = {k: boolean(v) if v in ('true', 'false') else int(v) for k, v in cs.items()}
            require(all(v is True for k, v in cold[arm].items() if k != 'prediction_repeats'), 'cold parity failed')
            require(cold[arm]['prediction_repeats'] == 0, 'unexpected warm prediction repeat')
    require(set(cold) == {'fixed', 'adaptive'}, 'incomplete cold arms')

    # Targets are read ONLY here, after all retained prediction payloads,
    # original successful result, custody and source assertions have been checked.
    future = scalars(only(lines, 'adaptive_future_source '))
    require(int(future['target_cells_supplied']) == int(future['family_traversals']) == 0,
        'future-source protocol reports target or family work')
    require(int(matched['future_targets']) == int(matched['family_traversals']) == 0,
        'matched protocol reports target or family work')
    argv = cfg['command']
    streams = [(Path(argv[1]), int(argv[2]), int(argv[3]))]
    for i, word in enumerate(argv):
        if word == '--append-source':
            streams.append((Path(argv[i + 1]), int(argv[i + 2]), int(argv[i + 3])))
    ordinal = int(future['existing_stream'])
    require(1 <= ordinal <= len(streams), 'future stream index outside bound input list')
    future_argument = int(argv[argv.index('--observe-boundaries') + 3])
    require(ordinal == future_argument, 'logged/configured future stream differs')
    source_file, seed_bytes, _ = streams[ordinal - 1]
    seed_bits = seed_bytes * 8
    require(seed_bits == int(future['seed_bits']), 'source seed extent differs')
    source_bytes = source_file.read_bytes()
    source_digest = hashlib.sha256(source_bytes).hexdigest()
    require(source_digest == cfg['input_binding'][str(source_file)], 'future source hash changed')
    bit_end = seed_bits + n
    require(len(source_bytes) * 8 >= bit_end, 'source lacks complete next actual aperture')
    actual = [(source_bytes[k // 8] >> (7 - k % 8)) & 1 for k in range(seed_bits, bit_end)]
    orders = {family: [] for family in ['native', 'combined', 'tree']}
    for j, target in zip(fixed_indices, actual):
        for family in ['native', 'combined']:
            g0 = gap(stations[('fixed', j)][family + '_face'])
            g1 = gap(stations[('adaptive', j)][family + '_face'])
            favorable = (g1 - g0) * (1 if target == 0 else -1)
            orders[family].append('adaptive_shorter' if favorable > 0 else 'fixed_shorter' if favorable < 0 else 'equal')
        p0 = stations[('fixed', j)]['tree']['probabilities'][target]
        p1 = stations[('adaptive', j)]['tree']['probabilities'][target]
        require(p0 > 0 and p1 > 0, 'finite executed tree class-code comparison requires positive masses')
        orders['tree'].append('adaptive_shorter' if p1 > p0 else 'fixed_shorter' if p1 < p0 else 'equal')

    legacy_cells = json.loads(a.legacy_cells.read_text())
    regenerated_cells = []
    for arm, j in station_order:
        record = stations[(arm, j)]
        native = record['native_face']
        combined = record['combined_face']
        nk = [c['carry'] * native['grain'] + c['phase'] for c in native['cells']]
        ck = [c['carry'] * combined['grain'] + c['phase'] for c in combined['cells']]
        regenerated_cells.append({'arm': arm, 'station': j, 'native_k': nk, 'combined_k': ck,
            'native_gap': nk[0] - nk[1], 'combined_gap': ck[0] - ck[1],
            'fibres': [str(c['fibre']) for c in native['cells'] + combined['cells']]})
    legacy_cells_equal = regenerated_cells == legacy_cells
    legacy_code = json.loads(a.legacy_code_order.read_text())
    legacy_classes_equal = legacy_code['actual_next_four_classes'] == actual
    legacy_orders_equal = all(legacy_code['code_orders'][family] == orders[family] for family in ['native', 'combined'])
    # Disagreement is evidence, never silently overwritten or forced to pass.
    legacy_agreement = {'station_cells_recomputed_equal': legacy_cells_equal,
        'future_classes_recomputed_equal': legacy_classes_equal,
        'future_orders_recomputed_equal': legacy_orders_equal}

    out = {
        'status': 'verifier completed; independent inspection pending',
        'native_reruns': 0,
        'verifier_source_sha256': sha(Path(__file__)),
        'bindings': {
            'prior_packet_INDEX_sha256': sha(prior / 'INDEX.json'),
            'original_log_sha256': sha(a.log),
            'original_runtime_config_sha256': sha(a.config),
            'original_runtime_result_sha256': sha(a.runtime_result),
            'diagnostic_source_manifest_sha256': sha(a.source_manifest),
            'source_inventory_files_checked': len(manifest),
            'custody_binary_sha256': cfg['binary']['sha256'],
            'input_bindings_checked': len(cfg['input_binding']),
        },
        'historical_equality': {
            'fixed_equals_historical_saved64': equality,
            'adaptive_equals_fixed': adaptive_equal,
            'basis': 'parsed actual runtime Constitution equality readings, tied to successful source-bound executable; not a new checkpoint reconstruction',
            'actual_original_fixed_adaptive_mesh_exponents': meshes,
            'receiver_grain': codecs['fixed']['grain'],
            'mislabelled_pre_substitution_coarse_mesh_not_used': True,
            'parsed_post_native_nonmap_normal_state_equal': nonmap_equal,
            'parsed_complete_map_plus_carry_entries_checked': len(full_map_balance),
            'parsed_complete_map_plus_carry_nonzero_residuals': sum(x != 0 for x in full_map_balance),
        },
        'station_shape': {'arms': sorted(cold), 'station_payloads': len(stations), 'stations_per_arm': n, 'leader_payloads_recomputed_and_checked': len(leader_checks)},
        'derived_later_counts': counts,
        'same_anchor': {'delta_payloads_recomputed_from_actual_logits': len(deltas), 'deltaW_times_carrier_basis': 'successful runtime assertions plus independently checked printed native differences; full carriers are not dumped'},
        'material': {
            'from_exponent': mr['from']['exponent'], 'to_exponent': mr['to']['exponent'],
            'levels': mr['levels'], 'landing_levels': mr['landing_levels'], 'attempts': mr['attempts'],
            'first_quadrance': mr['first_quadrance'], 'final_quadrance': mr['quadrance'],
            'excursion_squared': mr['excursion_squared'], 'withheld': mr['withheld'],
            'requested_nonzero_entries': sum(x != 0 for x in fam['requested_delta']),
            'native_landed_nonzero_entries': sum(x != 0 for x in mr['native_delta']),
            'final_landed_nonzero_entries': sum(x != 0 for x in fam['actual_delta']),
            'released_map_nonzero_entries': sum(x != 0 for x in released.values()),
            'exact_map_balance_residuals_checked': len(balances), 'nonzero_map_balance_residuals': sum(x != 0 for x in balances),
            'exact_precision_balance_residuals_checked': len(precision), 'nonzero_precision_balance_residuals': sum(x != 0 for x in precision),
            'additional_native_non_eta_terms_nonzero': sum(x != 0 for x in additional),
            'stroke_unit_conversions_checked': sum(len(g) for g in stroke_groups),
            'stroke_context_events_checked': len(contexts),
            'entries_split_charged': mr['entries_split'], 'metric_products_charged': mr['metric_products'], 'logical_helper_workspace_bits': mr['workspace_bits'],
            'requested_eta': fam['requested_step'], 'applied_eta': fam['applied_step'], 'metric_timing': fam['metric_timing'],
            'prior_move': prior_move,
        },
        'runtime_assertion_evidence': {'publication_events': sum(s.startswith('adaptive_publication ') for s in lines),
            'cold_events': len(cold), 'publication_reading': publication, 'cold_readings': cold,
            'source_future_and_matched_target_counts': {'future_target_cells': int(future['target_cells_supplied']), 'future_family_traversals': int(future['family_traversals']), 'matched_future_targets': int(matched['future_targets']), 'matched_family_traversals': int(matched['family_traversals'])},
            'status_basis': 'checked event presence/shape/values and original exit0; underlying assertions are inspected in frozen source, not independently repeated'},
        'actual_next_class_code': {
            'source_ordinal_one_based': ordinal, 'source_list_index_zero_based': ordinal - 1,
            'source_sha256': source_digest, 'source_length_bytes': len(source_bytes),
            'seed_bits': seed_bits, 'actual_bit_range_half_open': [seed_bits, bit_end], 'actual_class_count': len(actual),
            'source_path_and_classes_published': False,
            'target_read_stage': 'after checking all retained prediction records; no predictor or publication invoked',
            'orders_aggregate': {family: order_counts(v) for family, v in orders.items()},
            'total_order': {family: total_order(v) for family, v in orders.items()},
            'law': 'binary normalized mass has class-code log2(1+2^(other-target cell gap)); monotonicity gives exact order from attained grain cells; tree orders use exact executed probabilities',
            'scope': 'normalized grain class code; no numeric logarithm enclosure, population Scored code, physical phase loss or whole-family output claim',
        },
        'legacy_private_artifact_verification': {
            **legacy_agreement,
            'legacy_cells_sha256': sha(a.legacy_cells),
            'legacy_code_order_sha256': sha(a.legacy_code_order),
            'legacy_cells_match_original_packet_binding': sha(a.legacy_cells) == association['private_station_cells_sha256'],
            'legacy_code_order_match_original_packet_binding': sha(a.legacy_code_order) == association['private_future_class_code_order_sha256'],
            'prior_artifacts_modified': False,
        },
        'postprocessing_wall_ns': time.monotonic_ns() - started,
    }
    private = {'parsed_station_records': stations, 'parsed_laws': laws, 'parsed_map_refinement': mr, 'actual_future_classes': actual, 'per_station_code_orders': orders, 'source_path': str(source_file), 'original_source_binding': cfg['input_binding'][str(source_file)], 'derived_aggregate_result': out}
    # Tuple dictionary keys require an explicit stable private representation.
    private['parsed_station_records'] = [{'arm': arm, 'station': j, 'record': rec} for (arm, j), rec in sorted(stations.items())]
    a.private_out.write_text(json.dumps(dumpable(private), indent=2) + '\n')
    out['private_recomputed_payload_sha256'] = sha(a.private_out)
    a.public_out.write_text(json.dumps(dumpable(out), indent=2) + '\n')
    print(json.dumps({'status': out['status'], 'stations_checked': len(stations), 'counts': counts, 'orders': out['actual_next_class_code']['orders_aggregate'], 'totals': out['actual_next_class_code']['total_order'], 'verifier_sha256': out['verifier_source_sha256']}))

if __name__ == '__main__':
    main()
