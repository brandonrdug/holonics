#!/usr/bin/env python3
"""Portable driver only. Runtime owner supplies resource and lifetime guards."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import shutil
import sys
import tempfile
import subprocess
import time


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def verify(source, manifest):
    count = 0
    for line in Path(manifest).read_text().splitlines():
        expected, relative = line.split("  ", 1)
        assert digest(source / relative) == expected, relative
        count += 1
    return count


def census():
    result = {"meminfo": [x for x in Path('/proc/meminfo').read_text().splitlines()
                         if x.startswith(('MemTotal:', 'MemAvailable:', 'SwapFree:'))],
              "loadavg": Path('/proc/loadavg').read_text().strip()}
    for key, command in [
        ('gpu', ['nvidia-smi', '--query-gpu=name,uuid,memory.total,memory.free,memory.used,utilization.gpu', '--format=csv,noheader,nounits']),
        ('gpu_compute', ['nvidia-smi', '--query-compute-apps=pid,process_name,used_memory', '--format=csv,noheader,nounits'])]:
        p = subprocess.run(command, capture_output=True, text=True, timeout=10)
        result[key] = {"exit": p.returncode, "stdout": p.stdout, "stderr": p.stderr}
    return result


def readings(raw):
    result_lines = [x.split('PROFILE_RESULT ', 1)[1] for x in raw.splitlines()
                    if 'PROFILE_RESULT ' in x]
    assert len(result_lines) == 1, 'one complete profile result is required'
    line = result_lines[0]
    result = {key: int(value) for key, value in re.findall(r'(\w+)=(\d+)', line)}
    for field in ['setup_ns', 'fork_ns', 'consumer_ns', 'inclusive_ns', 'hops', 'members']:
        assert field in result, field
    result['VmHWM_bytes'] = int(re.search(r'VmHWM:\s*(\d+) kB', line).group(1)) * 1024
    result['VmRSS_bytes'] = int(re.search(r'VmRSS:\s*(\d+) kB', line).group(1)) * 1024
    result['hop_times_ns'] = ast.literal_eval(re.search(r'hop_times=(\[[^\]]*\])', line).group(1))
    opening = re.search(r'open_memory=Some\((\([^)]*\))\)', line)
    samples = ast.literal_eval(re.search(r' memory=(\[[^\]]*\])', line).group(1))
    result['device_open_free_total_bytes'] = ast.literal_eval(opening.group(1)) if opening else None
    result['device_after_call_free_total_bytes'] = samples
    if opening and samples:
        # Observed live delta, not a guaranteed transient/context-wide device peak.
        result['device_observed_live_delta_bytes'] = max(0, result['device_open_free_total_bytes'][0] - min(x[0] for x in samples))
    device = [x.split('PROFILE_DEVICE ', 1)[1] for x in raw.splitlines()
              if 'PROFILE_DEVICE ' in x]
    if device:
        assert len(device) == 1
        result['device_counters'] = {key: int(value) for key, value in re.findall(r'(\w+)=(\d+)', device[0])}
        result['device_stages'] = {key: int(value) for key, value in re.findall(r'(\w+): (\d+)', device[0])}
        result['device_raw'] = device[0]
    return result


def preflight(args):
    assert sys.platform.startswith('linux'), 'this benchmark uses Linux procfs/RSS units'
    assert Path('/proc/meminfo').is_file() and Path('/proc/self/status').is_file()
    assert shutil.which('nvidia-smi'), 'nvidia-smi must be available before a paid case starts'
    assert args.binary.is_file() and os.access(args.binary, os.X_OK)
    assert args.wall_budget_ns > 0
    helper = Path(__file__).resolve().with_name('child_measure.py')
    assert helper.is_file(), 'upload child_measure.py beside this driver'
    # Exercise the exact wrapper and telemetry path without numerical work.
    with tempfile.TemporaryDirectory(dir=args.out) as directory:
        telemetry = Path(directory) / 'dependency-preflight.json'
        probe = subprocess.run([sys.executable, str(helper), '--telemetry', str(telemetry),
                                '--', sys.executable, '-c', 'pass'],
                               capture_output=True, text=True, timeout=10)
        assert probe.returncode == 0, probe.stderr
        measured = json.loads(telemetry.read_text())
        assert measured['exit'] == 0 and measured['peak_child_RSS_bytes'] > 0
    listed = subprocess.run([str(args.binary), '--list'], capture_output=True, text=True, timeout=10)
    expected = 'hnn::conditional_columns::native_tests::cohort_profile::matched_physical_cohort_profile: test'
    assert listed.returncode == 0 and expected in listed.stdout, 'exact benchmark filter missing'
    return {'python': sys.version, 'python_executable': sys.executable,
            'child_wrapper_sha256': digest(helper), 'wrapper_probe': measured,
            'benchmark_filter_present': True, 'gnu_time_required': False}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--binary', type=Path, required=True)
    parser.add_argument('--cases-json', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--wall-budget-ns', type=int, required=True)
    args = parser.parse_args()
    args.source = args.source.resolve()
    args.binary = args.binary.resolve()
    args.out.mkdir(parents=True, exist_ok=False)
    cases = json.loads(args.cases_json.read_text())
    inputs = verify(args.source, args.manifest)
    binary_hash = digest(args.binary)
    try:
        dependency_preflight = preflight(args)
    except Exception as exc:
        dependency_preflight = {'outcome': 'FAILED', 'error': str(exc), 'cases_started': 0}
        (args.out / 'DEPENDENCY_PREFLIGHT.json').write_text(json.dumps(dependency_preflight, indent=2) + '\n')
        (args.out / 'SUMMARY.json').write_text(json.dumps({'outcome': 'INCOMPLETE', 'error': 'dependency preflight: ' + str(exc), 'cases': [], 'binary_sha256': binary_hash, 'source_inputs': inputs}, indent=2) + '\n')
        print('PROFILE_TERMINAL ' + json.dumps(dependency_preflight), flush=True)
        return 1
    (args.out / 'DEPENDENCY_PREFLIGHT.json').write_text(json.dumps(dependency_preflight, indent=2) + '\n')
    before = census()
    (args.out / 'BEFORE.json').write_text(json.dumps(before, indent=2) + '\n')
    start = time.monotonic_ns()
    results, groups = [], {}
    outcome, error = 'INCOMPLETE', None
    try:
        for number, case in enumerate(cases):
            assert case['arm'] in ['host', 'single', 'cohort']
            assert case['members'] > 0 and case['hops'] > 0 and case['width'] in [1, 2]
            assert case['unit_upper_ns'] > 0
            assert digest(args.binary) == binary_hash
            endpoint = (args.out / f'case-{number}-endpoint.txt').resolve()
            log = args.out / f'case-{number}.log'
            telemetry = (args.out / f'case-{number}-process.json').resolve()
            env = dict(os.environ, RUST_TEST_THREADS='1', RAYON_NUM_THREADS='1',
                       COHORT_PROFILE_ARM=case['arm'], COHORT_PROFILE_MEMBERS=str(case['members']),
                       COHORT_PROFILE_HOPS=str(case['hops']), COHORT_PROFILE_WIDTH=str(case['width']),
                       COHORT_PROFILE_DETAIL='1' if case.get('detail', False) else '0',
                       COHORT_PROFILE_ENDPOINT=str(endpoint))
            command = [sys.executable, str(Path(__file__).resolve().with_name('child_measure.py')),
                       '--telemetry', str(telemetry), '--', str(args.binary),
                       'hnn::conditional_columns::native_tests::cohort_profile::matched_physical_cohort_profile',
                       '--exact', '--include-ignored', '--test-threads=1', '--nocapture']
            unit_start = time.monotonic_ns()
            remaining = args.wall_budget_ns - (unit_start - start)
            assert remaining > 0, 'fixed outer budget exhausted'
            unit_budget = min(remaining, case['unit_upper_ns'])
            with log.open('x') as output:
                process = subprocess.Popen(command, cwd=args.source, env=env,
                                           stdout=output, stderr=subprocess.STDOUT, start_new_session=True)
                try:
                    exit_code = process.wait(timeout=unit_budget / 1_000_000_000)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=1)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
                    exit_code = 124
            elapsed = time.monotonic_ns() - unit_start
            raw = log.read_text()
            result = dict(case, exit=exit_code, wall_ns=elapsed, command=command,
                          log_sha256=digest(log), binary_sha256=binary_hash)
            results.append(result)
            assert exit_code == 0, f'case {number} exit {exit_code}'
            assert re.search(r'test result: ok\. 1 passed; 0 failed; 0 ignored;', raw), 'selected control did not execute'
            result['profile'] = readings(raw)
            result['endpoint_bytes'] = endpoint.stat().st_size
            result['endpoint_sha256'] = digest(endpoint)
            result['endpoint_path'] = str(endpoint)
            process_receipt = json.loads(telemetry.read_text())
            assert process_receipt['exit'] == exit_code
            result['whole_process_peak_RSS_bytes'] = process_receipt['peak_child_RSS_bytes']
            result['process_measurement_method'] = process_receipt['method']
            result['process_receipt_sha256'] = digest(telemetry)
            assert elapsed <= case['unit_upper_ns'], 'measured unit exceeds the frozen projection'
            key = (case['members'], case['hops'], case['width'], case.get('repetition', 0))
            if not case.get('detail', False):
                group = groups.setdefault(key, {})
                assert case['arm'] not in group, 'duplicate arm in one parity group'
                group[case['arm']] = endpoint
                if len(group) == 3:
                    assert group['host'].read_bytes() == group['single'].read_bytes() == group['cohort'].read_bytes(), 'exact endpoint mismatch'
                    result['complete_group_raw_parity'] = True
            with (args.out / 'RESULTS.jsonl').open('a') as f:
                f.write(json.dumps(result) + '\n')
            print('PROFILE_CASE_COMPLETED ' + json.dumps({k: result[k] for k in ['arm', 'members', 'hops', 'width', 'exit', 'wall_ns', 'endpoint_sha256']}), flush=True)
        assert all(len(g) == 3 for g in groups.values()), 'incomplete matched arm group'
        outcome = 'PASS'
    except Exception as exc:
        error = str(exc)
    finally:
        try:
            unchanged = verify(args.source, args.manifest) == inputs and digest(args.binary) == binary_hash
        except Exception as exc:
            unchanged, outcome = False, 'INCOMPLETE'
            error = (error or '') + '; final identity: ' + str(exc)
        try:
            after = census()
        except Exception as exc:
            after = {'census_error': str(exc)}
        summary = dict(outcome=outcome, error=error, source_inputs=inputs,
                       manifest_sha256=digest(args.manifest), binary_sha256=binary_hash,
                       measurement_driver_sha256=digest(__file__),
                       child_wrapper_sha256=digest(Path(__file__).resolve().with_name('child_measure.py')),
                       source_binary_unchanged=unchanged, measured_wall_ns=time.monotonic_ns() - start,
                       fixed_wall_budget_ns=args.wall_budget_ns, cases=results, after=after)
        (args.out / 'SUMMARY.json').write_text(json.dumps(summary, indent=2) + '\n')
        print('PROFILE_TERMINAL ' + json.dumps({k: summary[k] for k in ['outcome', 'error', 'source_binary_unchanged', 'measured_wall_ns']}), flush=True)
    return 0 if outcome == 'PASS' else 1


if __name__ == '__main__':
    raise SystemExit(main())
