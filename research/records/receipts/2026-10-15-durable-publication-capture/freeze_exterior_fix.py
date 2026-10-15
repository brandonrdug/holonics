from pathlib import Path
import json,hashlib,shutil,time,importlib.util
p=Path(__file__).resolve().parent;old=p/'candidate-v5';run=p/'candidate-v6';assert not run.exists();run.mkdir();shutil.copytree(old/'source',run/'source');manifest=json.loads((old/'SOURCE.json').read_text())
fixes={
'crates/holonics/examples/athena_precision_stream/atomic_checkpoint.rs': [('use std::fs::{self, File, OpenOptions};','#[allow(clippy::disallowed_types, reason = "filesystem handles belong only to this exterior complete-current sink")]\nuse std::fs::{self, File, OpenOptions};'),('clippy::disallowed_methods,\n    reason = "exterior whole-current atomic persistence and exact retry"','clippy::disallowed_methods, clippy::disallowed_types,\n    reason = "exterior whole-current atomic persistence and exact retry"')],
'crates/holonics/examples/athena_precision_stream/situated.rs':[('    clippy::disallowed_methods,','    clippy::disallowed_methods, clippy::disallowed_types,')],
'crates/holonics/examples/athena_precision_stream.rs':[('pub fn run_with_arithmetic_and_ack(', '#[allow(clippy::disallowed_methods, reason = "this exterior stream caller reads source files before passing exact native encodings through the owned publication/capture/ACK lifecycle")]\npub fn run_with_arithmetic_and_ack(')]}
for name,substitutions in fixes.items():
 target=run/'source'/name;text=target.read_text()
 for before,after in substitutions:assert text.count(before)==1,(name,before);text=text.replace(before,after,1)
 target.write_text(text);manifest[name]=hashlib.sha256(target.read_bytes()).hexdigest()
(run/'SOURCE.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
spec=importlib.util.spec_from_file_location('closure',p/'module_closure.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
positive=mod.verify(run/'source',manifest);assert positive['complete'],positive['unresolved']
name='crates/holonics/src/hnn/constitution.rs';negative=mod.verify(run/'source',manifest,{name:(run/'source'/name).read_text()+'\nmod release;\n'});assert not negative['complete'];assert any(e.get('module')=='release'for e in negative['unresolved'])
removed=dict(manifest);removed.pop('crates/holonics/src/hnn/encoding/passage.rs');omission=mod.verify(run/'source',removed);assert not omission['complete'];assert any(e.get('module')=='passage'for e in omission['unresolved'])
partial=json.loads((p/'candidate-v4/SOURCE.json').read_text());earlier=mod.verify(p/'candidate-v4/source',partial);assert not earlier['complete'];assert any(e.get('module')=='release'for e in earlier['unresolved'])
controls=dict(positive_source_edges=len(positive['declared_edges']),positive_generated_dependencies=len(positive['generated_includes']),added_release_declaration_refused=negative['unresolved'],omitted_new_untracked_module_refused=omission['unresolved'],historical_v4_incomplete_snapshot_refused=earlier['unresolved'],native_release_intentionally_excluded=True,native_release_declaration_also_excluded='mod release;'not in(run/'source'/name).read_text(),native_baseline='fully compiled immutableV3/V5 native source, exact unchanged hashes',source_sha256=hashlib.sha256((run/'SOURCE.json').read_bytes()).hexdigest())
assert controls['native_release_declaration_also_excluded'];(run/'CLOSURE_CONTROLS.json').write_text(json.dumps(controls,indent=2)+'\n')
pre=json.loads((old/'PREFLIGHT.json').read_text());pre.update(source_sha256=controls['source_sha256'],source_recipe='Immutable testedV5 source +EXACT3 documented exterior lint scopes only. Native JoinA release module AND declarations/callers deliberately excluded together. Complete419declared/literal source closure checked conservatively, generated outputs bound to build.rs+kernels.');pre['overlay_inputs']={n:manifest[n]for n in fixes};(run/'PREFLIGHT.json').write_text(json.dumps(pre,indent=2)+'\n')
a=json.loads((old/'ADMISSION.json').read_text());a.update(preceding_job_terminal=True,unix_ns=time.time_ns(),source_recipe=pre['source_recipe']);(run/'ADMISSION.json').write_text(json.dumps(a,indent=2)+'\n');print(json.dumps(controls,indent=2))
