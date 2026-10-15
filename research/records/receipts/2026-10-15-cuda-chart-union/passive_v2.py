from pathlib import Path
import json,os,subprocess,time,hashlib,shutil,re,sys
p=Path(__file__).resolve().parent;run=p/'candidate-v2'
assert json.loads((run/'BUILD_RESULT.json').read_text())['complete'] and json.loads((run/'DIRECT_JOINS_RESULT.json').read_text())['complete']
match=re.search(r'Running tests/reached_mode_construction.rs \(([^)]+)\)',(run/'focused_06.log').read_text());assert match
original=Path(match.group(1));binary=run/'mode-tests';shutil.copy2(original,binary);sha=hashlib.sha256(binary.read_bytes()).hexdigest()
name='actual_passive_growth_excites_new_motion_and_keeps_the_complete_cold_future'
config=dict(test=name,binary_sha256=sha,binary_bytes=binary.stat().st_size,source_manifest_sha256='d537074eb81e705437bd4f08a3854d0f6c4905b174cbc3e7b9e082f6540e84b4',projection_ns=34122376987,fixed_deadline_seconds=35,reservation_bytes=4294967296,affinity=[14,15,16,17],scope='First explicit run of existing public ignored passive-publication/cold-future fixture on this union. Default mode group passed6 and deliberately ignored this1. Direct source-bound mode test binary, no Cargo rebuild/Gate/performance/primary run. Initial35s guard derives from measured34122376987ns, not an increased prior deadline. Original240s process receipt and late wrapper timeout stay unchanged; this is a separate bounded functional read, no claim that whole admitted wall elapsed fits240s.')
(run/'PASSIVE_CONFIG.json').write_text(json.dumps(config,indent=2)+'\n');assert not (run/'PASSIVE_RESULT.json').exists()
start=time.monotonic_ns();logpath=run/'passive.log';env=dict(os.environ,RAYON_NUM_THREADS='4');env.pop('RUST_MIN_STACK',None)
with logpath.open('w') as log:
 child=subprocess.Popen(['timeout','--kill-after=1','35s','taskset','-c','14-17',str(binary),'--ignored','--exact',name,'--nocapture','--test-threads=1'],stdout=log,stderr=subprocess.STDOUT,env=env)
 _,status,usage=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
wall=time.monotonic_ns()-start;result=dict(complete=child.returncode==0 and 'test result: ok. 1 passed;' in logpath.read_text() and wall<=config['projection_ns'],exit=child.returncode,wall_ns=wall,peak_child_KiB=usage.ru_maxrss,binary_sha256=sha,binary_unchanged=hashlib.sha256(binary.read_bytes()).hexdigest()==sha,one_actual_test='test result: ok. 1 passed;' in logpath.read_text(),log_sha256=hashlib.sha256(logpath.read_bytes()).hexdigest(),projection_ns=config['projection_ns'],fixed_deadline_seconds=35,scope=config['scope'])
(run/'PASSIVE_RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);sys.exit(0 if result['complete'] else 1)
