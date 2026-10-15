from pathlib import Path
import json,os,subprocess,time,hashlib,sys,re
p=Path(__file__).resolve().parent;run=p/'candidate-v2';binary=run/'cuda-tests'
assert json.loads((run/'BUILD_RESULT.json').read_text())['complete']
assert not (run/'GPU_RESULT.json').exists(),'No replay.'
config=json.loads((run/'PLAN.json').read_text())['gpu_plan'];sha=hashlib.sha256(binary.read_bytes()).hexdigest()
assert sha==json.loads((run/'BUILD_RESULT.json').read_text())['binaries'][0]['sha256']
start=time.monotonic_ns();deadline=start+config['fixed_outer_deadline_seconds']*10**9;events=[]
for name in config['tests']:
 remaining=(deadline-time.monotonic_ns())/10**9
 if remaining<=0:break
 before=time.monotonic_ns();logpath=run/(name.split('::')[-1]+'.log')
 env=dict(os.environ,RAYON_NUM_THREADS='2');env.pop('RUST_MIN_STACK',None)
 with logpath.open('w') as log:
  child=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','18,19',str(binary),'--ignored','--exact',name,'--nocapture','--test-threads=1'],stdout=log,stderr=subprocess.STDOUT,env=env)
  _,status,usage=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
 event=dict(test=name,exit=child.returncode,wall_ns=time.monotonic_ns()-before,peak_child_KiB=usage.ru_maxrss,one_actual_test='test result: ok. 1 passed;' in logpath.read_text(),log_sha256=hashlib.sha256(logpath.read_bytes()).hexdigest())
 events.append(event);(run/'GPU_PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(event),flush=True)
 if child.returncode or not event['one_actual_test'] or event['wall_ns']>config['per_unit_upper_ns']:break
result=dict(complete=len(events)==len(config['tests']) and all(e['exit']==0 and e['one_actual_test'] and e['wall_ns']<=config['per_unit_upper_ns'] for e in events),events=events,wall_ns=time.monotonic_ns()-start,peak_child_KiB=max((e['peak_child_KiB'] for e in events),default=0),binary_sha256=sha,binary_unchanged=hashlib.sha256(binary.read_bytes()).hexdigest()==sha,projection_ns=config['projection_ns'],fixed_deadline_seconds=config['fixed_outer_deadline_seconds'],per_unit_upper_ns=config['per_unit_upper_ns'],reservation_bytes=config['reservation_bytes'],scope='Four exact source-bound GPU controls on actual local4080Super through permitted host route, default stack; no full suite/performance run.')
(run/'GPU_RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);sys.exit(0 if result['complete'] else 1)
