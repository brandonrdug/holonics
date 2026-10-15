from pathlib import Path
import json,os,subprocess,time,hashlib,shutil,re,sys
p=Path(__file__).resolve().parent;run=p/'candidate-v2'
log=(run/'focused_00.log').read_text();match=re.search(r'Running unittests src/lib.rs \(([^)]+)\)',log);assert match
original=Path(match.group(1));binary=run/'native-tests';shutil.copy2(original,binary);sha=hashlib.sha256(binary.read_bytes()).hexdigest()
config=dict(binary_sha256=sha,binary_bytes=binary.stat().st_size,binary_origin='Exact executable named in completed source-bound focused_00 log; copied unchanged after Gate. Source d537074e before/after remains unchanged.',source_manifest_sha256='d537074eb81e705437bd4f08a3854d0f6c4905b174cbc3e7b9e082f6540e84b4',tests=['hnn::constitution::consolidation::','hnn::reference::consolidation::'],expected_passes=[18,11],per_unit_upper_ns=[146086252,3257010154],projection_ns=3403096406,fixed_deadline_seconds=4,reservation_bytes=536870912,affinity=[14,15,16,17],partition_change='Late cargo wrapper was incomplete exit124 because it tried to recompile after Gate. Directly consume already compiled immutable same-source native test binary; no compile/Gate replay. This narrower4s read does not raise original240s guard or erase failed wrapper; original whole admission elapsed is not claimed within240s.')
(run/'DIRECT_JOINS_CONFIG.json').write_text(json.dumps(config,indent=2)+'\n');assert not (run/'DIRECT_JOINS_RESULT.json').exists()
start=time.monotonic_ns();deadline=start+4*10**9;events=[];env=dict(os.environ,RAYON_NUM_THREADS='4');env.pop('RUST_MIN_STACK',None)
for i,name in enumerate(config['tests']):
 remaining=(deadline-time.monotonic_ns())/10**9
 if remaining<=0:break
 before=time.monotonic_ns();lp=run/f'direct_join_{i}.log'
 with lp.open('w') as log:
  child=subprocess.Popen(['timeout','--kill-after=1',str(remaining)+'s','taskset','-c','14-17',str(binary),name,'--nocapture','--test-threads=2'],stdout=log,stderr=subprocess.STDOUT,env=env)
  _,status,usage=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
 event=dict(filter=name,exit=child.returncode,wall_ns=time.monotonic_ns()-before,peak_child_KiB=usage.ru_maxrss,expected_passes=config['expected_passes'][i],actual_expected_count=f"test result: ok. {config['expected_passes'][i]} passed;" in lp.read_text(),log_sha256=hashlib.sha256(lp.read_bytes()).hexdigest());events.append(event);print(json.dumps(event),flush=True)
 if child.returncode or not event['actual_expected_count'] or event['wall_ns']>config['per_unit_upper_ns'][i]:break
result=dict(complete=len(events)==2 and all(e['exit']==0 and e['actual_expected_count'] for e in events),events=events,wall_ns=time.monotonic_ns()-start,peak_child_KiB=max((e['peak_child_KiB'] for e in events),default=0),fixed_deadline_seconds=4,projection_ns=config['projection_ns'],binary_sha256=sha,binary_unchanged=hashlib.sha256(binary.read_bytes()).hexdigest()==sha,scope=config['partition_change'])
(run/'DIRECT_JOINS_RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);sys.exit(0 if result['complete'] else 1)
