from pathlib import Path
import json,os,subprocess,time,hashlib,sys
p=Path(__file__).resolve().parent;run=p/'candidate-v2';source=run/'source'
assert json.loads((run/'BUILD_RESULT.json').read_text())['complete']
plan=json.loads((run/'CODEC_ADDENDUM_PLAN.json').read_text())
plan['per_unit_upper_ns']=plan['known_measured_maxima_ns']
plan['physical_scope']='The default mode target passed6 with1 intentionally ignored. An optional explicit physical fixture was not admitted: its34122376987ns maximum plus requested codec3403096406ns no longer fit the conservative original deadline when this sequential phase was ready. It is UNPERFORMED; no deadline reset or acceptance transfer.'
plan['remaining_before_start_ns']=plan['conservative_deadline_unix_ns']-time.time_ns()
assert plan['remaining_before_start_ns']>=sum(plan['per_unit_upper_ns']),plan
(run/'JOINS_PLAN.json').write_text(json.dumps(plan,indent=2)+'\n');assert not (run/'JOINS_RESULT.json').exists()
env=dict(os.environ,CARGO_BUILD_JOBS='2',CARGO_TARGET_DIR=str(run/'target'),CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',RAYON_NUM_THREADS='4',CARGO_NET_OFFLINE='true');env.pop('RUST_MIN_STACK',None)
start=time.monotonic_ns();events=[]
for i,command in enumerate(plan['commands']):
 remaining=(plan['conservative_deadline_unix_ns']-time.time_ns())/10**9
 if remaining<=0:break
 logpath=run/f'join_{i}.log';before=time.monotonic_ns()
 with logpath.open('w') as log:
  child=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','14-17',*command],cwd=source,env=env,stdout=log,stderr=subprocess.STDOUT)
  _,status,usage=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
 event=dict(command=command,exit=child.returncode,wall_ns=time.monotonic_ns()-before,peak_child_KiB=usage.ru_maxrss,expected_passes=plan['expected_passes'][i],actual_expected_count=f"test result: ok. {plan['expected_passes'][i]} passed;" in logpath.read_text(),log_sha256=hashlib.sha256(logpath.read_bytes()).hexdigest(),known_unit_upper_ns=plan['per_unit_upper_ns'][i]);events.append(event);print(json.dumps(event),flush=True)
 if child.returncode or not event['actual_expected_count'] or event['wall_ns']>event['known_unit_upper_ns']:break
result=dict(complete=len(events)==len(plan['commands']) and all(e['exit']==0 and e['actual_expected_count'] and e['wall_ns']<=e['known_unit_upper_ns'] for e in events),events=events,wall_ns=time.monotonic_ns()-start,peak_child_KiB=max((e['peak_child_KiB'] for e in events),default=0),completed_before_original_conservative_deadline=time.time_ns()<=plan['conservative_deadline_unix_ns'],fixed_original_cpu_guard_seconds=240,no_guard_raise=True,scope='Sequential remaining affected physical/codec joins in identical cached target after Gate; original deadline anchored before main run, not reset.')
(run/'JOINS_RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);sys.exit(0 if result['complete'] else 1)
