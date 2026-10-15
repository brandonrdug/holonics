from pathlib import Path
import json,subprocess,os,time,hashlib,re,resource,sys
run=Path(sys.argv[1]).resolve();source=run/'source';root=Path('/home/b/Workspaces/holonics/.local/wt/canonical')
manifest=json.loads((run/'SOURCE.json').read_text());assert json.loads((run/'ADMISSION.json').read_text())['root_single_compiler_authorized']
def changed():return[n for n,h in manifest.items() if hashlib.sha256((source/n).read_bytes()).hexdigest()!=h]
closure=json.loads((run/'MODULE_CLOSURE.json').read_text());assert closure['complete'] and closure['source_sha256']==hashlib.sha256((run/'SOURCE.json').read_bytes()).hexdigest()
assert not changed();assert not (run/'RESULT.json').exists()
base=['cargo','test','--locked','--offline','-p','holonics']
commands=[('interval',base+['--lib','hnn::receiving::conditional','--','--test-threads=2']),('capture',base+['--lib','hnn::reference::capture::','--','--test-threads=2']),('map_carry',base+['--lib','hnn::tests::map_carry','--','--test-threads=2']),('situated',base+['--test','situated_passage','--','--test-threads=2']),('cold_receiving',base+['--lib','hnn::tests::receiving::cold_','--','--test-threads=2']),('checkpoint',base+['--example','athena_precision_stream','atomic_checkpoint::tests::','--','--test-threads=2']),('gate',['bash','tools/gate.sh'])]
plan=dict(fixed_deadline_seconds=300,projection_ns=286000000000,reservation_bytes=4294967296,cpus=[14,15,16,17],cargo_jobs=2,rayon_threads=4,basis='New combined workload: prior full native compile71210837991ns; interval allowance30s,capture20s,affected Map10s,situated measured28614595204ns,cold controls10s,exterior example25s,Gate known maximum89198832359ns. Total rounded upper286s, fixed300s guard. Single compiler batch against identical pinned source, no native storage dependency/primary/performance/device replay.',commands=commands)
(run/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
env=dict(os.environ,CARGO_BUILD_JOBS='2',RAYON_NUM_THREADS='4',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',CARGO_NET_OFFLINE='true',CARGO_TARGET_DIR=str(root/'.local/cuda-response-13dca/coherent-union/candidate-v2/target'))
start=time.monotonic_ns();events=[]
for phase,command in commands:
 remaining=(plan['fixed_deadline_seconds']*10**9-(time.monotonic_ns()-start))/10**9
 if remaining<=0:break
 print(json.dumps(dict(event='start',phase=phase,elapsed_ns=time.monotonic_ns()-start)),flush=True)
 before=time.monotonic_ns();log=run/(phase+'.log')
 with log.open('w') as output:
  child=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','14-17',*command],cwd=source,env=env,stdout=output,stderr=subprocess.STDOUT)
  _,status,usage=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
 text=log.read_text();counts=[int(n) for n in re.findall(r'test result: ok\. (\d+) passed;',text)]
 event=dict(phase=phase,command=command,exit=child.returncode,wall_ns=time.monotonic_ns()-before,peak_child_KiB=usage.ru_maxrss,passed_groups=counts,log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
 if phase!='gate' and not any(counts):event['refusal']='focused tests must actually execute'
 events.append(event);(run/'PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(event),flush=True)
 if child.returncode or 'refusal' in event:break
result=dict(complete=len(events)==len(commands) and all(e['exit']==0 and 'refusal' not in e for e in events),source_sha256=hashlib.sha256((run/'SOURCE.json').read_bytes()).hexdigest(),source_changed=changed(),events=events,wall_ns=time.monotonic_ns()-start,peak_child_KiB=max(e['peak_child_KiB'] for e in events),fixed_deadline_seconds=300,projection_ns=plan['projection_ns'],scope='source-coherent capture+situtated lifecycle+interval numerical controls and affected native cold/carry tests then aggregate Gate; JoinA storage binding later; no primary/performance/device run')
result['complete']=result['complete'] and not result['source_changed'];(run/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--topic','capture-situated-interval-validator-terminal','--body',str(run/'RESULT.json')+' complete='+str(result['complete'])],stdout=subprocess.DEVNULL)
sys.exit(0 if result['complete'] else 1)
