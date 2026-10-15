from pathlib import Path
import json,os,subprocess,time,resource,hashlib,shutil,sys,re
p=Path(__file__).resolve().parent; run=p/'candidate-v2'; source=run/'source'
plan=json.loads((run/'PLAN.json').read_text())
admission=json.loads((run/'ADMISSION.json').read_text())
manifest_bytes=(run/'SOURCE.json').read_bytes(); manifest=json.loads(manifest_bytes)
assert admission['manifest_sha256']==hashlib.sha256(manifest_bytes).hexdigest()
assert admission['native_build_priority_released'] and admission['exact_native_scope_admitted']
def changed():return [n for n,h in manifest.items() if not (source/n).is_file() or hashlib.sha256((source/n).read_bytes()).hexdigest()!=h]
assert not changed()
assert not (run/'BUILD_RESULT.json').exists(), 'A launched validation is never replayed under the same scope.'
config=plan['cpu_plan']; env=dict(os.environ,CARGO_BUILD_JOBS='2',CARGO_TARGET_DIR=str(run/'target'),CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',RAYON_NUM_THREADS='4',CARGO_NET_OFFLINE='true')
start=time.monotonic_ns(); deadline=start+config['fixed_outer_deadline_seconds']*10**9;events=[];binaries=[]
for number,command in enumerate(config['commands']):
 remaining=(deadline-time.monotonic_ns())/10**9
 if remaining<=0:break
 phase=('required_gate' if command[0]=='bash' else ('cuda_tests_build' if '--message-format=json' in command else f'focused_{number:02}'))
 print(json.dumps(dict(event='start',phase=phase,elapsed_ns=time.monotonic_ns()-start)),flush=True)
 before=time.monotonic_ns(); logpath=run/(phase+'.log')
 with logpath.open('w') as log:
  child=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','14-17',*command],cwd=source,env=env,stdout=log,stderr=subprocess.STDOUT)
  _,status,usage=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
 text=logpath.read_text(); counts=[int(n) for n in re.findall(r'test result: ok\. (\d+) passed;',text)]
 event=dict(phase=phase,command=command,exit=child.returncode,wall_ns=time.monotonic_ns()-before,peak_child_KiB=usage.ru_maxrss,passed_groups=counts,log_sha256=hashlib.sha256(logpath.read_bytes()).hexdigest())
 if phase.startswith('focused_') and not any(counts):event['refusal']='focused test filter must execute actual tests'
 events.append(event);(run/'BUILD_PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(event),flush=True)
 if child.returncode or 'refusal' in event:break
 if phase=='cuda_tests_build':
  for line in text.splitlines():
   try:artifact=json.loads(line)
   except ValueError:continue
   if artifact.get('reason')=='compiler-artifact' and artifact.get('executable') and artifact.get('profile',{}).get('test'):
    original=Path(artifact['executable']);binary=run/'cuda-tests';shutil.copy2(original,binary);binaries.append(dict(kind='cuda_tests',sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),bytes=binary.stat().st_size))
  assert len(binaries)==1,binaries
result=dict(complete=len(events)==len(config['commands']) and all(e['exit']==0 and 'refusal' not in e for e in events),events=events,binaries=binaries,wall_ns=time.monotonic_ns()-start,peak_child_KiB=max((e['peak_child_KiB'] for e in events),default=0),source_manifest_sha256=hashlib.sha256(manifest_bytes).hexdigest(),source_changed=changed(),fixed_deadline_seconds=config['fixed_outer_deadline_seconds'],reservation_bytes=config['reservation_bytes'],projection_ns=config['projection_ns'],scope='One combined source validation: focused native/chart/carry/codec/passive join, CUDA test binary, required workspace/alltargets/lints/doctests Gate. No performance or primary replay.')
telemetry=(source/'crates/holonics-cuda/examples/athena_precision_stream_cuda.rs').read_text()
checks={'scope_names_gram_and_chart':'scope=prepared_local_gram_and_chart_certificates' in telemetry,'prints_existing_chart_timing':'last_chart_certificates={:?}' in telemetry and 'arithmetic.last_chart_timing()' in telemetry,'same_native_consumer':'native_consumer::run_with_arithmetic(&mut arithmetic)' in telemetry,'one_card_lifetime':telemetry.count('Card::open(0)?')==1 and telemetry.count('ResidentGram::new(&card)')==1,'telemetry_sha256':hashlib.sha256(telemetry.encode()).hexdigest()}
result['telemetry_structural_checks']=checks
result['complete']=result['complete'] and not result['source_changed'] and all(v for v in checks.values())
(run/'BUILD_RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
subprocess.run(['python3','/home/b/Workspaces/holonics/.local/wt/canonical/tools/agent_mailbox.py','send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--topic','cuda-exact20-combined-validator-terminal','--body','Actual terminal receipt at '+str(run/'BUILD_RESULT.json')+'; complete='+str(result['complete'])],stdout=subprocess.DEVNULL,check=False)
sys.exit(0 if result['complete'] else 1)
