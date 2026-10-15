from pathlib import Path
import json,subprocess,time,os,hashlib,re,sys
r=Path(sys.argv[1]).resolve();s=r/'source';root=Path('/home/b/Workspaces/holonics/.local/wt/canonical');manifest=json.loads((r/'SOURCE.json').read_text());source_hash=hashlib.sha256((r/'SOURCE.json').read_bytes()).hexdigest()
for name in ('MODULE_CLOSURE.json','MAIN_REMOVAL_REVIEW.json'):
 check=json.loads((r/name).read_text());assert check['complete'] and check['source_sha256']==source_hash,name
assert json.loads((r/'OWNER_REMOVAL_REVIEW.json').read_text())['complete'];assert not(r/'RESULT.json').exists()
def changed():return[n for n,h in manifest.items()if not(s/n).is_file() or hashlib.sha256((s/n).read_bytes()).hexdigest()!=h]
assert not changed()
build=['cargo','test','--locked','--offline','-p','holonics','--no-run','--message-format=json','--lib','--test','situated_passage','--test','joint_section_return','--test','joint_section_generation','--test','joint_stream_checkpoint','--test','reached_mode_construction','--example','athena_precision_stream']
tests=[('native_release','holonics','hnn::constitution::release::tests'),('native_pending_read','holonics','hnn::reference::map_release::tests'),('capture','holonics','hnn::reference::capture::'),('situated','situated_passage',''),('cold_receiving','holonics','hnn::tests::receiving::cold_'),('checkpoint','athena_precision_stream','atomic_checkpoint::tests::'),('bounded_migration','athena_precision_stream','bounded_map::tests::'),('passive_original','reached_mode_construction','refused_declaration_allocation_publishes_exactly_the_original_response'),('passive_capture','reached_mode_construction','situated_passive_mode_api_remains_callable_and_held_extension_captures_the_same_ordinary_successor'),('native_family_enclosures','holonics','bounded_source_families_consume_each_members_actual_native_feature_enclosure')]
plan=dict(fixed_deadline_seconds=360,projection_ns=350000000000,reservation_bytes=6442450944,cargo_jobs=1,cpus=[14,15,16,17],rayon_threads=4,basis='Final migration-caller composition over tested108 coherent90b923. Only four changed paths: private CLI+helper, checksum negativefixture, immutable meshgetter; all preexisting nativeoperationbodies byte-identical. Mainbc08348 preserved-passive/capture/situated/JoinA complete-source composition. Explicit build110s (prior largest77.26s); selected native/continuation/regression runtime120s; required Gate parts120s (observed check40.023s+lint48.168s+docs25.45s). Total350s under unchanged360s. Each Gate command retains90s guard; no old timed-out command replay to hide its receipt. Restored passive mode module/control is new required regression. No primary/device/performance. Baseline removal review and full module closure are prebuild guards.',build=build,tests=tests);(r/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
env=dict(os.environ,CARGO_BUILD_JOBS='1',RAYON_NUM_THREADS='4',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',CARGO_NET_OFFLINE='true',CARGO_TARGET_DIR=str(root/'.local/cuda-response-13dca/coherent-union/candidate-v2/target'))
start=time.monotonic_ns();events=[];bins={};runtime=0

def execute(phase,command,unit):
 remaining=min(unit,(360000000000-(time.monotonic_ns()-start))/10**9);assert remaining>0
 log=r/(phase+'.log');before=time.monotonic_ns();print(json.dumps(dict(event='start',phase=phase)),flush=True)
 with log.open('w')as out:
  p=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','14-17',*command],cwd=s,env=env,stdout=out,stderr=subprocess.STDOUT);_,status,usage=os.wait4(p.pid,0);p.returncode=os.waitstatus_to_exitcode(status)
 text=log.read_text();e=dict(phase=phase,command=command,exit=p.returncode,wall_ns=time.monotonic_ns()-before,peak_child_KiB=usage.ru_maxrss,passed_groups=[int(n)for n in re.findall(r'test result: ok\. (\d+) passed;',text)],log_sha256=hashlib.sha256(log.read_bytes()).hexdigest());events.append(e);(r/'PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(e),flush=True);return e,text

e,text=execute('build_binaries',build,110)
if e['exit']==0:
 for line in text.splitlines():
  try:a=json.loads(line)
  except ValueError:continue
  if a.get('reason')=='compiler-artifact'and a.get('executable')and a.get('profile',{}).get('test'):bins[a['target']['name']]=a['executable']
 assert set(name for _,name,_ in tests)<=bins.keys(),bins
 for phase,name,filter in tests:
  command=[bins[name]]+([filter]if filter else[])+['--test-threads=2'];e,_=execute(phase,command,45 if phase in ('native_release','native_pending_read','native_consolidation','prior_carry','adaptive','ordinary_response','reference_consolidation') else 30);runtime+=e['wall_ns']
  if not any(e['passed_groups']):e['refusal']='selected test must execute'
  if runtime>120000000000:e['refusal']='fixed aggregate runtime projection exceeded'
  if time.monotonic_ns()-start>240000000000:e['refusal']='build+runtime fixed240s partition exceeded'
  if e['exit']or'refusal'in e:break
 else:
  env['CARGO_BUILD_JOBS']='2';gates=[('gate_check',['cargo','check','--workspace','--all-targets']),('gate_lints',['cargo','clippy','-p','holonics','--all-targets','--','-D','clippy::disallowed_types','-D','clippy::disallowed_methods','-D','clippy::float_arithmetic']),('gate_docs',['env','RUSTC_BOOTSTRAP=1','cargo','test','-p','holonics','--doc'])];subprocess.run(['bash','tools/gate.sh','fixture-preflight'],cwd=s,check=True)
  for phase,command in gates:
   e,_=execute(phase,command,90)
   if e['exit']:break
complete=len(events)==len(tests)+4 and all(e['exit']==0 and'refusal'not in e for e in events)and not changed();result=dict(complete=complete,events=events,binaries={n:dict(path=p,sha256=hashlib.sha256(Path(p).read_bytes()).hexdigest())for n,p in bins.items()},wall_ns=time.monotonic_ns()-start,peak_child_KiB=max(e['peak_child_KiB']for e in events),source_sha256=source_hash,source_changed=changed(),projection_ns=plan['projection_ns'],fixed_deadline_seconds=360,build_runtime_partition_guard_seconds=240,scope='Final runnable migrationcaller/nativeJoinA/capture/passive union; 108 prior source-component controls bound by byte-identical original nativeoperationbodies,32 changed/affected executions and required Gate; no primary/device/performance/adoption');(r/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--topic','main-passive-JoinA-union-validator-terminal','--body',str(r/'RESULT.json')+' complete='+str(complete)],stdout=subprocess.DEVNULL);sys.exit(0 if complete else 1)
