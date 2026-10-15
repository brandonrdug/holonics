from pathlib import Path
import json,subprocess,time,os,hashlib,re,sys
r=Path(sys.argv[1]).resolve();s=r/'source';root=Path('/home/b/Workspaces/holonics/.local/wt/canonical');manifest=json.loads((r/'SOURCE.json').read_text());assert json.loads((r/'MODULE_CLOSURE.json').read_text())['complete'];assert not(r/'RESULT.json').exists()
def changed():return[n for n,h in manifest.items()if hashlib.sha256((s/n).read_bytes()).hexdigest()!=h]
assert not changed()
build=['cargo','test','--locked','--offline','-p','holonics','--no-run','--message-format=json','--lib','--test','situated_passage','--test','joint_section_return','--test','joint_section_generation','--test','joint_stream_checkpoint','--test','reached_mode_construction','--example','athena_precision_stream']
tests=[('interval','holonics','hnn::receiving::conditional'),('capture','holonics','hnn::reference::capture::'),('map_carry','holonics','hnn::tests::map_carry'),('situated','situated_passage',''),('cold_receiving','holonics','hnn::tests::receiving::cold_'),('checkpoint','athena_precision_stream','atomic_checkpoint::tests::'),('recorded_pending','holonics','hnn::tests::recording::a_held_recording_refuses_the_consumers_without_its_transport'),('consolidating_staged','holonics','held_publication_cold_continues_and_cannot_reuse_its_interval'),('partial_return_cold','joint_section_return','an_actual_section_acknowledges_its_prefix_and_cannot_compare_or_replay_it'),('joint_action_staged','joint_section_generation','actual_public_passage_and_return_produce_a_native_joint_action'),('joint_emission_pending','joint_section_generation','a_supported_complete_cold_restore_preserves_the_whole_family_before_generation'),('generated_checkpoint','joint_stream_checkpoint','a_generated_full_learning_checkpoint_keeps_the_next_native_future_and_its_own_authority'),('construction_pending_staged','reached_mode_construction','construction_captures_current_requests_and_refuses_corruption_or_conflicting_bases')]
plan=dict(fixed_deadline_seconds=300,affected_subguard_seconds=240,projection_ns=290000000000,reservation_bytes=4294967296,cargo_jobs=1,cpus=[14,15,16,17],rayon_threads=4,basis='Changed partition: explicit binary build110s upper (measured fullunit40.59s +normal lib and selectedtargets), direct test execution90s aggregate (situated4 measured25.70s; all13 groups retained under fixed30s EACH without compilation), Gate90s known upper89.20s. Total290s under same300s coreguard; affected build+selected7 still240s subguard. Cargo1 keeps only one measured<3GiB compiler active. No hidden postGate recompile in runtime units, no fullsuite/primary/device.',build=build,tests=tests);(r/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
env=dict(os.environ,CARGO_BUILD_JOBS='1',RAYON_NUM_THREADS='4',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',CARGO_NET_OFFLINE='true',CARGO_TARGET_DIR=str(root/'.local/cuda-response-13dca/coherent-union/candidate-v2/target'))
start=time.monotonic_ns();events=[];bins={};runtime=0

def execute(phase,command,unit):
 remaining=min(unit,(300000000000-(time.monotonic_ns()-start))/10**9);assert remaining>0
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
  command=[bins[name]]+([filter]if filter else[])+['--test-threads=2'];e,_=execute(phase,command,30);runtime+=e['wall_ns']
  if not any(e['passed_groups']):e['refusal']='selected test must execute'
  if runtime>90000000000:e['refusal']='fixed aggregate runtime projection exceeded'
  if time.monotonic_ns()-start>240000000000:e['refusal']='affected fixed240s subguard exceeded'
  if e['exit']or'refusal'in e:break
 else:execute('gate',['bash','tools/gate.sh'],90)
complete=len(events)==len(tests)+2 and all(e['exit']==0 and'refusal'not in e for e in events)and not changed();result=dict(complete=complete,events=events,binaries={n:dict(path=p,sha256=hashlib.sha256(Path(p).read_bytes()).hexdigest())for n,p in bins.items()},wall_ns=time.monotonic_ns()-start,peak_child_KiB=max(e['peak_child_KiB']for e in events),source_sha256=hashlib.sha256((r/'SOURCE.json').read_bytes()).hexdigest(),source_changed=changed(),projection_ns=plan['projection_ns'],fixed_deadline_seconds=300,affected_subguard_seconds=240,scope='same-source three joins+seven affected continuations+required Gate; explicit compile/direct-execution partition; no primary/device/performance');(r/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--topic','capture-final-validator-terminal','--body',str(r/'RESULT.json')+' complete='+str(complete)],stdout=subprocess.DEVNULL);sys.exit(0 if complete else 1)
