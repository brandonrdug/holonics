from pathlib import Path
import json,os,subprocess,time,hashlib,re,sys,shutil
r=Path(__file__).resolve().parent;s=r/'source';root=Path('<canonical>');m=json.loads((r/'SOURCE.json').read_text());pin=hashlib.sha256((r/'SOURCE.json').read_bytes()).hexdigest();assert json.loads((r/'MODULE_CLOSURE.json').read_text())['complete'];assert not(r/'RESULT.json').exists()
tests=[('legacy_same_material','hnn::constitution::release::tests::pre_release_opening_identity_restores_only_the_same_exact_legacy_material'),('foreign_and_damaged','hnn::tests::executed::a_checkpoint_is_refused_onto_foreign_material_and_when_damaged'),('carried_state_checksum','hnn::tests::executed::a_continuing_state_carries_the_receptions_end_inside_its_check'),('declared_resonator_identity','hnn::tests::resonator_deposit::the_quartic_gain_is_deposited_saved_and_counted_in_its_declared_family'),('capture_current','hnn::reference::capture::'),('bounded_pending','hnn::reference::map_release::tests'),('consolidating_cold','held_publication_cold_continues_and_cannot_reuse_its_interval')]
plan=dict(source_sha256=pin,fixed_guard_seconds=240,projection_ns=234689597719,reservation_bytes=4294967296,cpus=[14,15,16,17],cargo_jobs=1,rayon_threads=4,basis=dict(same_libtest_build_ns=51389612245,larger_prior41_direct_controls_ns=8915662587,same_affected_test_lints_ns=47169440551,latest_largest_optimized_build_ns=127214882336),tests=tests,scope='One focused compatibility regression/affected native restore/checksum/material/capture controls, library-test guard lints and optimized CLI refresh over Git794444e5+native two-path335c42 patch. No model/checkpoint body read or write, source replay, primary, GPU or broad suite.');(r/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
env=dict(os.environ,CARGO_BUILD_JOBS='1',RAYON_NUM_THREADS='4',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',CARGO_NET_OFFLINE='true',CARGO_TARGET_DIR=str(root/'.local/cuda-response-13dca/coherent-union/candidate-v2/target'));start=time.monotonic_ns();events=[];binaries={};runtime=0

def execute(phase,command,cap):
 remaining=min(cap,(240000000000-(time.monotonic_ns()-start))/10**9);assert remaining>0;before=time.monotonic_ns();print(json.dumps(dict(event='start',phase=phase)),flush=True)
 with(r/(phase+'.log')).open('w')as log:
  child=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','14-17',*command],cwd=s,env=env,stdout=log,stderr=subprocess.STDOUT);_,st,u=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(st)
 text=(r/(phase+'.log')).read_text();e=dict(phase=phase,command=command,exit=child.returncode,wall_ns=time.monotonic_ns()-before,peak_child_KiB=u.ru_maxrss,passed=[int(n)for n in re.findall(r'test result: ok\. (\d+) passed;',text)],log_sha256=hashlib.sha256((r/(phase+'.log')).read_bytes()).hexdigest());events.append(e);(r/'PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(e),flush=True);return e,text

e,text=execute('focused_libtest_build',['cargo','test','--locked','--offline','-p','holonics','--lib','--no-run','--message-format=json'],110)
if e['exit']==0:
 for line in text.splitlines():
  try:a=json.loads(line)
  except ValueError:continue
  if a.get('reason')=='compiler-artifact'and a.get('executable')and a.get('profile',{}).get('test')and a['target']['name']=='holonics':binaries['holonics']=a['executable']
 assert 'holonics'in binaries
 for phase,filter in tests:
  e,_=execute(phase,[binaries['holonics'],filter,'--test-threads=2'],30);runtime+=e['wall_ns']
  if not any(e['passed']):e['refusal']='selected focused control must execute'
  if runtime>8915662587:e['refusal']='focused direct-control partition exceeds fixed measured larger-workload projection'
  if e['exit']or'refusal'in e:break
 else:
  e,_=execute('affected_test_lints',['cargo','clippy','-p','holonics','--lib','--tests','--','-D','clippy::disallowed_types','-D','clippy::disallowed_methods','-D','clippy::float_arithmetic'],90)
  if e['exit']==0:
   e,text=execute('optimized_cli_build',['cargo','build','--locked','--offline','--release','-p','holonics','--example','athena_precision_stream','--message-format=json'],180)
   if e['exit']==0:
    for line in text.splitlines():
     try:a=json.loads(line)
     except ValueError:continue
     if a.get('reason')=='compiler-artifact'and a.get('executable')and a['target']['name']=='athena_precision_stream':binaries['athena_precision_stream']=a['executable']
    assert 'athena_precision_stream'in binaries
changed=[n for n,h in m.items()if hashlib.sha256((s/n).read_bytes()).hexdigest()!=h];complete=len(events)==len(tests)+3 and all(e['exit']==0 and'refusal'not in e for e in events)and not changed;custody={};(r/'binaries').mkdir()
for name,path in binaries.items():
 t=r/'binaries'/name;shutil.copy2(path,t);custody[name]=dict(path=str(t),sha256=hashlib.sha256(t.read_bytes()).hexdigest(),bytes=t.stat().st_size)
result=dict(complete=complete,source_sha256=pin,source_changed=changed,events=events,binaries=custody,wall_ns=time.monotonic_ns()-start,projection_ns=plan['projection_ns'],fixed_guard_seconds=240,peak_child_KiB=max(e['peak_child_KiB']for e in events),direct_controls_wall_ns=runtime,primary_or_gpu_run=False,model_or_checkpoint_changed=False,scope=plan['scope']);(r/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--topic','opening-identity-focused-refresh-terminal','--body',str(r/'RESULT.json')+' complete='+str(complete)],stdout=subprocess.DEVNULL);sys.exit(0 if complete else 1)
