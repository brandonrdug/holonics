from pathlib import Path
import json,os,subprocess,time,hashlib,re,sys
r=Path(__file__).resolve().parent;s=r/'source';root=Path('/home/b/Workspaces/holonics/.local/wt/canonical');manifest=json.loads((r/'SOURCE.json').read_text());source_hash=hashlib.sha256((r/'SOURCE.json').read_bytes()).hexdigest();association=json.loads((r/'PRODUCTION_ASSOCIATION.json').read_text());assert association['complete']and association['source_sha256']==source_hash
assert json.loads((r/'MODULE_CLOSURE.json').read_text())['complete'];assert json.loads((r/'MAIN_REMOVAL_REVIEW.json').read_text())['complete'];assert not(r/'RESULT.json').exists()
# This is a new explicit runnable-artifact workload; no failed validation guard
# is enlarged and no completed 108-control/native/Gate partition is replayed.
plan=dict(source_sha256=source_hash,fixed_guard_seconds=240,projection_ns=224222407772,reservation_bytes=4294967296,cpus=[14,15,16,17],cargo_jobs=1,rayon_threads=4,basis={'targeted_test_build_upper_ns':79600249148,'new_reader_control_prior_ns':271766536,'affected_test_lints_upper_ns':30178342396,'optimized_cli_build_upper_ns':114172049692},scope='Exact final nativeV5/consumerV2: compile+execute stronger serialized-pending B control, lint new cfg(test) source, then build optimized runnable CLI. Prior682 required Gate32/77 +unchanged-production-token association retained. No primary/GPU/performance or whole-library replay.');(r/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n');env=dict(os.environ,CARGO_BUILD_JOBS='1',RAYON_NUM_THREADS='4',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',CARGO_NET_OFFLINE='true',CARGO_TARGET_DIR=str(root/'.local/cuda-response-13dca/coherent-union/candidate-v2/target'));start=time.monotonic_ns();events=[];binaries={}
def execute(phase,command,cap,projection):
 remaining=min(cap,(240000000000-(time.monotonic_ns()-start))/10**9);assert remaining>0;before=time.monotonic_ns();print(json.dumps(dict(event='start',phase=phase)),flush=True)
 with(r/(phase+'.log')).open('w')as log:
  p=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','14-17',*command],cwd=s,env=env,stdout=log,stderr=subprocess.STDOUT);_,st,u=os.wait4(p.pid,0);p.returncode=os.waitstatus_to_exitcode(st)
 text=(r/(phase+'.log')).read_text();wall=time.monotonic_ns()-before;e=dict(phase=phase,command=command,exit=p.returncode,wall_ns=wall,projection_ns=projection,peak_child_KiB=u.ru_maxrss,passed=[int(n)for n in re.findall(r'test result: ok\. (\d+) passed;',text)],log_sha256=hashlib.sha256((r/(phase+'.log')).read_bytes()).hexdigest());events.append(e);(r/'PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(e),flush=True);return e,text
build=['cargo','test','--locked','--offline','-p','holonics','--lib','--no-run','--message-format=json'];e,text=execute('stronger_test_build',build,110,79600249148)
if e['exit']==0:
 for line in text.splitlines():
  try:a=json.loads(line)
  except ValueError:continue
  if a.get('reason')=='compiler-artifact'and a.get('executable')and a.get('profile',{}).get('test')and a['target']['name']=='holonics':binaries['holonics']=a['executable']
 assert 'holonics'in binaries
 e,_=execute('serialized_pending_native_B',[binaries['holonics'],'hnn::reference::map_release::tests','--test-threads=2'],10,271766536)
 if e['exit']==0 and e['passed']==[2]:
  e,_=execute('affected_test_lints',['cargo','clippy','-p','holonics','--lib','--tests','--','-D','clippy::disallowed_types','-D','clippy::disallowed_methods','-D','clippy::float_arithmetic'],90,30178342396)
  if e['exit']==0:
   e,text=execute('optimized_cli_build',['cargo','build','--locked','--offline','--release','-p','holonics','--example','athena_precision_stream','--message-format=json'],180,114172049692)
   if e['exit']==0:
    for line in text.splitlines():
     try:a=json.loads(line)
     except ValueError:continue
     if a.get('reason')=='compiler-artifact'and a.get('executable')and a['target']['name']=='athena_precision_stream':binaries['athena_precision_stream']=a['executable']
    assert 'athena_precision_stream'in binaries
changed=[n for n,h in manifest.items()if hashlib.sha256((s/n).read_bytes()).hexdigest()!=h];complete=len(events)==4 and all(e['exit']==0 for e in events)and events[1]['passed']==[2]and not changed;custody={}
(r/'binaries').mkdir()
import shutil
for name,path in binaries.items():
 t=r/'binaries'/name;shutil.copy2(path,t);custody[name]=dict(path=str(t),sha256=hashlib.sha256(t.read_bytes()).hexdigest(),bytes=t.stat().st_size)
result=dict(complete=complete,source_sha256=source_hash,source_changed=changed,events=events,binaries=custody,wall_ns=time.monotonic_ns()-start,projection_ns=plan['projection_ns'],fixed_guard_seconds=240,peak_child_KiB=max(e['peak_child_KiB']for e in events),no_primary_or_device_run=True,scope=plan['scope']);(r/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--topic','final-nativeV5-runnable-build-terminal','--body',str(r/'RESULT.json')+' complete='+str(complete)],stdout=subprocess.DEVNULL);sys.exit(0 if complete else 1)
