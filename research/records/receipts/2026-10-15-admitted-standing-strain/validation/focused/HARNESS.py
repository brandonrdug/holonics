from pathlib import Path
import json,os,subprocess,time,hashlib,re,sys
r=Path(__file__).resolve().parent;s=r/'source';root=Path('/home/b/Workspaces/holonics/.local/wt/canonical');h=lambda b:hashlib.sha256(b).hexdigest();m=json.loads((r/'SOURCE.json').read_text());pin=h((r/'SOURCE.json').read_bytes());assert json.loads((r/'MODULE_CLOSURE.json').read_text())['complete'];assert all(h((s/n).read_bytes())==v for n,v in m.items());assert not(r/'RESULT.json').exists()
plan={'source_sha256':pin,'owner_manifest_sha256':'18e9ac4174e629a5798b0583cc01b9d3ac26da29bb03b121fe49b01583544026','build_projection_ns':75351430667,'build_fixed_guard_seconds':76,'new_controls_projection_ns':120000000000,'new_controls_fixed_guard_seconds':120,'whole_projection_ns':195351430667,'whole_fixed_guard_seconds':196,'basis':'Largest retained prior combined lib/example materialization75351430667ns bounds this libtest-only compile; new9 controls keep the same fixed120s runtime guard explicitly requested by source owner. Source failures stop the lane; no raises or passed-work replay.','reservation_bytes':4294967296,'cpus':[14,15,16,17],'cargo_jobs':1,'rayon_threads':4,'scope':'Compile exact528 source then6lower+3consumer tests only. Existing affected tests and required Gate remain conditional on success. No live source/primary/GPU/model access.'};(r/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
env=dict(os.environ,CARGO_BUILD_JOBS='1',RAYON_NUM_THREADS='4',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',CARGO_NET_OFFLINE='true',CARGO_TARGET_DIR=str(root/'.local/cuda-response-13dca/coherent-union/candidate-v2/target'));start=time.monotonic_ns();events=[];binary=None;diagnostics=[]

def send(topic,body):
 for target in ['task01a13807-af4c-77c4-bd34-f3646b9d5007','task01a11863-55c8-76c0-9e04-e12f658610cd','task01a13dca-b2df-7257-a905-3fb48ab0f00a']:
  subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to',target,'--topic',topic,'--body',body],stdout=subprocess.DEVNULL)

def execute(phase,cmd,cap):
 remaining=min(cap,(196000000000-(time.monotonic_ns()-start))/10**9);assert remaining>0;before=time.monotonic_ns();print(json.dumps({'event':'start','phase':phase}),flush=True)
 with(r/(phase+'.log')).open('w')as log:
  child=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','14-17',*cmd],cwd=s,env=env,stdout=log,stderr=subprocess.STDOUT);_,st,u=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(st)
 text=(r/(phase+'.log')).read_text();e={'phase':phase,'command':cmd,'exit':child.returncode,'wall_ns':time.monotonic_ns()-before,'peak_child_KiB':u.ru_maxrss,'passed':[int(n)for n in re.findall(r'test result: ok\. (\d+) passed;',text)],'log_sha256':h((r/(phase+'.log')).read_bytes())};events.append(e);(r/'PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(e),flush=True);return e,text

e,text=execute('libtest_compile',['cargo','test','--locked','--offline','-p','holonics','--lib','--no-run','--message-format=json'],76)
for line in text.splitlines():
 try:a=json.loads(line)
 except ValueError:continue
 if a.get('reason')=='compiler-message'and a.get('message',{}).get('level')=='error':diagnostics.append(a['message'])
 if a.get('reason')=='compiler-artifact'and a.get('executable')and a.get('profile',{}).get('test')and a['target']['name']=='holonics':binary=a['executable']
(r/'COMPILE_DIAGNOSTICS.json').write_text(json.dumps({'source_sha256':pin,'compile':e,'errors':diagnostics},indent=2)+'\n')
send('action-strain-first-compile-diagnostics',str(r/'COMPILE_DIAGNOSTICS.json')+' '+json.dumps({'source':pin,'phase':e,'errors':[d.get('rendered',d.get('message'))for d in diagnostics]}))
if e['exit']==0:
 assert binary is not None;runtime_start=time.monotonic_ns()
 for phase,filter in [('lower_owner6','hnn::constitution::response::strain::tests'),('same_issued3','hnn::reference::local_response::strain::tests')]:
  remaining=(120000000000-(time.monotonic_ns()-runtime_start))/10**9
  if remaining<=0:break
  e,text=execute(phase,[binary,filter,'--nocapture','--test-threads=1'],remaining)
  if e['exit']or not any(e['passed']):
   send('action-strain-focused-control-failure',str(r/(phase+'.log'))+' SOURCE='+pin+' '+json.dumps(e)+'\n'+text[-14000:]);break
changed=[n for n,v in m.items()if h((s/n).read_bytes())!=v];complete=len(events)==3 and all(e['exit']==0 for e in events)and sum(sum(e['passed'])for e in events)==9 and not changed;result={'complete':complete,'source_sha256':pin,'owner_manifest_sha256':plan['owner_manifest_sha256'],'source_changed':changed,'events':events,'libtest_binary':binary,'compiler_errors':len(diagnostics),'controls_passed':sum(sum(e['passed'])for e in events),'wall_ns':time.monotonic_ns()-start,'projection_ns':plan['whole_projection_ns'],'fixed_guard_seconds':196,'peak_child_KiB':max(e['peak_child_KiB']for e in events),'existing_affected_or_Gate_run':False,'primary_GPU_or_private_model_run':False};(r/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);send('action-strain-focused-validator-terminal',str(r/'RESULT.json')+' '+json.dumps(result));sys.exit(0 if complete else 1)
