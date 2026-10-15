from pathlib import Path
import json,os,subprocess,time,hashlib,re,sys,shutil
r=Path(__file__).resolve().parent;s=r/'source';root=Path('<canonical>');h=lambda b:hashlib.sha256(b).hexdigest();manifest=json.loads((r/'SOURCE.json').read_text());pin=h((r/'SOURCE.json').read_bytes());assert json.loads((r/'MODULE_CLOSURE.json').read_text())['complete'];assert not(r/'RESULT.json').exists();assert all(h((s/n).read_bytes())==v for n,v in manifest.items())
plan={'source_sha256':pin,'projection_ns':171694887077,'fixed_guard_seconds':172,'build_projection_ns':102779224490,'small_controls_projection_ns':8915662587,'new_authentic_width_development_guard_ns':60000000000,'basis':'Two measured library compiler materializations at51389612245ns each cover libtest+normal-library/example; prior larger41 direct controls8915662587ns; one unmeasured authentic-width cost read has fixed60s development partition. No actual8431 replay.','reservation_bytes':4294967296,'cpus':[14,15,16,17],'cargo_jobs':1,'rayon_threads':4,'scope':'Compile/test only: native small mathematical controls, authenticated-width synthetic carry, native cold/capture/foreign and CLI migration/atomic controls. Optimized build/Gate are separate remaining work.'};(r/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
env=dict(os.environ,CARGO_BUILD_JOBS='1',RAYON_NUM_THREADS='4',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',CARGO_NET_OFFLINE='true',CARGO_TARGET_DIR=str(root/'.local/cuda-response-13dca/coherent-union/candidate-v2/target'));start=time.monotonic_ns();events=[];binaries={};small_ns=0

def execute(phase,command,cap,profile=False):
 remaining=min(cap,(172000000000-(time.monotonic_ns()-start))/10**9);assert remaining>0;before=time.monotonic_ns();print(json.dumps(dict(event='start',phase=phase)),flush=True);runenv=dict(env)
 if profile:runenv['HOLONICS_MIGRATION_PROFILE']='1'
 with(r/(phase+'.log')).open('w')as log:
  child=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','14-17',*command],cwd=s,env=runenv,stdout=log,stderr=subprocess.STDOUT);_,status,u=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
 text=(r/(phase+'.log')).read_text();e=dict(phase=phase,command=command,exit=child.returncode,wall_ns=time.monotonic_ns()-before,peak_child_KiB=u.ru_maxrss,passed=[int(n)for n in re.findall(r'test result: ok\. (\d+) passed;',text)],log_sha256=h((r/(phase+'.log')).read_bytes()));events.append(e);(r/'PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(e),flush=True);return e,text

e,text=execute('focused_build',['cargo','test','--locked','--offline','-p','holonics','--lib','--example','athena_precision_stream','--no-run','--message-format=json'],103)
if e['exit']==0:
 for line in text.splitlines():
  try:a=json.loads(line)
  except ValueError:continue
  if a.get('reason')=='compiler-artifact'and a.get('executable')and a.get('profile',{}).get('test'):binaries[a['target']['name']]=a['executable']
 assert 'holonics'in binaries and'athena_precision_stream'in binaries
 controls=[('small_native_release','holonics',['hnn::constitution::release::tests','--skip','authentic_width_migration']),('authentic_width','holonics',['authentic_width_migration_keeps_exact_signed_parts_and_skips_fine_gram_carries','--nocapture']),('native_pending','holonics',['hnn::reference::map_release::tests']),('native_capture','holonics',['hnn::reference::capture::']),('foreign_checksum','holonics',['a_checkpoint_is_refused_onto_foreign_material_and_when_damaged']),('cli_migration','athena_precision_stream',['bounded_map::tests::']),('atomic_checkpoint','athena_precision_stream',['atomic_checkpoint::tests::'])]
 for phase,name,args in controls:
  cap=60 if phase=='authentic_width'else max(0.1,(8915662587-small_ns)/10**9)
  e,text=execute(phase,[binaries[name],*args,'--test-threads=1'],cap,phase=='authentic_width')
  if phase!='authentic_width':small_ns+=e['wall_ns']
  if not any(e['passed']):e['refusal']='selected control must execute'
  if phase=='authentic_width':
   lines=[line for line in text.splitlines()if line.startswith('migration_profile fixture=')];reading={'source_sha256':pin,'phase_result':e,'output':lines,'fixture':'Constructively canonical synthetic authenticated-width metadata only; not actual8431 migration'};(r/'FIRST_WIDTH_OUTCOME.json').write_text(json.dumps(reading,indent=2)+'\n')
   msg=json.dumps(reading)
   for target in ['task01a13dca-b2df-7257-a905-3fb48ab0f00a','task01a11863-55c8-76c0-9e04-e12f658610cd','codex','task01a130a8-d83c-71fe-a42d-2c4e570f502c']:subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to',target,'--topic','migration-authentic-width-first-actual-control-result','--body',msg],stdout=subprocess.DEVNULL)
  if e['exit']or'refusal'in e:break
changed=[n for n,v in manifest.items()if h((s/n).read_bytes())!=v];complete=len(events)==8 and all(e['exit']==0 and'refusal'not in e for e in events)and not changed;result={'complete':complete,'source_sha256':pin,'source_changed':changed,'events':events,'binaries':binaries,'focused_controls_passed':sum(sum(e['passed'])for e in events),'wall_ns':time.monotonic_ns()-start,'projection_ns':plan['projection_ns'],'fixed_guard_seconds':172,'peak_child_KiB':max(e['peak_child_KiB']for e in events),'private_model_or_checkpoint_opened_or_changed':False,'actual8431_or_primary_or_gpu_run':False};(r/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--topic','migration-focused-validator-terminal','--body',str(r/'RESULT.json')+' complete='+str(complete)],stdout=subprocess.DEVNULL);sys.exit(0 if complete else 1)
