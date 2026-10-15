from pathlib import Path
import os,json,subprocess,time,hashlib,re,sys,signal
r=Path(__file__).resolve().parent;p=r/'gate-v1';s=r/'source';root=Path('/home/b/Workspaces/holonics/.local/wt/canonical');h=lambda b:hashlib.sha256(b).hexdigest();m=json.loads((r/'SOURCE.json').read_text());pin=h((r/'SOURCE.json').read_bytes());assert json.loads((r/'RESULT.json').read_text())['complete'];assert json.loads((r/'affected-v1/RESULT.json').read_text())['complete'];assert all(h((s/n).read_bytes())==v for n,v in m.items());p.mkdir(exist_ok=False)
basis={'check':34932000000,'guard-lints':48985000000,'guard-doctests':32373000000};plan={'source_sha256':pin,'command':['bash','tools/gate.sh'],'projection_ns':sum(basis.values()),'fixed_guard_seconds':117,'component_maxima_ns':basis,'reservation_bytes':4294967296,'cpus':[14,15,16,17],'cargo_jobs':1,'rayon_threads':4,'stop_on_component_forecast_miss':True,'scope':'Only required Gate check, alltargets lints, all77docs; no affected/release replay.'};(p/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
available=int(next(l.split()[1]for l in Path('/proc/meminfo').read_text().splitlines()if l.startswith('MemAvailable:')))*1024;raw=subprocess.check_output(['ps','-eo','pid,ppid,rss,comm,args'],text=True);active=[l for l in raw.splitlines()if any(c in ['cargo','rustc']or c.startswith('athena_precis')for c in l.split()[3:4])];assert available>=plan['reservation_bytes']and not active,(available,active);(p/'ADMISSION.json').write_text(json.dumps({'unix_ns':time.time_ns(),'available_bytes':available,'active_compute_rows':active,'admitted':True},indent=2)+'\n')
env=dict(os.environ,CARGO_BUILD_JOBS='1',RAYON_NUM_THREADS='4',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',CARGO_NET_OFFLINE='true',CARGO_TARGET_DIR=str(root/'.local/cuda-response-13dca/coherent-union/candidate-v2/target'));start=time.monotonic_ns();phases=[];refusal=None
child=subprocess.Popen(['timeout','--kill-after=5','117s','taskset','-c','14-17',*plan['command']],cwd=s,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,start_new_session=True,bufsize=1)
with(p/'gate.log').open('w')as log:
 for line in child.stdout:
  log.write(line);log.flush();match=re.search(r'gate (check|guard-lints|guard-doctests): (ok|FAILED) \((\d+) ms\)',line)
  if match:
   name,status,ms=match.groups();e={'phase':name,'status':status,'wall_ms':int(ms)};phases.append(e);print(json.dumps(e),flush=True)
   if int(ms)*1000000>basis[name]:
    refusal='component projection exceeded: '+name
    try:os.killpg(child.pid,signal.SIGTERM)
    except ProcessLookupError:pass
    break
 _,status,u=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
text=(p/'gate.log').read_text();passed=[int(n)for n in re.findall(r'test result: ok\. (\d+) passed;',text)];changed=[n for n,v in m.items()if h((s/n).read_bytes())!=v];result={'complete':child.returncode==0 and len(phases)==3 and all(e['status']=='ok'for e in phases)and passed==[77]and not changed and refusal is None,'exit':child.returncode,'source_sha256':pin,'source_changed':changed,'phases':phases,'doctests_passed':passed,'wall_ns':time.monotonic_ns()-start,'projection_ns':plan['projection_ns'],'fixed_guard_seconds':117,'peak_child_KiB':u.ru_maxrss,'refusal':refusal,'log_sha256':h((p/'gate.log').read_bytes()),'primary_or_actual8431_or_gpu_run':False};(p/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
for target in ['task01a13dca-b2df-7257-a905-3fb48ab0f00a','task01a11863-55c8-76c0-9e04-e12f658610cd','task01a13807-af4c-77c4-bd34-f3646b9d5007']:subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to',target,'--topic','action-strain-v5-required-Gate-terminal','--body',str(p/'RESULT.json')+' '+json.dumps(result)],stdout=subprocess.DEVNULL)
sys.exit(0 if result['complete']else 1)
