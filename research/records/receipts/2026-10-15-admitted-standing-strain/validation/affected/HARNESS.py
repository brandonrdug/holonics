from pathlib import Path
import os,json,subprocess,time,hashlib,re,sys
r=Path(__file__).resolve().parent;p=r/'affected-v1';s=r/'source';root=Path('/home/b/Workspaces/holonics/.local/wt/canonical');h=lambda b:hashlib.sha256(b).hexdigest();assert json.loads((r/'RESULT.json').read_text())['complete'];scope=json.loads((r/'AFFECTED_TEST_LIST.json').read_text());m=json.loads((r/'SOURCE.json').read_text());assert all(h((s/n).read_bytes())==v for n,v in m.items());binary=scope['binary'];assert h(Path(binary['path']).read_bytes())==binary['sha256'];p.mkdir(exist_ok=False)
plan={'source_sha256':scope['source_sha256'],'scope_count':42,'groups':{k:len(v)for k,v in scope['groups'].items()},'projection_ns':120000000000,'fixed_guard_seconds':120,'basis':'First affected42 read on changed production; unmeasured native test workload uses explicit120s development partition, unchanged from focused runtime envelope; no new9/release replay.','reservation_bytes':4294967296,'cpus':[14,15,16,17],'test_threads':1};(p/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
available=int(next(l.split()[1]for l in Path('/proc/meminfo').read_text().splitlines()if l.startswith('MemAvailable:')))*1024;active=[]
for line in subprocess.check_output(['ps','-eo','pid,ppid,rss,comm,args'],text=True).splitlines()[1:]:
 parts=line.split(None,4)
 if len(parts)==5 and(parts[3]in['cargo','rustc']or parts[3].startswith('athena_precis')):active.append(line)
assert available>=plan['reservation_bytes']and not active,(available,active);(p/'ADMISSION.json').write_text(json.dumps({'unix_ns':time.time_ns(),'available_bytes':available,'active_compute_rows':active,'admitted':True},indent=2)+'\n');start=time.monotonic_ns();events=[]
for index,(prefix,names)in enumerate(scope['groups'].items()):
 cap=(120000000000-(time.monotonic_ns()-start))/10**9
 if cap<=0:break
 logpath=p/(str(index)+'.log');before=time.monotonic_ns();print(json.dumps({'event':'start','prefix':prefix,'tests':len(names)}),flush=True)
 with logpath.open('w')as log:
  child=subprocess.Popen(['timeout','--kill-after=5',str(cap)+'s','taskset','-c','14-17',binary['path'],prefix,'--nocapture','--test-threads=1'],cwd=s,stdout=log,stderr=subprocess.STDOUT);_,status,u=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
 text=logpath.read_text();passed=[int(n)for n in re.findall(r'test result: ok\. (\d+) passed;',text)];e={'prefix':prefix,'expected':len(names),'exit':child.returncode,'passed':passed,'wall_ns':time.monotonic_ns()-before,'peak_child_KiB':u.ru_maxrss,'log_sha256':h(logpath.read_bytes())};events.append(e);(p/'PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(e),flush=True)
 if e['exit']or passed!=[len(names)]:break
changed=[n for n,v in m.items()if h((s/n).read_bytes())!=v];result={'complete':len(events)==3 and all(e['exit']==0 and e['passed']==[e['expected']]for e in events)and not changed,'source_sha256':scope['source_sha256'],'source_changed':changed,'events':events,'passed':sum(sum(e['passed'])for e in events),'wall_ns':time.monotonic_ns()-start,'projection_ns':plan['projection_ns'],'fixed_guard_seconds':120,'peak_child_KiB':max(e['peak_child_KiB']for e in events),'new9_replayed':False,'primary_GPU_or_model_run':False};(p/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
for target in ['task01a13807-af4c-77c4-bd34-f3646b9d5007','task01a11863-55c8-76c0-9e04-e12f658610cd','task01a13dca-b2df-7257-a905-3fb48ab0f00a']:subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to',target,'--topic','action-strain-v5-affected42-terminal','--body',str(p/'RESULT.json')+' '+json.dumps(result)],stdout=subprocess.DEVNULL)
sys.exit(0 if result['complete']else 1)
