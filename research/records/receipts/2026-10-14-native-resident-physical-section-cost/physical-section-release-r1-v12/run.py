from pathlib import Path
import fcntl,hashlib,json,os,resource,subprocess,time,re,math
D=Path(__file__).resolve().parent; B=Path('/home/b/Workspaces/holonics'); config=json.loads((D/'CONFIG.json').read_text()); W=Path(config['source_root']); start=time.monotonic_ns()
def extent(): return {k:hashlib.sha256((W/k).read_bytes()).hexdigest() for k in config['source']}
f=(B/'.local/codex-lean-run.lock').open('r');fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1]);assert (cg/'memory.max').read_text().strip()==str(config['ceiling_bytes'])
before=extent();assert before==config['source']
binaries=[p for p in (Path(config['target'])/'release/deps').glob('holonics_cuda-*') if p.is_file() and p.suffix=='' and os.access(p,os.X_OK)];assert len(binaries)==1,binaries
binary=binaries[0]; binary_sha=hashlib.sha256(binary.read_bytes()).hexdigest();results=[]; rc=0
for case in config['cases']:
 name='r'+str(case['repetition'])+'-m'+str(case['matches'])+'-'+case['arm'];endpoint=D/(name+'.endpoint');log_path=D/(name+'.log')
 env=dict(os.environ,RAYON_NUM_THREADS='4',RUST_TEST_THREADS='1',NATIVE_PHYSICAL_PROFILE_ARM=case['arm'],NATIVE_PHYSICAL_PROFILE_MATCHES=str(case['matches']),NATIVE_PHYSICAL_PROFILE_ENDPOINT=str(endpoint))
 command=[str(binary),'--exact','hnn::conditional_columns::native_tests::native_physical_section_inclusive_profile','--ignored','--nocapture','--test-threads=1']
 upper=config['per_case_upper_ns'];remaining=config['deadline_ms']*1000000-(time.monotonic_ns()-start);allowed=min(upper,remaining)
 if allowed<=0:rc=124;break
 unit_start=time.monotonic_ns()
 with log_path.open('x') as log:
  p=subprocess.Popen(['/usr/bin/timeout','--kill-after=5',str(allowed//1000000000)+'.'+str(allowed%1000000000).zfill(9)+'s',*command],cwd=W,env=env,stdout=log,stderr=subprocess.STDOUT);rc=p.wait()
 wall=time.monotonic_ns()-unit_start
 item={**case,'name':name,'exit':rc,'process_wall_ns':wall,'upper_ns':upper,'log_sha256':hashlib.sha256(log_path.read_bytes()).hexdigest()}
 if endpoint.exists():item.update(endpoint_sha256=hashlib.sha256(endpoint.read_bytes()).hexdigest(),endpoint_bytes=endpoint.stat().st_size)
 if rc==0 and wall>upper:rc=124;item['projection_exceeded']=True
 results.append(item);print('unit_completed '+json.dumps(item),flush=True)
 if rc:break
result={**{k:v for k,v in config.items() if k!='source'},'exit':rc,'wall_ns':time.monotonic_ns()-start,'source_unchanged':before==extent(),'peak_bytes':int((cg/'memory.peak').read_text()),'children_maxrss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'memory_events':(cg/'memory.events').read_text(),'binary_sha256':binary_sha,'binary':str(binary),'units':results}
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');fcntl.flock(f,fcntl.LOCK_UN);f.close()
subprocess.run(['python3',str(B/'tools/agent_mailbox.py'),'send','--agent','task01a12df7-5e4e-73c6-9176-171fba9c8031','--to','task01a12df7-5e4e-73c6-9176-171fba9c8031','--topic',D.name+'-terminal','--body-file','-'],input=json.dumps(result),text=True,check=True)
print(json.dumps(result),flush=True)
