from pathlib import Path
import fcntl,hashlib,json,os,resource,subprocess,time
D=Path(__file__).resolve().parent;W=D/'source';B=Path('<WORKSPACE>')
c=json.loads((D/'CONFIG.json').read_text());start=time.monotonic_ns()
def extent():return {k:hashlib.sha256((W/k).read_bytes()).hexdigest() for k in c['source']}
f=(D.parent/'priced-precision-native.lock').open('a+')
try:fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
except BlockingIOError:
 r={'exit':75,'native_started':False,'classification':'preparation-only native lane held','wall_ns':time.monotonic_ns()-start}
 (D/'RESULT.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True);raise SystemExit(75)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1]);assert int((cg/'memory.max').read_text())==c['ceiling_bytes']
before=extent();assert before==c['source']
env=dict(os.environ,CARGO_TARGET_DIR=c['target'],CARGO_BUILD_JOBS=str(c['threads']),RUST_TEST_THREADS=str(c['threads']),RAYON_NUM_THREADS=str(c['threads']),**c.get('environment',{}))
rc=0;stages=[]
with (D/'check.log').open('x') as log:
 for command,expected in zip(c['commands'],c['expected_tests']):
  elapsed=time.monotonic_ns()-start;remaining=(c['deadline_ms']*1000000-elapsed)//1000000000
  if remaining<=0:rc=124;break
  mark=log.tell();log.write('stage '+json.dumps(command)+'\n');log.flush();t=time.monotonic_ns()
  p=subprocess.Popen(['/usr/bin/timeout','--kill-after=5',str(remaining),*command],cwd=W,env=env,stdout=log,stderr=subprocess.STDOUT)
  rc=p.wait();wall=time.monotonic_ns()-t;log.flush()
  stage={'command':command,'exit':rc,'wall_ns':wall};stages.append(stage)
  print('stage_complete '+json.dumps(stage),flush=True)
  if rc:break
  output=(D/'check.log').read_text()[mark:]
  if command[0]=='cargo' and (any('test '+name+' ... ok' not in output for name in expected) or f'{len(expected)} passed; 0 failed' not in output):
   rc=66;stage['executed_control']=False;break
  if command[0]=='bash' and (any(marker not in output for marker in ['gate check: ok','gate guard-lints: ok','gate guard-doctests: ok','77 passed; 0 failed']) or 'gate guard-doctests: FAILED' in output):
   rc=66;stage['executed_control']=False;break
  stage['executed_control']=True
r={**{k:v for k,v in c.items() if k!='source'},'exit':rc,'wall_ns':time.monotonic_ns()-start,'source_unchanged':before==extent(),'native_started':True,'stages':stages,'peak_bytes':int((cg/'memory.peak').read_text()),'children_maxrss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'memory_events':(cg/'memory.events').read_text(),'log_sha256':hashlib.sha256((D/'check.log').read_bytes()).hexdigest()}
(D/'RESULT.json').write_text(json.dumps(r,indent=2)+'\n');fcntl.flock(f,fcntl.LOCK_UN);f.close();print(json.dumps(r),flush=True)

notice='Certified precision action v4 Gate terminal: exit='+str(rc)+' wall_ns='+str(r['wall_ns'])+' source_unchanged='+str(r['source_unchanged'])+' logSHA='+r['log_sha256']+' receipt='+str(D/'RESULT.json')+'. No broader grade; own CPU reservation released.'
subprocess.run(['python3',str(B/'tools/agent_mailbox.py'),'send','--agent','athena-priced-precision','--to','task01a130a8-d83c-71fe-a42d-2c4e570f502c','--to','task01a11863-55c8-76c0-9e04-e12f658610cd','--topic','certified-precision-v4-gate-terminal','--body',notice],capture_output=True,text=True)
raise SystemExit(rc)
