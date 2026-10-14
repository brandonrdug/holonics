from pathlib import Path
import fcntl,hashlib,json,os,subprocess,time,resource,signal,re
D=Path(__file__).resolve().parent;cfg=json.loads((D/'CONFIG.json').read_text());S=Path(cfg['source_root']);start=time.monotonic_ns()
def hashes():return {r:hashlib.sha256((S/r).read_bytes()).hexdigest() for r in cfg['source']}
assert hashes()==cfg['source']
assert hashlib.sha256(Path(cfg['binary']['path']).read_bytes()).hexdigest()==cfg['binary']['sha256']
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1]);assert int((cg/'memory.max').read_text())==cfg['ceiling_bytes']
f=Path('REPOSITORY/.local/codex-lean-run.lock').open('r')
stages=[];rc=0;acquired=False;error=None
try:
 fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB);acquired=True
 census=subprocess.run(['nvidia-smi','--query-compute-apps=pid,process_name,used_memory','--format=csv,noheader,nounits'],capture_output=True,text=True,timeout=5)
 (D/'COMPUTE_BEFORE.txt').write_text(census.stdout+census.stderr)
 if census.returncode or census.stdout.strip():raise RuntimeError('local card has a compute owner; no correctness launch')
 env=dict(os.environ,CARGO_BUILD_JOBS='2',RAYON_NUM_THREADS='2',RUST_TEST_THREADS='1')
 with (D/'check.log').open('x') as log:
  for index,command in enumerate(cfg['commands']):
   stamp=time.monotonic_ns();remaining=(cfg['deadline_ms']*1000000-(stamp-start))/1000000000
   if remaining<=0:rc=124;break
   log.write('stage '+json.dumps(command)+'\n');log.flush()
   p=subprocess.Popen(command,cwd=S,env=env,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
   try:rc=p.wait(timeout=remaining)
   except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait();rc=124
   stages.append({'command':command,'exit':rc,'wall_ns':time.monotonic_ns()-stamp})
   log.write('unit_completed '+json.dumps(stages[-1])+'\n');log.flush()
   if rc:break
except Exception as exc:
 rc=75;error=str(exc)
finally:
 if acquired:fcntl.flock(f,fcntl.LOCK_UN)
 f.close()
log=D/'check.log';raw=log.read_text() if log.exists() else ''
counts=[int(n) for n in re.findall(r'test result: ok\. (\d+) passed; 0 failed; 0 ignored;',raw)]
if rc==0 and counts!=cfg['expected_selected']:rc=125;error='selected test counts differ'
result={k:v for k,v in cfg.items() if k!='source'}
result.update(exit=rc,error=error,lease_acquired=acquired,lease_released=True,wall_ns=time.monotonic_ns()-start,stages=stages,selected_pass_counts=counts,peak_bytes=int((cg/'memory.peak').read_text()),children_maxrss_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,source_unchanged=hashes()==cfg['source'],binary_unchanged=hashlib.sha256(Path(cfg['binary']['path']).read_bytes()).hexdigest()==cfg['binary']['sha256'],memory_events=(cg/'memory.events').read_text(),log_sha256=hashlib.sha256(log.read_bytes()).hexdigest() if log.exists() else None)
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
for target in ['task01a12df7-5e4e-73c6-9176-171fba9c8031','task01a11863-55c8-76c0-9e04-e12f658610cd','task01a13807-af4c-77c4-bd34-f3646b9d5007']:
 subprocess.run(['python3','REPOSITORY/tools/agent_mailbox.py','send','--agent','task01a12df7-5e4e-73c6-9176-171fba9c8031','--to',target,'--topic','cohort-shared-law-gpu-v3-terminal-release','--body-file','-'],input=json.dumps(result),text=True,check=True)
print(json.dumps(result),flush=True)
