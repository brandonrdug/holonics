from pathlib import Path
import fcntl,hashlib,json,os,re,subprocess,time,resource
W=Path('<producer>'); B=Path('<repository>'); P=W; D=P/'.local/takeover-01a130a8/lattice-affected-v9'; W=D/'source'
def extent():
 paths=[W/'Cargo.toml',W/'Cargo.lock']
 paths.extend(p for p in (W/'crates').rglob('*') if p.is_file() and p.suffix in ('.rs','.toml'))
 paths.extend(p for p in (W/'.cargo').rglob('*') if p.is_file())
 paths.extend(p for p in (W/'research/notebook').rglob('*.rs') if p.is_file())
 return {str(p.relative_to(W)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}
f=(B/'.local/codex-lean-run.lock').open('r'); fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1]); start=time.monotonic_ns(); before=extent()
pin={'base':subprocess.check_output(['git','rev-parse','HEAD'],cwd=P,text=True).strip(),'development_projection_ms':180000,'deadline_ms':180000,'basis':'affected development batch fixed180000ms; largest observed changed-source compile36769ms and recorded execution2660ms; input and scope controls first measured here','compiler_jobs':4,'ceiling_bytes':8*1024**3,'lease_inode':os.fstat(f.fileno()).st_ino,'source':before}
(D/'PIN.json').write_text(json.dumps(pin,indent=2)+'\n')
assert (cg/'memory.max').read_text().strip()==str(8*1024**3)
env=dict(os.environ,CARGO_TARGET_DIR=str(P/'.local/target'),CARGO_BUILD_JOBS='4',RAYON_NUM_THREADS='4')
p=subprocess.Popen(['/usr/bin/timeout','--kill-after=5','180','/usr/bin/python3',str(D/'commands.py')],cwd=W,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
with (D/'check.log').open('x') as log:
 for line in p.stdout:
  log.write(line); log.flush()
  if re.search(r'error|panic|Killed|Finished|FAILED|^stage |^test result:|^\{' ,line,re.I):print(line.rstrip(),flush=True)
rc=p.wait(); result={**{k:v for k,v in pin.items() if k!='source'},'exit':rc,'source_unchanged':before==extent(),'wall_ns':time.monotonic_ns()-start,'peak_bytes':int((cg/'memory.peak').read_text()),'children_maxrss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'memory_events':(cg/'memory.events').read_text(),'log_sha256':hashlib.sha256((D/'check.log').read_bytes()).hexdigest()}
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n'); fcntl.flock(f,fcntl.LOCK_UN); f.close()
subprocess.run(['python3',str(B/'tools/agent_mailbox.py'),'send','--agent','codex','--to','codex','--topic','athena-lattice-affected-v9-terminal','--body-file','-'],input=json.dumps(result),text=True,check=True)
print(json.dumps(result),flush=True)
