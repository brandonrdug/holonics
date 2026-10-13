from pathlib import Path
import fcntl,hashlib,json,os,re,subprocess,time,resource,sys
P=Path('<producer-worktree>'); B=Path('<repository-root>')
D=Path(sys.argv[1]).resolve(); W=D/'source'
config=json.loads((D/'CONFIG.json').read_text())
def extent():
 return {str(p.relative_to(W)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(W.rglob('*')) if p.is_file()}
f=(B/'.local/codex-lean-run.lock').open('r');fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1])
assert (cg/'memory.max').read_text().strip()==str(config['ceiling_bytes'])
before=extent();start=time.monotonic_ns()
pin=dict(config,base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=P,text=True).strip(),lease_inode=os.fstat(f.fileno()).st_ino,source=before)
(D/'PIN.json').write_text(json.dumps(pin,indent=2)+'\n')
env=dict(os.environ,CARGO_TARGET_DIR=str(P/'.local/target'),CARGO_BUILD_JOBS='4',RAYON_NUM_THREADS='4')
p=subprocess.Popen(['/usr/bin/timeout','--kill-after=5',str(config['deadline_ms']//1000),'/usr/bin/python3',str(D/'commands.py')],cwd=W,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
with (D/'check.log').open('x') as log:
 for line in p.stdout:
  log.write(line);log.flush()
  if re.search(r'error|panic|Killed|Finished|FAILED|^stage |^test result:|^gate |^\{',line,re.I):print(line.rstrip(),flush=True)
rc=p.wait()
result={**{k:v for k,v in pin.items() if k!='source'},'exit':rc,'source_unchanged':before==extent(),'wall_ns':time.monotonic_ns()-start,'peak_bytes':int((cg/'memory.peak').read_text()),'children_maxrss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'memory_events':(cg/'memory.events').read_text(),'log_sha256':hashlib.sha256((D/'check.log').read_bytes()).hexdigest()}
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');fcntl.flock(f,fcntl.LOCK_UN);f.close()
subprocess.run(['python3',str(B/'tools/agent_mailbox.py'),'send','--agent','codex','--to','codex','--topic','athena-'+D.name+'-terminal','--body-file','-'],input=json.dumps(result),text=True,check=True)
print(json.dumps(result),flush=True)
