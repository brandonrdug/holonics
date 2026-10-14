from pathlib import Path
import json,hashlib,os,subprocess,time,resource,signal
D=Path(__file__).resolve().parent;cfg=json.loads((D/'CONFIG.json').read_text());S=Path(cfg['source_root']);start=time.monotonic_ns()
def hashes():return {r:hashlib.sha256((S/r).read_bytes()).hexdigest() for r in cfg['source']}
assert hashes()==cfg['source']
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1])
assert int((cg/'memory.max').read_text())==cfg['ceiling_bytes']
env=dict(os.environ,**cfg['env'],CARGO_TARGET_DIR=cfg['target'],CARGO_BUILD_JOBS=str(cfg['threads']),RAYON_NUM_THREADS=str(cfg['threads']),RUST_TEST_THREADS=str(cfg['threads']))
stages=[];rc=0
with (D/'check.log').open('x') as log:
 for command in cfg['commands']:
  stamp=time.monotonic_ns();remaining=cfg['deadline_seconds']-2-(stamp-start)/1000000000
  if remaining<=0:rc=124;break
  log.write('stage '+json.dumps(command)+'\n');log.flush()
  p=subprocess.Popen(command,cwd=S,env=env,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
  try:rc=p.wait(timeout=remaining)
  except subprocess.TimeoutExpired:
   os.killpg(p.pid,signal.SIGKILL);p.wait();rc=124
  stages.append({'command':command,'exit':rc,'wall_ns':time.monotonic_ns()-stamp})
  log.write('unit_completed '+json.dumps(stages[-1])+'\n');log.flush()
  if rc:break
result={k:v for k,v in cfg.items() if k!='source'}
result.update(exit=rc,wall_ns=time.monotonic_ns()-start,stages=stages,peak_bytes=int((cg/'memory.peak').read_text()),children_maxrss_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,source_unchanged=hashes()==cfg['source'],memory_events=(cg/'memory.events').read_text(),log_sha256=hashlib.sha256((D/'check.log').read_bytes()).hexdigest())
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
subprocess.run(['python3','REPOSITORY/tools/agent_mailbox.py','send','--agent','task01a12df7-5e4e-73c6-9176-171fba9c8031','--to','task01a12df7-5e4e-73c6-9176-171fba9c8031','--topic','cohort-shared-law-cpu-gate-v1-terminal','--body-file','-'],input=json.dumps(result),text=True,check=True)
print(json.dumps(result),flush=True)
