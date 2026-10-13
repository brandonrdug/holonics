from pathlib import Path
import fcntl,hashlib,json,os,resource,subprocess,time
D=Path(__file__).resolve().parent; W=D/'source'; B=Path('/home/b/Workspaces/holonics')
config=json.loads((D/'CONFIG.json').read_text()); start=time.monotonic_ns()
def extent():
 return {k:hashlib.sha256((W/k).read_bytes()).hexdigest() for k in config['source']}
f=(B/'.local/codex-lean-run.lock').open('r'); fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1]); assert (cg/'memory.max').read_text().strip()==str(config['ceiling_bytes'])
before=extent(); assert before==config['source']
env=dict(os.environ,CARGO_TARGET_DIR=str(D.parent/'contact-coordinate-carriers-v4'/'target'/'release'),CARGO_BUILD_JOBS='4',RAYON_NUM_THREADS='4')
commands=[['cargo', 'test', '-p', 'holonics', '--example', 'athena_corpus', '--release', 'public_pcm_causal_chain', '--', '--ignored', '--nocapture', '--test-threads=1']]
env.update(HOLONICS_CAUSAL_DECLARATION=str(D/'exact.declaration.tsv'),HOLONICS_CAUSAL_ARRIVALS=str(D/'arrivals.private.tsv'),HOLONICS_CAUSAL_ZERO_ARRIVALS=str(D/'zero-arrivals.private.tsv'),HOLONICS_CAUSAL_PARAMETERS='18446744073709551615,4,1,92417,18446744073709551615,65536')
binding=json.loads((D/'INPUT_BINDING.private.json').read_text())
for name,key in [('exact.declaration.tsv','declaration_sha256'),('arrivals.private.tsv','arrivals_sha256'),('zero-arrivals.private.tsv','zero_arrivals_sha256')]: assert hashlib.sha256((D/name).read_bytes()).hexdigest()==binding[key]
with (D/'check.log').open('x') as log:
 rc=0
 for command in commands:
  remaining=(config['deadline_ms']*1000000-(time.monotonic_ns()-start))//1000000000
  if remaining<=0: rc=124; break
  log.write('stage '+json.dumps(command)+'\n'); log.flush()
  p=subprocess.Popen(['/usr/bin/timeout','--kill-after=5',str(remaining),*command],cwd=W,env=env,stdout=log,stderr=subprocess.STDOUT)
  rc=p.wait()
  if rc: break
result={**{k:v for k,v in config.items() if k!='source'},'exit':rc,'wall_ns':time.monotonic_ns()-start,'source_unchanged':before==extent(),'peak_bytes':int((cg/'memory.peak').read_text()),'children_maxrss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'memory_events':(cg/'memory.events').read_text(),'log_sha256':hashlib.sha256((D/'check.log').read_bytes()).hexdigest()}
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n'); fcntl.flock(f,fcntl.LOCK_UN); f.close()
subprocess.run(['python3',str(B/'tools/agent_mailbox.py'),'send','--agent','codex','--to','codex','--topic','athena-contact-coordinate-public-causal-chain-v1-terminal','--body-file','-'],input=json.dumps(result),text=True,check=True)
print(json.dumps(result),flush=True)
