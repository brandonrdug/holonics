from pathlib import Path
import fcntl, hashlib, json, os, resource, subprocess, time
p=Path(__file__).resolve().parent
c=json.loads((p/'CONFIG.json').read_text());source=Path(c['source'])
manifest=json.loads((p/'SOURCE.json').read_text())
started=time.monotonic_ns();reservation=p/'CPU_RESERVATION.json'
headroom=next(int(line.split()[1])*1024 for line in Path('/proc/meminfo').read_text().splitlines() if line.startswith('MemAvailable:'))
if headroom<c.get('concurrency_admission',{}).get('including_own_bytes',c['reservation_bytes']):
 if (p/'BLOCKED.json').exists():
  n=len(list((p/'PRELAUNCH').glob('refusal-*.json')))+1
  (p/'PRELAUNCH'/('refusal-'+str(n)+'.json')).write_bytes((p/'BLOCKED.json').read_bytes())
 (p/'BLOCKED.json').write_text(json.dumps({'status':'unstarted','reason':'headroom below reservation','available_bytes':headroom})+'\n');raise SystemExit(75)
lock=(p/'correctness.lock').open('a+')
fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
reservation.write_text(json.dumps({'threads':c['threads'],'reservation_bytes':c['reservation_bytes'],'available_bytes':headroom,'status':'running independent CPU correctness; no GPU lease','user_service_inventory':'managed user bus read refused; not inferred empty'})+'\n')
def binding():return all(hashlib.sha256((source/name).read_bytes()).hexdigest()==digest for name,digest in manifest.items())
assert binding()
assert all(hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest for name,digest in c.get('input_binding',{}).items())
env=dict(os.environ,**c['environment'],CARGO_TARGET_DIR=c['target'])
def cap():resource.setrlimit(resource.RLIMIT_AS,(c.get('address_space_bytes',c['reservation_bytes']),c.get('address_space_bytes',c['reservation_bytes'])))
results=[]
with (p/'check.log').open('x') as log:
 for command in c['commands']:
  t=time.monotonic_ns();log.write('command '+json.dumps(command)+'\n');log.flush()
  remaining=max(1,c['deadline_seconds']-(time.monotonic_ns()-started)//10**9)
  out=subprocess.run(['/usr/bin/timeout','--kill-after=5',str(remaining),*command],cwd=source,env=env,preexec_fn=cap,stdout=log,stderr=subprocess.STDOUT)
  item={'command':command,'exit':out.returncode,'elapsed_ns':time.monotonic_ns()-t};results.append(item);log.write('unit_completed '+json.dumps(item)+'\n');log.flush()
  if out.returncode:break
r={'base':c['base'],'source_manifest_sha256':c['source_manifest_sha256'],'commands':results,'wall_ns':time.monotonic_ns()-started,'peak_child_resident_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'source_unchanged':binding(),'inputs_unchanged':all(hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest for name,digest in c.get('input_binding',{}).items()),'log_sha256':hashlib.sha256((p/'check.log').read_bytes()).hexdigest(),'threads':c['threads'],'reservation_bytes':c['reservation_bytes'],'memory_guard':'per-child RLIMIT_AS, not aggregate cgroup','fixed_deadline_seconds':c['deadline_seconds']}
(p/'RESULT.json').write_text(json.dumps(r,indent=2)+'\n');res=json.loads(reservation.read_text());res['status']='released';reservation.write_text(json.dumps(res)+'\n');print(json.dumps(r),flush=True)

subprocess.run(["python3",str(source/"tools/agent_mailbox.py"),"send","--agent","task01a130a8-d83c-71fe-a42d-2c4e570f502c","--to","task01a130a8-d83c-71fe-a42d-2c4e570f502c","--topic","local-grain-issued-v4-terminal","--body","Local-grain focused validation terminal at "+str(p/"RESULT.json")],check=False)
