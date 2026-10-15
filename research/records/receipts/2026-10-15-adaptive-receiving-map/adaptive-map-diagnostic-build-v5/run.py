from pathlib import Path
import fcntl,hashlib,json,os,resource,subprocess,time
p=Path(__file__).resolve().parent
c=json.loads((p/'CONFIG.json').read_text());source=Path(c['source']);diag=Path(c['diagnostic_source'])
manifest=json.loads((p/'SOURCE.json').read_text());dm=json.loads((p/'DIAGNOSTIC_SOURCE.json').read_text())
def bound(root,files):return all(hashlib.sha256((root/n).read_bytes()).hexdigest()==h for n,h in files.items())
assert bound(source,manifest) and bound(diag,dm)
headroom=next(int(x.split()[1])*1024 for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:'))
if headroom<c['concurrency_admission']['including_own_bytes']:
 (p/'BLOCKED.json').write_text(json.dumps({'native_started':False,'available_bytes':headroom,'reason':'declared two-reservation headroom unavailable'})+'\n');raise SystemExit(75)
lock=(p/'correctness.lock').open('a+');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
reservation=p/'CPU_RESERVATION.json'
reservation.write_text(json.dumps({'status':'running','threads':2,'reservation_bytes':c['reservation_bytes'],'headroom_bytes':headroom,'affinity':c['cpu_affinity'],'address_space_bytes':c['address_space_bytes'],'memory_guard':'per-child AS, not aggregate cgroup'})+'\n')
env=dict(os.environ,**c['environment'],CARGO_TARGET_DIR=c['target'])
def cap():
 os.sched_setaffinity(0,c['cpu_affinity']);resource.setrlimit(resource.RLIMIT_AS,(c['address_space_bytes'],c['address_space_bytes']))
start=time.monotonic_ns();results=[]
with (p/'check.log').open('x') as log:
 for spec in c['commands']:
  remaining=max(1,c['deadline_seconds']-(time.monotonic_ns()-start)//10**9)
  stamp=time.monotonic_ns();log.write('command '+json.dumps(spec)+'\n');log.flush()
  r=subprocess.run(['/usr/bin/timeout','--kill-after=5',str(remaining),*spec['argv']],cwd=spec['cwd'],env=env,preexec_fn=cap,stdout=log,stderr=subprocess.STDOUT)
  item={'command':spec['argv'],'cwd':spec['cwd'],'exit':r.returncode,'elapsed_ns':time.monotonic_ns()-stamp};results.append(item)
  log.write('unit_completed '+json.dumps(item)+'\n');log.flush();print('unit_completed '+json.dumps(item),flush=True)
  if r.returncode:break
result={'base':c['base'],'source_manifest_sha256':c['source_manifest_sha256'],'diagnostic_source_manifest_sha256':c['diagnostic_source_manifest_sha256'],'commands':results,'wall_ns':time.monotonic_ns()-start,'peak_child_resident_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'source_unchanged':bound(source,manifest),'diagnostic_unchanged':bound(diag,dm),'log_sha256':hashlib.sha256((p/'check.log').read_bytes()).hexdigest(),'fixed_deadline_seconds':c['deadline_seconds'],'threads':c['threads'],'reservation_bytes':c['reservation_bytes'],'scope':'production focused controls then changed diagnostic example build; no diagnostic runtime or Gate yet'}
(p/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
d=json.loads(reservation.read_text());d['status']='released';reservation.write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps(result),flush=True)
subprocess.run(['python3',str(source/'tools/agent_mailbox.py'),'send','--agent','task01a130a8-d83c-71fe-a42d-2c4e570f502c','--to','task01a130a8-d83c-71fe-a42d-2c4e570f502c','--topic','adaptive-map-diagnostic-build-v5-terminal','--body','Terminal numerical/consumer/build receipt at '+str(p/'RESULT.json')],check=False)
