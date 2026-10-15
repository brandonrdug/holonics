from pathlib import Path
import fcntl, hashlib, json, os, resource, subprocess, time
harness_start=time.monotonic_ns()
p=Path(__file__).resolve().parent
c=json.loads((p/'CONFIG.json').read_text())
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def bound(): return all(sha(path)==digest for path,digest in c['immutable_bindings'].items())
assert bound(), 'source/binary/input custody differs before launch'
headroom=next(int(x.split()[1])*1024 for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:'))
needed=c['reservation_bytes']+c['concurrent_native_bytes']
if headroom<needed:
 (p/'BLOCKED.json').write_text(json.dumps({'action':'two-section public stream observation','started':False,'status':'pending-capacity','headroom_bytes':headroom,'required_declared_sum_bytes':needed})+'\n')
 raise SystemExit(75)
lock=(p/'runtime.lock').open('a+')
fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
reservation=p/'CPU_RESERVATION.json'
reservation.write_text(json.dumps({'status':'running','threads':2,'affinity':c['cpu_affinity'],'reservation_bytes':c['reservation_bytes'],'address_space_bytes':c['address_space_bytes'],'headroom_bytes':headroom,'concurrent_native_bytes':c['concurrent_native_bytes'],'resident_guard':'declared reservation; per-child AS guard, not aggregate cgroup'})+'\n')
def cap():
 os.sched_setaffinity(0,c['cpu_affinity'])
 resource.setrlimit(resource.RLIMIT_AS,(c['address_space_bytes'],c['address_space_bytes']))
start=time.monotonic_ns()
env=dict(os.environ,RAYON_NUM_THREADS='2',RUST_BACKTRACE='1')
with (p/'consumer.log').open('x') as log:
 child=subprocess.Popen(['/usr/bin/timeout','--kill-after=5',str(c['fixed_deadline_seconds']),*c['command']],cwd=c['source_root'],env=env,preexec_fn=cap,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 for line in child.stdout:
  log.write(line);log.flush()
  if line.startswith(('conditional_work ','unit=','source_streams=','actual generated','actual UTF8','held source','Error:','thread ')):
   print(line.rstrip(),flush=True)
 code=child.wait()
command_wall=time.monotonic_ns()-start
unchanged=bound()
result={'exit':code,'command_wall_ns':command_wall,'harness_through_verification_ns':time.monotonic_ns()-harness_start,'peak_child_resident_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'fixed_deadline_seconds':c['fixed_deadline_seconds'],'config_sha256':sha(p/'CONFIG.json'),'log_sha256':sha(p/'consumer.log'),'immutable_bindings_unchanged':unchanged,'source_manifest_sha256':c['source_manifest_sha256'],'base':c['base'],'threads':2,'cpu_affinity':c['cpu_affinity'],'reservation_bytes':c['reservation_bytes'],'address_space_bytes':c['address_space_bytes'],'headroom_bytes_at_launch':headroom,'scope':c['claim']}
(p/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
r=json.loads(reservation.read_text());r['status']='released';reservation.write_text(json.dumps(r,indent=2)+'\n')
print('terminal '+json.dumps(result),flush=True)
for target in ['task01a13807-af4c-77c4-bd34-f3646b9d5007','task01a11863-55c8-76c0-9e04-e12f658610cd','task01a130a8-d83c-71fe-a42d-2c4e570f502c']:
 subprocess.run(['python3',c['mailbox_tool'],'send','--agent','task01a13807-af4c-77c4-bd34-f3646b9d5007','--to',target,'--topic','conditional-public-observation-terminal','--body','Own bounded two-section public observation terminal at '+str(p/'RESULT.json')+'; exit='+str(code)+'; CPU reservation released; immutable bindings unchanged='+str(result['immutable_bindings_unchanged'])],check=False)
