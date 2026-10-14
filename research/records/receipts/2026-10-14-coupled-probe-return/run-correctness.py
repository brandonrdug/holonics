from pathlib import Path
import hashlib,json,os,resource,subprocess,time,fcntl
D=Path(__file__).resolve().parent
c=json.loads((D/'CONFIG.json').read_text());s=Path(c['source']);start=time.monotonic_ns()
available=next(int(l.split()[1])*1024 for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:'))
services=''
# No user-bus access in this executor: inspect actual native processes instead.
for proc in Path('/proc').iterdir():
 if not proc.name.isdigit() or int(proc.name)==os.getpid():continue
 try:
  cmd=(proc/'cmdline').read_bytes().replace(b'\0',b' ').decode(errors='replace')
  comm=(proc/'comm').read_text().strip()
 except (PermissionError,FileNotFoundError,ProcessLookupError):continue
 if comm in ['cargo','rustc','nvcc'] or (comm.startswith('world_model') or comm.startswith('recorded_world')):services+=str(proc.name)+' '+comm+'\n'
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[-c['threads']:])
if available<c['reservation_bytes'] or services.strip():
 (D/'BLOCKED.json').write_text(json.dumps({'native_started':False,'available_bytes':available,'other_services':services,'reason':'independent8GiB correctness reservation lacks headroom or another booked native service is active'})+'\n');raise SystemExit(75)
lock=(D/'cpu.lock').open('w');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
(D/'CPU_RESERVATION.json').write_text(json.dumps({'threads':c['threads'],'bytes':c['reservation_bytes'],'available_bytes':available,'gpu':False,'pid':os.getpid(),'status':'active','namespace':str(D)})+'\n')
m=json.loads((D/'SOURCE.json').read_text())
def binding():return all(hashlib.sha256((s/p).read_bytes()).hexdigest()==h for p,h in m.items())
assert binding()
env=dict(os.environ,CARGO_TARGET_DIR=c['target'],CARGO_BUILD_JOBS=str(c['threads']),RAYON_NUM_THREADS=str(c['threads']),RUST_TEST_THREADS='1',CARGO_NET_OFFLINE='true')
def cap():resource.setrlimit(resource.RLIMIT_AS,(c['reservation_bytes'],c['reservation_bytes']))
units=[];exitcode=0
with (D/'check.log').open('x') as log:
 for cmd in c['commands']:
  remaining=c['deadline_seconds']-(time.monotonic_ns()-start)//1000000000
  if remaining<=0:exitcode=124;break
  t=time.monotonic_ns();log.write('command '+json.dumps(cmd)+'\n');log.flush()
  r=subprocess.run(['timeout','--kill-after=5',str(remaining),*cmd],cwd=s,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=cap)
  unit={'command':cmd,'exit':r.returncode,'elapsed_ns':time.monotonic_ns()-t};units.append(unit);print('unit_complete '+json.dumps(unit),flush=True)
  if r.returncode:exitcode=r.returncode;break
result={**c,'exit':exitcode,'units':units,'elapsed_ns':time.monotonic_ns()-start,'peak_child_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'source_unchanged':binding(),'log_sha256':hashlib.sha256((D/'check.log').read_bytes()).hexdigest()}
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
p=json.loads((D/'CPU_RESERVATION.json').read_text());p['status']='released';(D/'CPU_RESERVATION.json').write_text(json.dumps(p)+'\n');print(json.dumps(result),flush=True)
