from pathlib import Path
import hashlib,json,os,resource,subprocess,time,fcntl
from datetime import datetime,timezone
p=Path(__file__).resolve().parent;c=json.loads((p/'CONFIG.json').read_text());source=Path(c['source']);manifest=json.loads((p/'SOURCE.json').read_text())
def binding():return all(hashlib.sha256((source/f).read_bytes()).hexdigest()==h for f,h in manifest.items())
assert binding()
headroom=next(int(s.split()[1])*1024 for s in Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:'))
if headroom<2*c['resident_reservation_bytes']:
 (p/'BLOCKED.json').write_text(json.dumps({'status':'unstarted','reason':'conservativeconsumerplusownresidentbookingexceedsheadroom','available_bytes':headroom})+'\n');raise SystemExit(75)
lock=(p/'correctness.lock').open('a+');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
reservation={'status':'running','threads':c['threads'],'resident_reservation_bytes':c['resident_reservation_bytes'],'AS_bytes':c['address_space_bytes'],'headroom_bytes':headroom,'affinity':c['cpu_affinity'],'no_GPU_lease':True};(p/'CPU_RESERVATION.json').write_text(json.dumps(reservation)+'\n')
os.sched_setaffinity(0,c['cpu_affinity']);env=dict(os.environ,**c['environment'],CARGO_TARGET_DIR=c['target'])
def cap():resource.setrlimit(resource.RLIMIT_AS,(c['address_space_bytes'],c['address_space_bytes']))
started=time.monotonic_ns();items=[];binary=None
stages=['compile','wave_tests','Gate','scaling']
for stage in stages:
 if stage=='compile':cmd=['cargo','test','--locked','--offline','-p','holonics','--lib','--no-run','--message-format=json']
 elif stage=='wave_tests':cmd=[str(binary),'physics::wave::','--nocapture','--test-threads=1']
 elif stage=='Gate':cmd=['bash','tools/gate.sh']
 else:cmd=[str(binary),'physics::wave::tests::measure_interference_aggregate_scaling','--exact','--ignored','--nocapture','--test-threads=1']
 t=time.monotonic_ns();print('stage_begin '+stage,flush=True)
 with (p/(stage+'.log')).open('x') as log:
  out=subprocess.run(['/usr/bin/timeout','--kill-after=5',str(c['deadlines_seconds'][stage]),*cmd],cwd=source,env=env,preexec_fn=cap,stdout=log,stderr=subprocess.STDOUT)
 item={'stage':stage,'command':cmd,'exit':out.returncode,'elapsed_ns':time.monotonic_ns()-t,'peak_children_resident_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss};items.append(item);print('stage_terminal '+json.dumps(item),flush=True)
 if out.returncode:break
 if stage=='compile':
  artifacts=[]
  for line in (p/'compile.log').read_text().splitlines():
   try:r=json.loads(line)
   except ValueError:continue
   if r.get('reason')=='compiler-artifact' and r.get('executable') and r.get('target',{}).get('name')=='holonics':artifacts.append(Path(r['executable']))
  assert len(artifacts)==1,artifacts
  import shutil
  (p/'CUSTODY').mkdir();binary=p/'CUSTODY/holonics-wave-tests';shutil.copy2(artifacts[0],binary)
  (p/'BINARY_BINDING.json').write_text(json.dumps({'built':str(artifacts[0]),'executed':str(binary),'sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'compile_only':True,'source_manifest_sha256':c['source_manifest_sha256']},indent=2)+'\n')
 result={'base':c['base'],'source_manifest_sha256':c['source_manifest_sha256'],'stages':items,'elapsed_ns':time.monotonic_ns()-started,'peak_children_resident_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'source_unchanged':binding(),'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest() if binary else None,'logs':{x['stage']:hashlib.sha256((p/(x['stage']+'.log')).read_bytes()).hexdigest() for x in items},'scope':'committedbase+exacttwoownedwavefiles only; nocurrentHNN/consolidationunion verdict','CPU_affinity':c['cpu_affinity'],'resident_reservation_bytes':c['resident_reservation_bytes'],'AS_bytes':c['address_space_bytes']};(p/'PROGRESS.json').write_text(json.dumps(result,indent=2)+'\n')
result={'base':c['base'],'source_manifest_sha256':c['source_manifest_sha256'],'stages':items,'elapsed_ns':time.monotonic_ns()-started,'peak_children_resident_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'source_unchanged':binding(),'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest() if binary else None,'logs':{x['stage']:hashlib.sha256((p/(x['stage']+'.log')).read_bytes()).hexdigest() for x in items},'scope':'committedbase+exacttwoownedwavefiles only; nocurrentHNN/consolidationunion verdict','CPU_affinity':c['cpu_affinity'],'resident_reservation_bytes':c['resident_reservation_bytes'],'AS_bytes':c['address_space_bytes']};(p/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');reservation['status']='released';(p/'CPU_RESERVATION.json').write_text(json.dumps(reservation)+'\n');print('result '+json.dumps({'stages':[(i['stage'],i['exit']) for i in items],'elapsed_ns':result['elapsed_ns'],'source_unchanged':result['source_unchanged']}),flush=True)
