from pathlib import Path
import hashlib,json,os,resource,subprocess,time,fcntl,re
D=Path(__file__).resolve().parent;c=json.loads((D/'CONFIG.json').read_text());start=time.monotonic_ns()
lease=Path('<main-checkout>/.local/codex-lean-run.lock').open('r')
try:fcntl.flock(lease,fcntl.LOCK_EX|fcntl.LOCK_NB)
except BlockingIOError:
 (D/'BLOCKED.json').write_text(json.dumps({'native_started':False,'reason':'exclusive existing native performance lane is held'})+'\n');raise SystemExit(75)
available=next(int(l.split()[1])*1024 for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:'))
if available<c['reservation_bytes']:
 (D/'BLOCKED.json').write_text(json.dumps({'native_started':False,'reason':'8GiB headroom absent','available_bytes':available})+'\n');raise SystemExit(75)
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[-c['threads']:])
(D/'CPU_RESERVATION.json').write_text(json.dumps({'threads':c['threads'],'bytes':c['reservation_bytes'],'available_bytes':available,'status':'active','exclusive_native_lease':True,'gpu':False})+'\n')
def cap():resource.setrlimit(resource.RLIMIT_AS,(c['reservation_bytes'],c['reservation_bytes']))
def binding(source,manifest):return all(hashlib.sha256((source/p).read_bytes()).hexdigest()==h for p,h in manifest.items())
results=[];rc=0
for arm in ['candidate','baseline']:
 source=Path(c[arm+'_source']);manifest=json.loads((D/('SOURCE.json' if arm=='candidate' else 'BASELINE_SOURCE.json')).read_text());assert binding(source,manifest)
 remaining=c['deadline_seconds']-(time.monotonic_ns()-start)//1000000000
 if remaining<=0:rc=124;break
 env=dict(os.environ,CARGO_TARGET_DIR=c[arm+'_target'],CARGO_BUILD_JOBS=str(c['threads']),RAYON_NUM_THREADS=str(c['threads']),CARGO_NET_OFFLINE='true');t=time.monotonic_ns();logpath=D/(arm+'.log')
 with logpath.open('x') as log:
  p=subprocess.Popen(['timeout','--kill-after=5',str(remaining),*c['command']],cwd=source,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1,preexec_fn=cap)
  early=False
  for line in p.stdout:
   log.write(line);log.flush()
   if line.startswith('probe_cost_read'):
    ns=int(re.search(r'elapsed_ns=(\d+)',line).group(1));print(arm+' '+line.strip(),flush=True)
    if ns>c['unit_upper_ns']:
     p.terminate();early=True;break
  rc=p.wait()
 text=logpath.read_text();complete=re.search(r'probe_cost_complete prepared_ns=(\d+) admitted_ns=(\d+) setup_ns=(\d+) total_ns=(\d+) controls=(\d+) read_count=(\d+) setup=(.*)',text)
 decision=re.search(r'^probe_cost_decision.*$',text,re.M)
 if rc==0 and ('1 passed; 0 failed' not in text or complete is None or decision is None):rc=66
 binary=re.search(r'Running tests/world_model.rs \((.*)\)',text)
 result={'arm':arm,'exit':rc,'early_stop_projection_error':early,'elapsed_ns':time.monotonic_ns()-t,'source_unchanged':binding(source,manifest),'log_sha256':hashlib.sha256(logpath.read_bytes()).hexdigest()}
 if binary:
  path=Path(binary.group(1));result['binary_sha256']=hashlib.sha256(path.read_bytes()).hexdigest();result['binary_bytes']=path.stat().st_size;result['binary']=str(path)
 if complete:
  result.update(dict(zip(['prepared_ns','admitted_ns','setup_ns','total_ns','controls','read_count'],map(int,complete.groups()[:6]))));result['setup_reading']=complete.group(7)
 if decision:result['decision']=decision.group(0)
 results.append(result);print('arm_complete '+json.dumps({k:v for k,v in result.items() if k!='decision'}),flush=True)
 if rc:break
receipt={**c,'exit':rc,'results':results,'elapsed_ns':time.monotonic_ns()-start,'peak_child_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'decisions_equal':len(results)==2 and results[0].get('decision')==results[1].get('decision'),'scope':'complete fixture/probe/work admission/firstAsk setup + two repeatedAsk; stdout readprogress included; post-read dropped-probe equality/control receipt emission excluded. Unoptimized exact CPU realization, finite context only.'}
(D/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n');claim=json.loads((D/'CPU_RESERVATION.json').read_text());claim['status']='released';(D/'CPU_RESERVATION.json').write_text(json.dumps(claim)+'\n');print(json.dumps({k:v for k,v in receipt.items() if k!='results'}),flush=True)
