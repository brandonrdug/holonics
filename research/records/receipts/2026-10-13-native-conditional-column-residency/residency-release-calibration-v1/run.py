from pathlib import Path
import fcntl, hashlib, json, os, re, resource, subprocess, time
D=Path(__file__).resolve().parent; B=Path('$MAIN')
config=json.loads((D/'CONFIG.json').read_text()); start=time.monotonic_ns()
lock=(B/'.local/codex-lean-run.lock').open('r');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1]);assert (cg/'memory.max').read_text().strip()==str(config['ceiling_bytes'])
def extent(arm):
 return {k:hashlib.sha256((D/arm/'source'/k).read_bytes()).hexdigest() for k in config['arms'][arm]['source']}
def guarded(command,cwd,env,log):
 remaining=(config['deadline_ms']*1000000-(time.monotonic_ns()-start))//1000000000
 if remaining<=0:return 124, None
 p=subprocess.Popen(['/usr/bin/timeout','--kill-after=5',str(remaining),*command],cwd=cwd,env=env,stdout=log,stderr=subprocess.STDOUT)
 _,status,usage=os.wait4(p.pid,0)
 p.returncode=os.waitstatus_to_exitcode(status)
 return p.returncode, int(usage.ru_maxrss)
results=[];builds=[];rc=0
for arm in config.get('order',['prior','candidate']):
 W=D/arm/'source'; assert extent(arm)==config['arms'][arm]['source']
 env=dict(os.environ,CARGO_TARGET_DIR=config['target'],CARGO_BUILD_JOBS='4',RAYON_NUM_THREADS='4',RUST_TEST_THREADS='4')
 with (D/arm/'build.log').open('x') as log:
  bs=time.monotonic_ns();rc,build_peak=guarded(['cargo','test','--release','--offline','-p','holonics-cuda','--lib','--no-run','--message-format=json'],W,env,log)
 builds.append({'arm':arm,'wall_ns':time.monotonic_ns()-bs,'maxrss_KiB':build_peak,'exit':rc,'log_sha256':hashlib.sha256((D/arm/'build.log').read_bytes()).hexdigest()})
 if rc:break
 executable=None
 for line in (D/arm/'build.log').read_text().splitlines():
  try: item=json.loads(line)
  except json.JSONDecodeError:continue
  if item.get('reason')=='compiler-artifact' and item.get('target',{}).get('name')=='holonics_cuda' and item.get('executable'):executable=item['executable']
 assert executable
 exe_hash=hashlib.sha256(Path(executable).read_bytes()).hexdigest()
 for case in config['cases']:
  name=f"m{case['matches']}-w{case['words']}-r{case['repeat']}";out=D/arm/name;out.mkdir(exist_ok=False)
  ce=dict(env,SCALING_MATCHES=str(case['matches']),SCALING_WORDS=str(case['words']),SCALING_EVIDENCE=str(out/'endpoint.txt'),SCALING_PROCESS_READ=str(out/'process.txt'))
  cs=time.monotonic_ns()
  with (out/'run.log').open('x') as log:
   rc,case_peak=guarded([executable,'--ignored','--exact','hnn::conditional_columns::native_tests::gpu_native_residency_scaling_case','--nocapture','--test-threads=1'],W,ce,log)
  elapsed=time.monotonic_ns()-cs
  text=(out/'run.log').read_text();line=next((s for s in text.splitlines() if s.startswith('SCALING ')),None)
  reading={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',line or '')}
  result={'arm':arm,**case,'exit':rc,'wall_ns':elapsed,'readings':reading,'cost_text':line,'executable_sha256':exe_hash,'log_sha256':hashlib.sha256(text.encode()).hexdigest(),'maxrss_KiB':case_peak,'process_read':(out/'process.txt').read_text() if (out/'process.txt').exists() else None,'endpoint_sha256':hashlib.sha256((out/'endpoint.txt').read_bytes()).hexdigest() if (out/'endpoint.txt').exists() else None}
  (out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');results.append(result)
  print(json.dumps({k:v for k,v in result.items() if k not in ['cost_text','process_read']}),flush=True)
  if rc:break
 if rc:break
unchanged={arm:extent(arm)==config['arms'][arm]['source'] for arm in config['arms']}
result={'base':config['base'],'exit':rc,'wall_ns':time.monotonic_ns()-start,'projection_upper_ns':config['projection_upper_ns'],'deadline_ms':config['deadline_ms'],'source_unchanged':unchanged,'compiler_and_case_peak_bytes':int((cg/'memory.peak').read_text()),'memory_events':(cg/'memory.events').read_text(),'builds':builds,'cases':results}
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
fcntl.flock(lock,fcntl.LOCK_UN);lock.close()
subprocess.run(['python3',str(B/'tools/agent_mailbox.py'),'send','--agent','task01a12df7-5e4e-73c6-9176-171fba9c8031','--to','task01a12df7-5e4e-73c6-9176-171fba9c8031','--topic','athena-residency-release-calibration-v1-terminal','--body-file','-'],input=json.dumps({k:v for k,v in result.items() if k!='cases'}),text=True,check=True)
print(json.dumps({k:v for k,v in result.items() if k!='cases'}),flush=True)
