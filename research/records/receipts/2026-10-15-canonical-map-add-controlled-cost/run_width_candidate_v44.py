from pathlib import Path
import json,hashlib,subprocess,time,resource,os,re,collections,selectors
p=Path(__file__).resolve().parent;root=p.parents[1];run=p/'width-candidate-v44';out=run/'diagnostic'
assert json.loads((run/'BUILD_RESULT.json').read_text())['exit']==0
out.mkdir(exist_ok=False)
base=json.loads((root/'.local/athena-integrated-native-01a130a8/next8194-v33/CONFIG.json').read_text())
checkpoint=root/'.local/athena-integrated-native-01a130a8/diagnostic-current-width-custody/BOUNDARY8322.private';expected='cbc6608500a54db5bf2b23abae879519b356ce7d2686506ee8c25d2208ea66ec'
assert hashlib.sha256(checkpoint.read_bytes()).hexdigest()==expected
binary=run/'profile-consumer';binary_hash=hashlib.sha256(binary.read_bytes()).hexdigest()
command=base['command'].copy();command[0]=str(binary)
for flag,value in [('--checkpoint',str(out/'BOUNDARY.private')),('--output-reading',str(out/'READING.private')),('--resume-checkpoint',str(checkpoint)),('--stop-after-sections','8323')]:command[command.index(flag)+1]=value
config=dict(start_boundary=8322,stop_boundary=8323,threads=2,affinity=[18,19],reservation_bytes=1024**3,deadline_seconds=120,projection_ns=120*10**9,
 basis='One actual current-width update: native prior19..23s local response plus cold read of6MB exact-current image and fullsave. Initial120s upper from native owner, not a longer rerun of old32update scope. No per-unit kill/ceiling raise, no GPUarm, no primary adoption.',
 gcd_filter_min_bits=1247,gcd_scope='Concrete BigUint gcd, including internal lcm calls. Original Stein body unchanged; printed durations are CPU-work sum across threads, not elapsed wall time.',checkpoint_sha256=expected,binary_sha256=binary_hash,command=command)
(out/'CONFIG.json').write_text(json.dumps(config,indent=2)+'\n')
start=time.monotonic_ns();pending=b'';first_unit_start=None;phases=collections.defaultdict(lambda:dict(calls=0,total_ns=0,max_ns=0));gcd=collections.defaultdict(lambda:dict(calls=0,total_ns=0,max_ns=0,max_a_bits=0,max_b_bits=0));unit_events=[]
with (out/'consumer.log').open('wb') as log:
 child=subprocess.Popen(['timeout','120s','taskset','-c','18,19',*command],stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=dict(os.environ,HOLONICS_GRAM_PROFILE_BACKEND='host',HOLONICS_GCD_PROFILE_MIN_BITS='1247',RAYON_NUM_THREADS='2'))
 selector=selectors.DefaultSelector();selector.register(child.stdout,selectors.EVENT_READ)
 current_phase='startup';last_event=0
 while selector.get_map():
  for key,_ in selector.select(1):
   data=os.read(key.fd,65536)
   if not data:selector.unregister(key.fileobj);continue
   log.write(data);pending+=data
   while b'\n' in pending:
    raw,pending=pending.split(b'\n',1);line=raw.decode(errors='replace')
    f=dict(re.findall(r'(\w+)=(\S+)',line))
    if line.startswith('phase_begin '):
     current_phase=f.get('operation','other');print(json.dumps(dict(event='phase_begin',phase=current_phase,elapsed_ns=time.monotonic_ns()-start)),flush=True)
    elif line.startswith('phase_end '):
     current_phase='outside';unit_events.append(f);print(json.dumps(dict(event='phase_end',**f)),flush=True)
    elif line.startswith('WIDTH_PROFILE '):
     a=phases[f['phase']];n=int(f['elapsed_ns']);a['calls']+=1;a['total_ns']+=n;a['max_ns']=max(a['max_ns'],n)
     print(json.dumps(dict(event='suboperation',phase=f['phase'],elapsed_ns=n)),flush=True)
    elif line.startswith('GCD_WIDTH '):
     a=gcd[current_phase];n=int(f['elapsed_ns']);a['calls']+=1;a['total_ns']+=n;a['max_ns']=max(a['max_ns'],n);a['max_a_bits']=max(a['max_a_bits'],int(f['a_bits']));a['max_b_bits']=max(a['max_b_bits'],int(f['b_bits']))
    elif line.startswith('boundary_cost '):print(line,flush=True)
 _,status,usage=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
wall=time.monotonic_ns()-start
m=json.loads((run/'SOURCE.json').read_text());result=dict(exit=child.returncode,complete=child.returncode==0,wall_ns=wall,peak_child_KiB=usage.ru_maxrss,phases=dict(phases),gcd_by_outer_phase=dict(gcd),outer_events=unit_events,
 checkpoint_input_unchanged=hashlib.sha256(checkpoint.read_bytes()).hexdigest()==expected,binary_unchanged=hashlib.sha256(binary.read_bytes()).hexdigest()==binary_hash,source_changed=[n for n,h in m.items() if hashlib.sha256((run/'source'/n).read_bytes()).hexdigest()!=h],
 scope='One sameV4+ONLYV44helper actual update; whole checkpoint/output byte comparison with retained baseline follows. GCD hooks omit existing ratio::gcd Euclid used by new helper; use whole/response/map_carry_add for the cost claim, not smaller GCD counters. Nested timings are not additive.')
baseline=run.parent/'width-profile-v2/diagnostic'
parity={}
for name in ('BOUNDARY.private','READING.private'):
 actual=out/name;reference=baseline/name
 parity[name]={'equal':actual.is_file() and actual.read_bytes()==reference.read_bytes(),'candidate_sha256':hashlib.sha256(actual.read_bytes()).hexdigest() if actual.is_file() else None,'baseline_sha256':hashlib.sha256(reference.read_bytes()).hexdigest(),'candidate_bytes':actual.stat().st_size if actual.is_file() else None,'baseline_bytes':reference.stat().st_size}
result['whole_checkpoint_output_parity']=parity
result['complete']=result['complete'] and all(x['equal'] for x in parity.values())
(out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to','task01a130a8-d83c-71fe-a42d-2c4e570f502c','--topic','V44-exact8322-comparison-terminal','--body','Actual bounded candidate and byte-parity receipt at '+str(out/'RESULT.json')+'; complete='+str(result['complete'])],stdout=subprocess.DEVNULL,check=False)
