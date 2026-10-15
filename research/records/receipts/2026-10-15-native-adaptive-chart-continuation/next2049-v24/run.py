from pathlib import Path
import hashlib,json,os,resource,subprocess,time

p=Path(__file__).resolve().parent;root=p.parents[2]
release=p.parent/'adaptive-coherent-v22';cfg=json.loads((release/'CONFIG.json').read_text());custody=json.loads((release/'CUSTODY.json').read_text())
plan=json.loads((root/'.local/conditional-generation-13807/integrated-corpus-v1/COMMAND_PLAN_V2.json').read_text())
data=json.loads((p.parent/'data-v2/MANIFEST.json').read_text())
source=Path(cfg['source']);source_map=json.loads((release/'SOURCE.json').read_text())
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def verify():
 assert sha(custody['retained'])==custody['sha256']
 assert all(sha(source/n)==h for n,h in source_map.items())
 assert all(sha(x['path'])==x['sha256'] for x in data['training']+data['evaluation'])
verify()
command=plan['command'].copy();command[0]=custody['retained']
for flag,value in [('--checkpoint',str(p/'BOUNDARY.public.current')),('--output-reading',str(p/'PUBLIC_READING.txt'))]:command[command.index(flag)+1]=value
# A completed prefix of the SAME full source/policy-bound trajectory. The next
# invocation resumes this boundary, not a new resident or repeated teacher.
command+=['--stop-after-sections','2049','--resume-checkpoint',str(p.parent/'prefix2048-v19/BOUNDARY.public.current')]
command[command.index('--checkpoint-every-sections')+1]='1'
available=next(int(x.split()[1])*1024 for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:'))
reservation=1*1024**3;parallel_gate=4*1024**3
assert available>=reservation+parallel_gate,'actual runtime and planned Gate footprints do not fit'
config={'base':cfg['base'],'source_manifest_sha256':cfg['source_manifest_sha256'],'binary_sha256':custody['sha256'],'data_manifest_sha256':sha(p.parent/'data-v2/MANIFEST.json'),'command':command,'declared_full_actual_sections':32768,'this_complete_prefix_sections':2049,'scope':'next-only2049 from durable2048; actual adaptive normal chart and NEW charging-only storing-contact phase, same source/physical/local-law declarations and full retained state. No founding/repeatedteacher.','threads':2,'cpu_affinity':[8,9],'reservation_bytes':reservation,'other_gate_reservation_bytes':parallel_gate,'available_bytes':available,'fixed_deadline_seconds':120,'projection':'Prior next1082 476965626ns/23288KiB and final2048 native688350786ns/boundary53240115ns; new stored-contact focused native controls pass in4598232472ns, plus complete retained decode/mount/save. New declared one-unit development diagnostic fixed120s, CPU2/res1GiB beside Gate4GiB. Not an old-trajectory relaunch.','memory':'1GiB resident reservation covers prior runtime27896KiB; address-space is physical-host capacity, not a resident kill.'}
(p/'CONFIG.json').write_text(json.dumps(config,indent=2)+'\n')
(p/'CPU_RESERVATION.json').write_text(json.dumps({'status':'running','threads':2,'affinity':[8,9],'reservation_bytes':reservation})+'\n')
total_physical=next(int(x.split()[1])*1024 for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemTotal:'))
def setup():
 os.sched_setaffinity(0,config['cpu_affinity']);resource.setrlimit(resource.RLIMIT_AS,(total_physical,total_physical))
env=dict(os.environ,RAYON_NUM_THREADS='2',RUST_BACKTRACE='1')
start=time.monotonic_ns()
with (p/'consumer.log').open('x') as log:
 child=subprocess.run(['/usr/bin/timeout','--kill-after=10',str(config['fixed_deadline_seconds']),*command],env=env,preexec_fn=setup,stdout=log,stderr=subprocess.STDOUT)
wall=time.monotonic_ns()-start;verify()
result={'exit':child.returncode,'command_wall_ns':wall,'peak_child_resident_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'fixed_deadline_seconds':config['fixed_deadline_seconds'],'binary_sha256':custody['sha256'],'source_manifest_sha256':cfg['source_manifest_sha256'],'log_sha256':sha(p/'consumer.log'),'bindings_unchanged':True,'completed_boundary_exists':(p/'BOUNDARY.public.current').exists(),'scope':config['scope']}
(p/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');(p/'CPU_RESERVATION.json').write_text(json.dumps({'status':'released','threads':2,'reservation_bytes':reservation})+'\n');print(json.dumps(result),flush=True)
subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a130a8-d83c-71fe-a42d-2c4e570f502c','--to','task01a130a8-d83c-71fe-a42d-2c4e570f502c','--topic','integrated-next2049-v24-terminal','--body','Initial measured full-plan prefix terminal '+str(p/'RESULT.json')],check=False)
