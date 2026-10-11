from pathlib import Path
import json,subprocess,os,time,datetime
R=Path(__file__).resolve().parent
label=__import__('sys').argv[1];cfg=R/(label+'.config.json');c=json.loads(cfg.read_text())
mem={k:int(v.split()[0])*1024 for k,v in (x.split(':',1) for x in Path('/proc/meminfo').read_text().splitlines()) if v.strip().endswith('kB')}
assert mem['MemAvailable']>=int(c['reservation_bytes'])
native=[]
for l in subprocess.check_output(['ps','-eo','pid,ppid,pgid,rss,comm,args']).decode().splitlines()[1:]:
 a=l.split(None,5)
 if len(a)>4 and a[4] in ['cargo','rustc','lean','lake','nvcc','cc1plus']:native.append(l)
assert not native,('competing compiler found',native)
# Current library runtimes may be renamed ELF binaries; comm alone is insufficient.
# Keep historical runner bytes and receipts unchanged; this new preflight changes no native cap.
repository_runtime=[]
for entry in Path('/proc').iterdir():
 if not entry.name.isdigit():continue
 pid=int(entry.name)
 if pid==os.getpid():continue
 try:
  exe=os.readlink(entry/'exe').removesuffix(' (deleted)')
  if exe.startswith('/home/b/Workspaces/holonics/.local/'):
   args=(entry/'cmdline').read_bytes().replace(b'\0',b' ').decode(errors='replace')
   cwd=os.readlink(entry/'cwd')
   repository_runtime.append({'PID':pid,'executable':exe,'cwd':cwd,'argv':args})
 except (FileNotFoundError,PermissionError,ProcessLookupError):continue
assert not repository_runtime,('repository native runtime still active; no compiler launch',repository_runtime)
units=subprocess.check_output(['systemctl','--user','list-units','--no-pager','--plain','--no-legend','--state=active,activating,deactivating','holonics-prune-admission-*']).decode()
assert not units.strip(),('active native owner',units)
d={'label':label,'read_at_UTC':datetime.datetime.now(datetime.timezone.utc).isoformat(),'monotonic_ns':time.monotonic_ns(),'MemAvailable_bytes':mem['MemAvailable'],'native_processes':native,'active_units':units,'reservation_bytes':c['reservation_bytes'],'enforced_cap_bytes':c['group_memory_max_bytes'],'maximum_authorized_bytes':2**33}
with (R/(label+'.host-preflight.json')).open('x') as f:json.dump(d,f,indent=2);f.write('\n')
print(json.dumps({'admitted':label,'MemAvailable_bytes':mem['MemAvailable']}),flush=True)
os.execv('/usr/bin/python3',['/usr/bin/python3','-B',str(R/'final_stage_memory_v186.py'),str(cfg)])
