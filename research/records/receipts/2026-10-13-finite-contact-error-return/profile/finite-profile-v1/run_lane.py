from pathlib import Path
import json,subprocess,time,fcntl,os,sys
p=Path(__file__).resolve().parent
f=Path('<REPO>/.local/codex-lean-run.lock').open('r');fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1]);assert int((cg/'memory.max').read_text())==8589934592
if (p/'LANE.RESULT.json').exists(): raise SystemExit('error preserve prior lane receipt')
inputs=json.loads((p/'INPUT.private.json').read_text());start=time.monotonic_ns()
rc=subprocess.call(['timeout','--signal=TERM','--kill-after=5s','300s',sys.executable,str(p/'run.py'),inputs['path'],str(inputs['offset_samples']),'4'])
r=json.loads((p/'RESULT.json').read_text()) if (p/'RESULT.json').exists() else {'exit':rc,'status':'incomplete' if rc in (2,124,137,143) else 'wrapper_refused'}
r.update(lane_wall_ns=time.monotonic_ns()-start,cgroup_peak_bytes=int((cg/'memory.peak').read_text()),memory_events=(cg/'memory.events').read_text(),lease_inode=os.fstat(f.fileno()).st_ino,input_selection='opaque matched real contiguous64sample span; no input/label/component emitted')
(p/'LANE.RESULT.json').write_text(json.dumps(r,indent=2)+'\n')
fcntl.flock(f,fcntl.LOCK_UN);f.close()
subprocess.run(['python3','<REPO>/tools/agent_mailbox.py','send','--agent','codex','--to','codex','--topic','athena-finite-profile-v1-terminal','--body-file','-'],input=json.dumps(r),text=True,check=True)
print(json.dumps(r),flush=True)
