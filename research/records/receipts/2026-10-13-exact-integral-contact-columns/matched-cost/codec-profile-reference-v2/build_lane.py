from pathlib import Path
import fcntl,json,subprocess,time,hashlib,os,resource
p=Path(__file__).resolve().parent
f=Path('<repository-root>/.local/codex-lean-run.lock').open('r');fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1]);assert int((cg/'memory.max').read_text())==8589934592
start=time.monotonic_ns()
command=['timeout','--kill-after=5','120','cargo','build','--offline','--release','--manifest-path',str(p/'Cargo.toml'),'--target-dir','<producer-worktree>/.local/target-release','-j','4']
with (p/'BUILD.log').open('x') as log:
 rc=subprocess.call(command,stdout=log,stderr=subprocess.STDOUT)
binary=Path('<producer-worktree>/.local/target-release/release/codec-profile-reference')
r={'exit':rc,'wall_ns':time.monotonic_ns()-start,'projection_ns':120000000000,'deadline_ns':120000000000,'projection_basis':'Largest preceding measured release build55906028819ns times2changedcompilationunits, rounded beforelaunch to120000000000ns','peak_bytes':int((cg/'memory.peak').read_text()),'memory_events':(cg/'memory.events').read_text(),'threads':4,'reservation_bytes':8589934592,'log_sha256':hashlib.sha256((p/'BUILD.log').read_bytes()).hexdigest(),'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest() if rc==0 else None}
(p/'BUILD.RESULT.json').write_text(json.dumps(r,indent=2)+'\n')
fcntl.flock(f,fcntl.LOCK_UN);f.close()
subprocess.run(['python3','<repository-root>/tools/agent_mailbox.py','send','--agent','codex','--to','codex','--topic','athena-codec-profile-reference-v2-build-terminal','--body-file','-'],input=json.dumps(r),text=True,check=True)
print(json.dumps(r),flush=True)
