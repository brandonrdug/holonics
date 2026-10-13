from pathlib import Path
import fcntl,json,subprocess,time,hashlib,sys
p=Path(__file__).resolve().parent
f=Path('<REPO>/.local/codex-lean-run.lock').open('r');fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1]);assert int((cg/'memory.max').read_text())==8589934592
if (p/'BUILD.RESULT.json').exists(): raise SystemExit('error preserve prior release receipt')
source=json.loads((p/'SOURCE.json').read_text())
for name,sha in source['files_sha256'].items():
 assert hashlib.sha256((p/name).read_bytes()).hexdigest()==sha,'harness source changed'
snapshot=p.parent/source['library_snapshot'].split('/')[0]
assert hashlib.sha256((snapshot/'PIN.json').read_bytes()).hexdigest()==source['library_source_manifest_sha256']
manifest=json.loads((snapshot/'PIN.json').read_text())
for rel,sha in manifest['source'].items(): assert hashlib.sha256((snapshot/'source'/rel).read_bytes()).hexdigest()==sha,'native source changed'
start=time.monotonic_ns()
command=['timeout','--kill-after=5s','120s','cargo','build','--offline','--locked','--release','--manifest-path',str(p/'Cargo.toml'),'--target-dir',str(p.parents[1]/'target-release'),'-j','4']
with (p/'BUILD.log').open('x') as log: rc=subprocess.call(command,stdout=log,stderr=subprocess.STDOUT)
binary=p.parents[1]/'target-release/release/finite-profile'
r={'exit':rc,'wall_ns':time.monotonic_ns()-start,'projection_ns':120000000000,'deadline_ns':120000000000,'projection_basis':'Prior matched release maximum56628664796ns times2changedcompilationunits, rounded beforelaunch to120000000000ns','peak_bytes':int((cg/'memory.peak').read_text()),'memory_events':(cg/'memory.events').read_text(),'threads':4,'reservation_bytes':8589934592,'source_manifest_sha256':source['library_source_manifest_sha256'],'harness_sha256':source['files_sha256']['profile.rs'],'policy_sha256':source['files_sha256']['policy.rs'],'log_sha256':hashlib.sha256((p/'BUILD.log').read_bytes()).hexdigest(),'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest() if rc==0 else None}
(p/'BUILD.RESULT.json').write_text(json.dumps(r,indent=2)+'\n')
fcntl.flock(f,fcntl.LOCK_UN);f.close()
subprocess.run(['python3','<REPO>/tools/agent_mailbox.py','send','--agent','codex','--to','codex','--topic','athena-finite-profile-v1-build-terminal','--body-file','-'],input=json.dumps(r),text=True,check=True)
print(json.dumps(r),flush=True)
