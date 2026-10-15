from pathlib import Path
import json,hashlib,subprocess,os,time,resource,shutil
p=Path(__file__).resolve().parent;run=p/'width-candidate-v44';source=run/'source'
config=dict(affinity=[14,15,16,17],threads=4,cargo_jobs=2,reservation_bytes=3*1024**3,deadline_seconds=180,projection_ns=180*10**9,
 basis='Largest own release114172049692ns and largest observed own child2581352KiB. Timing-only exact dependency GCD hooks and native phase hooks;3GiB covers measured peak plus margin. One current-width diagnostic build, no Gate/repeated training.',command=['cargo','build','--locked','--offline','--release','-p','holonics-cuda','--example','athena_precision_stream_gram_profile'])
# The native compiler and capacity jobs have their own reservations; this launch
# is performed only after their terminal event or explicit resource coordination.
(run/'BUILD_CONFIG.json').write_text(json.dumps(config,indent=2)+'\n')
m=json.loads((run/'SOURCE.json').read_text());assert all(hashlib.sha256((source/n).read_bytes()).hexdigest()==h for n,h in m.items())
start=time.monotonic_ns();env=dict(os.environ,CARGO_BUILD_JOBS='2',CARGO_TARGET_DIR=str(run/'target'),CARGO_INCREMENTAL='0',RAYON_NUM_THREADS='4')
with (run/'build.log').open('w') as log:
 r=subprocess.run(['timeout','180s','taskset','-c','14-17',*config['command']],cwd=source,env=env,stdout=log,stderr=subprocess.STDOUT)
result=dict(exit=r.returncode,wall_ns=time.monotonic_ns()-start,peak_children_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,source_changed=[n for n,h in m.items() if hashlib.sha256((source/n).read_bytes()).hexdigest()!=h])
if r.returncode==0:
 b=run/'target/release/examples/athena_precision_stream_gram_profile';shutil.copy2(b,run/'profile-consumer');result['binary_sha256']=hashlib.sha256(b.read_bytes()).hexdigest()
(run/'BUILD_RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
