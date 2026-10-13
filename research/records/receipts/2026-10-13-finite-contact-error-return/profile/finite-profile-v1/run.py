#!/usr/bin/env python3
"""One parent-lane run. TOTAL includes binding, native/setup/streams, hashing and verifier wall."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
BINARY=HERE.parents[1]/'target-release/release/finite-profile'
DEADLINE_NS=300000000000

def digest(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as file:
        for chunk in iter(lambda:file.read(1048576),b''): h.update(chunk)
    return h.hexdigest()

def run():
    if len(sys.argv)!=4: raise ValueError('usage: run.py RAW_S16_PATH FRAGMENT_OFFSET_SAMPLES THREADS')
    if any((HERE/name).exists() for name in ['RESULT.json','CALIBRATION.log','CENTRE.private.bin','RADIUS.private.bin','VERIFY.RESULT.json']):
        raise ValueError('preserve previous complete/incomplete receipts; declare a distinct loop')
    started=time.monotonic_ns()
    source=json.loads((HERE/'SOURCE.json').read_text())
    for name,sha in source['files_sha256'].items():
        if digest(HERE/name)!=sha: raise ValueError('harness source changed after declaration')
    snapshot=HERE.parent/source['library_snapshot'].split('/')[0]
    if digest(snapshot/'PIN.json')!=source['library_source_manifest_sha256']:
        raise ValueError('bound405-input source manifest changed')
    manifest=json.loads((snapshot/'PIN.json').read_text())
    for rel,sha in manifest['source'].items():
        if digest(snapshot/'source'/rel)!=sha: raise ValueError('bound native/compiler source changed')
    controls=source['oracle']
    for key in ['reference_directory','candidate_directory']:
        old=HERE.parent/controls[key]
        if digest(old/'RESULT.json')!=controls[key.replace('_directory','_result_sha256')]:
            raise ValueError('matched immutable binary execution receipt changed')
        if digest(old/'EQUALITY.private.bin')!=controls['exact_stream_sha256']:
            raise ValueError('matched immutable exact private stream changed')
    if (HERE/'INPUT.private.json').read_bytes()!=(HERE.parent/controls['candidate_directory']/'INPUT.private.json').read_bytes():
        raise ValueError('opaque matched input selection changed')
    if not BINARY.is_file(): raise ValueError('parent must build this declared release binary first')
    build=json.loads((HERE/'BUILD.RESULT.json').read_text())
    binary_sha=digest(BINARY)
    if build['exit']!=0 or build['binary_sha256']!=binary_sha or build['source_manifest_sha256']!=source['library_source_manifest_sha256']:
        raise ValueError('release executable/source association mismatch')
    selection=json.loads((HERE/'INPUT.private.json').read_text())
    if sys.argv[1]!=selection['path'] or int(sys.argv[2])!=selection['offset_samples']:
        raise ValueError('actual opaque input arguments differ from the declared matched selection')
    offset,threads=int(sys.argv[2]),int(sys.argv[3])
    if offset<0 or threads!=4: raise ValueError('declared fragment/thread budget mismatch')
    def remaining():
        ns=DEADLINE_NS-(time.monotonic_ns()-started)
        if ns<=0: raise TimeoutError('fixed apparatus projection exhausted')
        return max(1,ns//1000000000)
    native_started=time.monotonic_ns()
    with (HERE/'CALIBRATION.log').open('xb') as output:
        process=subprocess.run(['timeout','--signal=TERM','--kill-after=5s',str(remaining())+'s',str(BINARY),sys.argv[1],str(offset),str(threads)],
            stdout=output,stderr=subprocess.STDOUT,check=False,
            env={**os.environ,'HOLONICS_CENTRE_FILE':str(HERE/'CENTRE.private.bin'),'HOLONICS_RADIUS_FILE':str(HERE/'RADIUS.private.bin')})
    native_wall=time.monotonic_ns()-native_started
    native_rc=process.returncode
    verify_wall=0; verify_rc=None
    if native_rc==0:
        verify_started=time.monotonic_ns()
        with (HERE/'VERIFY.log').open('xb') as output:
            verified=subprocess.run(['timeout','--signal=TERM','--kill-after=5s',str(remaining())+'s',sys.executable,str(HERE/'verify.py')],stdout=output,stderr=subprocess.STDOUT,check=False)
        verify_wall=time.monotonic_ns()-verify_started; verify_rc=verified.returncode
    hash_started=time.monotonic_ns()
    outputs={}
    for name in ['CALIBRATION.log','CENTRE.private.bin','RADIUS.private.bin','VERIFY.log','VERIFY.RESULT.json']:
        if (HERE/name).is_file(): outputs[name]={'sha256':digest(HERE/name),'bytes':(HERE/name).stat().st_size}
    hash_wall=time.monotonic_ns()-hash_started
    complete=native_rc==0 and verify_rc==0
    result={
        'source_pin':source['source_pin'],'science_pin':source.get('science_pin'),
        'accepted_library_manifest_sha256':source['library_source_manifest_sha256'],
        'harness_source_sha256':source['files_sha256']['profile.rs'], 'policy_source_sha256':source['files_sha256']['policy.rs'],
        'verifier_source_sha256':source['files_sha256']['verify.py'],'binary_sha256':binary_sha,
        'cargo_lock_sha256':digest(HERE/'Cargo.lock'),'outputs':outputs,
        'deadline_ns':DEADLINE_NS,'projection_ns':source['runtime_projection']['projection_ns'],
        'reservation_bytes':8589934592,'threads':threads,'samples_requested':64,'words_requested':32,
        'native_exit':native_rc,'verifier_exit':verify_rc,
        'native_process_wall_ns':native_wall,'postrun_verifier_wall_ns':verify_wall,'postrun_hash_wall_ns':hash_wall,
        'TOTAL_wall_ns':time.monotonic_ns()-started,
        'status':'complete' if complete else 'incomplete' if native_rc in (2,124,137,143) or verify_rc in (124,137,143) else 'refused_or_failed',
        'scope':'finite differential blind cost and oracle containment only; no comparison, deposition, useful output or sustained capacity acceptance',
        'private_input_binding':'opaque selection byte-identical to final matched codec candidate; no path/input/component emitted',
        'allocation_scope':'derived native logical bit admission and separate preflight limb/body MODEL; measured RSS/HWM/cgroup peak authoritative',
    }
    (HERE/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,sort_keys=True),flush=True)
    return 0 if complete else native_rc or verify_rc or 1

if __name__=='__main__':
    try: raise SystemExit(run())
    except (ValueError,TimeoutError) as error:
        print('error finite-profile wrapper '+str(error),flush=True)
        raise SystemExit(1)
