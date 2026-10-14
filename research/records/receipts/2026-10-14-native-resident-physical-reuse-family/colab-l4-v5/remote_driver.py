"""Source-only numerical portability validation; no account or Drive access."""
import hashlib, json, os, resource, selectors, shutil, signal, subprocess, tarfile, time
from pathlib import Path

ROOT=Path('/content/holonics-colab-source')
RESULTS=Path('/content/holonics-colab-results');RESULTS.mkdir(exist_ok=True)
DEADLINE=int(os.environ['HOLONICS_COLAB_USEFUL_DEADLINE'])
START=time.monotonic_ns()
receipt={'source_commit':'23137276d08ec1af4862371605e41c72a11591bd','stages':[],
         'source_state':'hardware-owned frozen V5 candidate; not canonical accepted',
         'scope':'native immutable family sharing plus numeric reusable law/graph/buffers; no station/World or same-device speed claim',
         'source_unchanged':False,'complete':False}
def event(stage,**k):
    print('COLAB_EVENT '+json.dumps({'stage':stage,'elapsed_ms':(time.monotonic_ns()-START)//1000000,**k}),flush=True)
def remaining():return max(0,DEADLINE-time.time_ns()//1000000000)
def command(stage,args,cwd=None,env=None):
    if remaining()<=0:raise TimeoutError('fixed useful-work deadline reached')
    event(stage+'-start',command=args)
    st=time.monotonic_ns();lines=[]
    p=subprocess.Popen(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       text=True,start_new_session=True,bufsize=1)
    sel=selectors.DefaultSelector();sel.register(p.stdout,selectors.EVENT_READ)
    last=st
    with (RESULTS/(stage+'.log')).open('w') as log:
        try:
            while True:
                if remaining()<=0:raise TimeoutError('fixed useful-work deadline reached')
                for key,_ in sel.select(timeout=1):
                    line=key.fileobj.readline()
                    if not line:sel.unregister(key.fileobj);continue
                    log.write(line);log.flush();lines.append(line)
                    if stage=='compile':
                        try:
                            msg=json.loads(line)
                            if msg.get('reason')=='compiler-artifact':event('compile-unit',name=msg['target']['name'],fresh=msg['fresh'])
                        except (ValueError,KeyError):pass
                if p.poll() is not None and not sel.get_map():break
                if time.monotonic_ns()-last>=30000000000:
                    event(stage+'-running');last=time.monotonic_ns()
        except BaseException:
            os.killpg(p.pid,signal.SIGTERM)
            try:p.wait(timeout=5)
            except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
            raise
    text=''.join(lines)
    s={'name':stage,'exit_code':p.returncode,'wall_ns':time.monotonic_ns()-st,
       'peak_child_rss_bytes':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024}
    receipt['stages'].append(s);event(stage+'-done',**s)
    if p.returncode:raise RuntimeError(stage+' failed')
    return text

manifest=None
try:
    bundle=Path('/content/holonics-source.tar.gz')
    assert hashlib.sha256(bundle.read_bytes()).hexdigest()==os.environ['HOLONICS_SOURCE_ARCHIVE_SHA256']
    ROOT.mkdir(exist_ok=False)
    with tarfile.open(bundle) as tf:
        for m in tf.getmembers():
            assert m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts
        tf.extractall(ROOT,filter='data')
    source_map=(ROOT/'SOURCE.sha256').read_bytes()
    assert hashlib.sha256(source_map).hexdigest()=='f6e5bcb3582be4563bc38854c23b009138236ecb7983902ee4308e6a4023b57f'
    manifest={'files':{line.split('  ',1)[1]:{'sha256':line.split('  ',1)[0]} for line in source_map.decode().splitlines()}}
    workload=json.loads((ROOT/'SOURCE_WORKLOAD.json').read_text())
    receipt['source_manifest_sha256']=hashlib.sha256(source_map).hexdigest()
    def source_ok():
        return all(hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==v['sha256'] for p,v in manifest['files'].items())
    assert source_ok()
    info={k:int(v.split()[0])*1024 for k,v in (line.split(':',1) for line in Path('/proc/meminfo').read_text().splitlines()) if k in {'MemTotal','MemAvailable'}}
    assert info['MemAvailable']>=8*1024**3,'Less than declared 8-GiB compilation budget available'
    jobs=max(1,min(2,os.cpu_count() or 1,info['MemAvailable']//(8*1024**3)))
    receipt['capacity']={'vcpus':os.cpu_count(),'compile_jobs':jobs,**info};event('capacity',**receipt['capacity'])
    gpu=command('gpu-census',['nvidia-smi','--query-gpu=name,compute_cap,memory.total','--format=csv,noheader'])
    receipt['gpu_census']=gpu.strip();event('gpu-census-reading',reading=gpu.strip())
    receipt['cuda_compiler']=command('cuda-version',['nvcc','--version']).strip()
    os.environ['PATH']=str(Path.home()/'.cargo/bin')+os.pathsep+os.environ['PATH']
    if not shutil.which('rustup'):
        import urllib.request
        installer=Path('/content/rustup-init.sh')
        with urllib.request.urlopen('https://sh.rustup.rs',timeout=min(30,remaining())) as r:installer.write_bytes(r.read())
        command('rust-toolchain-install',['sh',str(installer),'-y','--profile','minimal','--default-toolchain','1.92.0'])
    else:command('rust-toolchain-install',['rustup','toolchain','install','1.92.0','--profile','minimal'])
    receipt['rust_version']=command('rust-version',['rustc','+1.92.0','--version']).strip()
    env=os.environ.copy();env['CARGO_TARGET_DIR']='/content/holonics-colab-target';env['CARGO_BUILD_JOBS']=str(jobs)
    compiled=command('compile',['cargo','+1.92.0','test','--locked','-p','holonics-cuda','--lib','--no-run','--message-format=json'],ROOT,env)
    binaries=[]
    for line in compiled.splitlines():
        try:
            msg=json.loads(line)
            if msg.get('reason')=='compiler-artifact' and msg.get('executable') and msg.get('profile',{}).get('test'):binaries.append(msg['executable'])
        except ValueError:pass
    assert len(binaries)==1,binaries
    binary=binaries[0];receipt['binary_sha256']=hashlib.sha256(Path(binary).read_bytes()).hexdigest()
    names=command('test-inventory',[binary,'--list'],ROOT,env)
    filters=[c[7] for c in workload['commands']]
    expected=workload['expected_executed_counts']
    # Command index differs from the archived Cargo options; locate the explicit
    # hnn filter rather than inventing or broadening the owner workload.
    filters=[next(x for x in c if x.startswith('hnn::')) for c in workload['commands']]
    receipt['selected_filters']=filters;receipt['test_groups_passed']=[]
    for i,(name,count) in enumerate(zip(filters,expected)):
        matching=[line[:-6] for line in names.splitlines() if line.endswith(': test') and name in line]
        assert len(matching)==count,(name,len(matching),count)
        out=command('gpu-group-'+str(i+1),[binary,name,'--include-ignored','--test-threads=1','--nocapture'],ROOT,env)
        assert str(count)+' passed; 0 failed; 0 ignored;' in out,'Actual test count differs from the frozen owner workload'
        receipt['test_groups_passed'].append({'filter':name,'count':count,'tests':matching});event('test-group-pass',filter=name,count=count)
    receipt['complete']=True
except Exception as e:
    receipt['error_type']=type(e).__name__;receipt['error']=str(e);event('failure',error_type=type(e).__name__,message=str(e))
finally:
    if manifest:receipt['source_unchanged']=source_ok()
    receipt['wall_ns']=time.monotonic_ns()-START
    (RESULTS/'REMOTE_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
    with tarfile.open('/content/holonics-colab-results.tar.gz','w:gz') as tf:
        for p in sorted(RESULTS.iterdir()):tf.add(p,arcname=p.name)
    event('terminal',complete=receipt['complete'],source_unchanged=receipt['source_unchanged'])
if not receipt['complete']:raise RuntimeError('Colab validation incomplete; receipt preserved')
