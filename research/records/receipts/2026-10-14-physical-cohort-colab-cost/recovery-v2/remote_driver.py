"""Source-only numerical portability validation; no account or Drive access."""
import hashlib, json, os, resource, selectors, shutil, signal, subprocess, tarfile, time
from pathlib import Path

ROOT=Path('/content/cohort-source')
RESULTS=Path('/content/cohort-results');RESULTS.mkdir(exist_ok=True)
DEADLINE=int(os.environ['HOLONICS_COLAB_USEFUL_DEADLINE'])
START=time.monotonic_ns()
receipt={'source_identity':'cohort-cost-v1:029b57201f8784a1b72661e937b4bf0e8c56f9790eb092a4de71234ffa4ad1a7','stages':[], 'scope':'matched complete native serial/GPU singleton/GPU cohorts on one Colab VM; private fixed-law diagnostic only', 'source_unchanged':False,'complete':False,'benchmark_groups':[]}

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
                    if line.startswith('PROFILE_CASE_COMPLETED '):event('benchmark-case',detail=json.loads(line[23:]))
                    if line.startswith('PROFILE_TERMINAL '):event('benchmark-group-terminal',detail=json.loads(line[17:]))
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
binary=None
inputs=Path('/content/cohort-inputs')
def extract_checked(bundle,destination):
    destination.mkdir(exist_ok=False)
    with tarfile.open(bundle) as tf:
        for member in tf.getmembers():
            assert member.isfile() and not Path(member.name).is_absolute() and '..' not in Path(member.name).parts
        tf.extractall(destination,filter='data')
def mem_available():
    return int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))*1024
def source_ok():
    return all(hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h for p,h in manifest.items())
def benchmark_group(label,cases):
    predicted=sum(c['unit_upper_ns'] for c in cases)
    if predicted+10000000000>remaining()*1000000000:
        receipt.setdefault('not_admitted',[]).append({'label':label,'reason':'remaining fixed useful-work deadline','projection_ns':predicted})
        event('group-not-admitted',label=label,projection_ns=predicted)
        return None
    cases_file=RESULTS/(label+'-cases.json');cases_file.write_text(json.dumps(cases,indent=2)+'\n')
    event('group-admitted',label=label,cases=len(cases),projection_ns=predicted)
    command(label,['python3',str(inputs/'remote_profile.py'),'--source',str(ROOT),
                  '--manifest',str(inputs/'SOURCE.sha256'),'--binary',binary,
                  '--cases-json',str(cases_file),'--out',str(RESULTS/label),
                  '--wall-budget-ns',str(predicted)],ROOT,os.environ.copy())
    summary=json.loads((RESULTS/label/'SUMMARY.json').read_text())
    assert summary['outcome']=='PASS' and summary['source_binary_unchanged']
    assert summary['binary_sha256']==receipt['binary_sha256']
    receipt['benchmark_groups'].append({'label':label,'summary':summary})
    event('parity-pass',label=label,cases=len(cases),wall_ns=summary['measured_wall_ns'])
    return summary['cases']
def cases_for(members,hops,width,upper,order,repeat=0,detail=False):
    return [{'arm':arm,'members':members,'hops':hops,'width':width,'detail':detail,
             'repetition':repeat,'unit_upper_ns':upper} for arm in order]

try:
    payload=Path('/content/holonics-source.tar.gz')
    assert hashlib.sha256(payload.read_bytes()).hexdigest()==os.environ['HOLONICS_SOURCE_ARCHIVE_SHA256']
    extract_checked(payload,inputs)
    handoff=json.loads((inputs/'REMOTE_HANDOFF.json').read_text())
    assert hashlib.sha256((inputs/'source.tar.gz').read_bytes()).hexdigest()==handoff['source_archive_sha256']
    source_map=(inputs/'SOURCE.sha256').read_bytes()
    assert hashlib.sha256(source_map).hexdigest()==handoff['manifest_sha256']
    manifest={p:h for h,p in (line.split('  ',1) for line in source_map.decode().splitlines())}
    assert len(manifest)==437
    receipt['source_manifest_sha256']=handoff['manifest_sha256']
    receipt['owner_source_archive_sha256']=handoff['source_archive_sha256']
    extract_checked(inputs/'source.tar.gz',ROOT);assert source_ok()
    available=mem_available();assert available>=16*1024**3,'Declared two compiler jobs each require an 8-GiB baseline'
    jobs=min(2,os.cpu_count() or 1)
    receipt['capacity']={'vcpus':os.cpu_count(),'compile_jobs':jobs,'MemAvailable':available};event('capacity',**receipt['capacity'])
    receipt['gpu_census']=command('gpu-census',['nvidia-smi','--query-gpu=name,compute_cap,driver_version,memory.total','--format=csv,noheader']).strip()
    event('gpu-census-reading',reading=receipt['gpu_census'])
    receipt['cuda_compiler']=command('cuda-version',['nvcc','--version']).strip()
    command('driver-syntax-preflight',['python3','-m','py_compile',str(inputs/'remote_profile.py'),str(inputs/'child_measure.py')])
    command('driver-child-preflight',['python3',str(inputs/'child_measure.py'),'--telemetry',str(RESULTS/'EARLY_CHILD_PREFLIGHT.json'),'--','python3','-c','pass'])
    receipt['driver_hashes']={name:hashlib.sha256((inputs/name).read_bytes()).hexdigest() for name in ['remote_profile.py','child_measure.py']}
    os.environ['PATH']=str(Path.home()/'.cargo/bin')+os.pathsep+os.environ['PATH']
    if not shutil.which('rustup'):
        import urllib.request
        installer=Path('/content/rustup-init.sh')
        with urllib.request.urlopen('https://sh.rustup.rs',timeout=min(30,remaining())) as reply:installer.write_bytes(reply.read())
        command('rust-toolchain-install',['sh',str(installer),'-y','--profile','minimal','--default-toolchain','1.92.0'])
    else:command('rust-toolchain-install',['rustup','toolchain','install','1.92.0','--profile','minimal'])
    receipt['rust_version']=command('rust-version',['rustc','+1.92.0','--version']).strip()
    env=os.environ.copy();env.update(handoff['build']['env']);env['CARGO_BUILD_JOBS']=str(jobs)
    env['CARGO_TARGET_DIR']='/content/cohort-cost-target';env['CARGO_NET_OFFLINE']='false'
    command('locked-dependency-fetch',['cargo','+1.92.0','fetch','--locked'],ROOT,env)
    env['CARGO_NET_OFFLINE']='true'
    build=['cargo','+1.92.0','test','--release','--offline','--locked','-p','holonics-cuda','--lib','--no-run','--message-format=json']
    receipt['build_plan']={'command':build,'env':{k:env[k] for k in handoff['build']['env']},'compile_jobs':jobs,
                           'memory_admission_bytes':jobs*8*1024**3,'fixed_global_useful_deadline_utc_seconds':DEADLINE}
    (RESULTS/'BUILD_PLAN.json').write_text(json.dumps(receipt['build_plan'],indent=2)+'\n')
    event('build-plan',profile=handoff['build']['profile'],compile_jobs=jobs)
    output=command('compile',build,ROOT,env)
    artifacts=[json.loads(line) for line in output.splitlines() if line.startswith('{')]
    executables=[x for x in artifacts if x.get('reason')=='compiler-artifact' and x.get('executable') and x.get('profile',{}).get('test')]
    assert len(executables)==1;artifact=executables[0];binary=artifact['executable']
    receipt['binary_sha256']=hashlib.sha256(Path(binary).read_bytes()).hexdigest()
    receipt['binary_profile']=artifact['profile'];assert artifact['profile']['opt_level']=='3'
    assert artifact['profile']['debug_assertions'] and artifact['profile']['overflow_checks']
    (RESULTS/'BINARY_BEFORE.json').write_text(json.dumps({'path':binary,'sha256':receipt['binary_sha256'],'profile':artifact['profile']},indent=2)+'\n')
    shutil.copy2(binary,RESULTS/'benchmark.bin')
    event('binary-bound',sha256=receipt['binary_sha256'],profile=artifact['profile'])
    example=json.loads((inputs/'PILOT_CASES_EXAMPLE.json').read_text())
    observed=benchmark_group('pilot-m1-h2-w1',example[:3]);assert observed
    assert observed[0]['endpoint_sha256']==handoff['parity']['local_host_preflight']['endpoint_sha256']
    # Each future case reserves one additional whole measured process for cloud
    # scheduling variability. Bounds are fixed before that group and never raised
    # after any failure. Dense second-order width work is priced as P^2*S (width^5).
    def projection(m,h,w):
        values=[(c['wall_ns']*m*h*w**5+c['members']*c['hops']*c['width']**5-1)//(c['members']*c['hops']*c['width']**5) for c in observed]
        return 2*max(values)
    repeated=benchmark_group('repeat-m1-h2-w1',cases_for(1,2,1,projection(1,2,1),['cohort','single','host'],1))
    assert repeated;observed.extend(repeated)
    points=[(2,2,1),(4,2,1),(8,2,1),(4,1,1),(4,4,1),(1,2,2),(2,2,2),(4,2,2)]
    for index,(m,h,w) in enumerate(points):
        available=mem_available()
        # Conservative resident estimate from actual fresh-process peaks, scaling
        # native members/hops and width; retain half current RAM as headroom.
        predicted_memory=max(c['whole_process_peak_RSS_bytes']*m*h*w**2//(c['members']*c['hops']*c['width']**2) for c in observed)
        if predicted_memory>available//2:
            receipt.setdefault('not_admitted',[]).append({'point':[m,h,w],'reason':'RAM headroom','predicted_bytes':predicted_memory});event('memory-not-admitted',point=[m,h,w]);continue
        upper=projection(m,h,w);order=['host','single','cohort'];offset=index%3;order=order[offset:]+order[:offset]
        cases=cases_for(m,h,w,upper,order,0)+cases_for(m,h,w,upper,list(reversed(order)),1)
        more=benchmark_group('primary-m%d-h%d-w%d'%(m,h,w),cases)
        if more is None:break
        observed.extend(more)
    receipt['primary_cases']=observed
    # One independent attribution read; synchronizing detail measurements never
    # join the primary costs or crossover curve.
    representatives=[c for c in observed if c['width']==1 and c['hops']==2]
    rep=max(c['members'] for c in representatives)
    detail_cases=cases_for(rep,2,1,projection(rep,2,1),['single','cohort'],0,True)
    benchmark_group('detail-m%d-h2-w1'%rep,detail_cases)
    receipt['complete']=True
except Exception as error:
    receipt['error_type']=type(error).__name__;receipt['error']=str(error);event('failure',error_type=type(error).__name__,message=str(error))
finally:
    if manifest:receipt['source_unchanged']=source_ok()
    if binary:receipt['binary_unchanged']=hashlib.sha256(Path(binary).read_bytes()).hexdigest()==receipt.get('binary_sha256')
    receipt['wall_ns']=time.monotonic_ns()-START
    (RESULTS/'REMOTE_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
    with tarfile.open('/content/holonics-colab-results.tar.gz','w:gz') as tf:
        for p in sorted(RESULTS.iterdir()):tf.add(p,arcname=p.name)
    event('terminal',complete=receipt['complete'],source_unchanged=receipt['source_unchanged'])
if not receipt['complete']:raise RuntimeError('Benchmark incomplete; original partial evidence preserved')

