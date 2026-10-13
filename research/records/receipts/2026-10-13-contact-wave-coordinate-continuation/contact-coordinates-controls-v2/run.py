from pathlib import Path
import fcntl,hashlib,json,os,re,signal,subprocess,sys,time
D=Path(__file__).resolve().parent;P=D.parent;B=Path('/home/b/Workspaces/holonics')
C=json.loads((D/'TRACE_FORECAST.json').read_text());arm=sys.argv[1];assert arm in C['arms']
R=D/arm;R.mkdir();start=time.monotonic_ns()
f=(B/'.local/codex-lean-run.lock').open('r');fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
cg=Path('/sys/fs/cgroup'+Path('/proc/self/cgroup').read_text().strip().split('::',1)[1])
assert (cg/'memory.max').read_text().strip()==str(C['ceiling_bytes'])
binary=(D/C['binary_path']).resolve(); assert hashlib.sha256(binary.read_bytes()).hexdigest()==C['binary_sha256']
for name,digest in C['files'].items(): assert hashlib.sha256((D/name).read_bytes()).hexdigest()==digest
config=json.loads((D/C['source_config']).read_text());source=(D/C['source_dir']).resolve()
extent={k:hashlib.sha256((source/k).read_bytes()).hexdigest() for k in config['source']}
assert extent==config['source']
a=C['arguments'];args=[str(binary),str(D/(arm+'.declaration.tsv')),str(D/('zero-arrivals.private.tsv' if arm=='exact-zero' else 'arrivals.private.tsv')),*map(str,[a[k] for k in ['B_Theta','pending_capacity','fetch_samples','variation_ratios','variation_bits','variation_column_ticks']])]
(R/'CONFIG.json').write_text(json.dumps({'arm':arm,'source':extent,'binary_sha256':C['binary_sha256'],'declaration_sha256':C['files'][arm+'.declaration.tsv'],'input_selection':C['private_inputs'],'projection_ns':C['forecast_runtime_ns'],'unit_upper_ns':C['unit_upper_ns'],'deadline_ms':C['fixed_deadline_ms'],'threads':C['threads'],'ceiling_bytes':C['ceiling_bytes'],'scope':C['resource_scope']},indent=2)+'\n')
env=dict(os.environ,RAYON_NUM_THREADS=str(C['threads']));native_start=time.monotonic_ns()
incomplete=None;words=[];overruns=[]
with (R/'native.log').open('x') as log:
 p=subprocess.Popen(['/usr/bin/timeout','--kill-after=5',str(C['fixed_deadline_ms']//1000),*args],cwd=source,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,start_new_session=True)
 for line in p.stdout:
  log.write(line);log.flush()
  match=re.search(r'word (\d+) branch ([^:]+): elapsed_ns (\d+);',line)
  if match:
   unit={'word':int(match[1]),'branch':match[2],'elapsed_ns':int(match[3])};words.append(unit)
   if unit['elapsed_ns']>C['unit_upper_ns']:overruns.append(unit)
  if re.search(r'error|panic|Killed|exit',line,re.I):log.flush()
 _,status,usage=os.wait4(p.pid,0);rc=os.waitstatus_to_exitcode(status);p.returncode=rc
native_ns=time.monotonic_ns()-native_start
if rc in (124,137,-9):incomplete={'kind':'overall_resource_termination','native_exit':rc,'deadline_ms':C['fixed_deadline_ms']}
(R/'native.resource').write_text(json.dumps({'timeout_and_native_maxrss_KiB':usage.ru_maxrss,'minor_faults':usage.ru_minflt,'major_faults':usage.ru_majflt,'input_blocks':usage.ru_inblock,'output_blocks':usage.ru_oublock},indent=2)+'\n')
log=(R/'native.log').read_text();final=[s for s in log.splitlines() if s.startswith(('intake complete:','campaign response work:'))]
intakes=[tuple(map(int,m)) for m in re.findall(r'whole native packet intake (\d+)/(\d+) actual cells',log)]
after={k:hashlib.sha256((source/k).read_bytes()).hexdigest() for k in extent}
log_hash=hashlib.sha256((R/'native.log').read_bytes()).hexdigest();resource_hash=hashlib.sha256((R/'native.resource').read_bytes()).hexdigest()
result={'arm':arm,'native_exit':rc,'native_wall_ns':native_ns,'peak_group_bytes':int((cg/'memory.peak').read_text()),'native_children_maxrss_KiB':usage.ru_maxrss,'memory_events':(cg/'memory.events').read_text(),'source_unchanged':extent==after,'binary_sha256':C['binary_sha256'],'log_sha256':log_hash,'resource_sha256':resource_hash,'completed_word_count':len(words),'word_time_series':words,'full_packet_intake_counts':intakes,'terminal_summary':final,'incomplete':incomplete,'unit_overruns':overruns,'native_outside_word_ns':native_ns-sum(w['elapsed_ns'] for w in words),'forecast_ns':C['forecast_runtime_ns'],'fixed_deadline_ms':C['fixed_deadline_ms'],'resource_scope':C['resource_scope'],'total_boundary':C['total_boundary']}
result['total_wall_ns']=time.monotonic_ns()-start
(R/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');fcntl.flock(f,fcntl.LOCK_UN);f.close()
notice={k:v for k,v in result.items() if k not in ['word_time_series','resource_scope']}
subprocess.run(['python3',str(B/'tools/agent_mailbox.py'),'send','--agent','codex','--to','codex','--topic','athena-contact-coordinates-controls-v2-terminal','--body-file','-'],input=json.dumps(notice),text=True,check=True)
print(json.dumps(notice),flush=True)
