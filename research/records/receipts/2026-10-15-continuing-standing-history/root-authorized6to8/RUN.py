from pathlib import Path
import os,json,hashlib,subprocess,time,signal,select,re,traceback,shutil
r=Path(__file__).resolve().parent;root=Path('@PRIVATE_CHECKOUT@');v=root/'.local/cuda-response-13dca/continuing-strain/candidate-v2';h=lambda b:hashlib.sha256(b).hexdigest();auth=root/'.local/athena-continuing-strain-13807/ROOT_AUTHORIZED_6_TO_8_PLAN.json';plan=json.loads(auth.read_text());shutil.copy2(auth,r/'ROOT_AUTHORIZED_PLAN.json');inputfile=v/'boundaries/arrival-5.private.current';binary=json.loads((v/'BINARY_CUSTODY.json').read_text());frames=[];progress=[];failure=None;stop=None;cold=False;child=None;runtime_start=None;wall=None;code=None;peak=0;frame=None;parts=[];buffer=b'';rows=[]
filter='hnn::reference::local_response::strain::tests::history::one_continuing_reference_reports_release_retention_and_any_natural_turn'
def save(n,x):(r/n).write_text(json.dumps(x,indent=2)+'\n')
def terminate():
 try:os.killpg(child.pid,signal.SIGTERM)
 except ProcessLookupError:pass
try:
 assert not(r/'RESULT.json').exists();assert h(Path(binary['path']).read_bytes())==plan['same_binary']==binary['sha256'];assert h(inputfile.read_bytes())==plan['input_sha256'];assert inputfile.stat().st_size==33237 and inputfile.read_bytes().startswith(b'test-history-arrivals 5\n');assert h((v/'OWNER_SOURCE.json').read_bytes())==plan['same_V2_source'];assert json.loads((v/'SOURCE_VALIDATION.json').read_text())['source_validation_complete'];assert not(r/'LAST.private.current').exists()
 cpus={14,15,16,17};comp=[];overlap=[];active=[]
 for line in subprocess.check_output(['ps','-eo','pid,ppid,rss,comm,args'],text=True).splitlines()[1:]:
  fields=line.split(None,4)
  if len(fields)<5:continue
  pid,ppid,rss,comm,args=fields
  if comm in ['cargo','rustc','holonics']or comm.startswith('athena_precis'):
   try:aff=set(os.sched_getaffinity(int(pid)))
   except ProcessLookupError:continue
   active.append({'pid':int(pid),'rss_KiB':int(rss),'comm':comm,'cpus':sorted(aff)})
   if aff&cpus:overlap.append(active[-1])
 avail=int(next(x.split()[1]for x in Path('/proc/meminfo').read_text().splitlines()if x.startswith('MemAvailable:')))*1024;assert not overlap and avail>=1073741824,{'overlapping_compute':overlap,'available_bytes':avail}
 save('ADMISSION.json',{'unix_ns':time.time_ns(),'cpus':sorted(cpus),'threads':4,'reservation_bytes':1073741824,'available_bytes':avail,'other_compute':active,'overlap':overlap,'admitted':True});save('ASSOCIATION.json',{'source_sha256':h((v/'SOURCE.json').read_bytes()),'owner_source_sha256':plan['same_V2_source'],'binary':binary,'source_validation_sha256':h((v/'SOURCE_VALIDATION.json').read_bytes()),'input_path':str(inputfile),'input_sha256':plan['input_sha256'],'prior_stopped_result_sha256':h((v/'CONTINUATION_RESULT.json').read_bytes()),'explicit_authorized_operational_rebudget':True,'old_per_unit_forecast_not_stop_condition':True,'no_rebuild_or_tests_replayed':True})
 env=dict(os.environ,RAYON_NUM_THREADS='4',HOLONICS_STRAIN_HISTORY_RESUME='yes',HOLONICS_STRAIN_HISTORY_STEPS='3',HOLONICS_STRAIN_HISTORY_CAPTURE='yes')
 for key in ['HOLONICS_RESPONSE_PROFILE','HOLONICS_MIGRATION_PROFILE','HOLONICS_STRAIN_HISTORY_CHECKPOINT']:env.pop(key,None)
 runtime_start=time.monotonic_ns();last=runtime_start
 with inputfile.open('rb')as incoming:
  child=subprocess.Popen(['timeout','--kill-after=1','4s','taskset','-c','14-17',binary['path'],filter,'--exact','--nocapture','--test-threads=1'],cwd=v/'source',env=env,stdin=incoming,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True)
 fd=child.stdout.fileno();os.set_blocking(fd,False)
 with(r/'history.private.log').open('wb')as log:
  while True:
   remain=(4000000000-(time.monotonic_ns()-runtime_start))/1000000000
   if remain<=0:stop='fixed outer4s guard reached';terminate();break
   if not select.select([fd],[],[],remain)[0]:continue
   chunk=os.read(fd,1048576)
   if not chunk:break
   log.write(chunk);log.flush();buffer+=chunk
   while b'\n'in buffer:
    line,buffer=buffer.split(b'\n',1)
    if line.startswith(b'history_state_begin arrival='):assert frame is None;frame=int(line.split(b'=')[1]);parts=[]
    elif line.startswith(b'history_state_end arrival='):
     assert int(line.split(b'=')[1])==frame==6+len(frames);payload=b''.join(parts);assert payload.endswith(b'\n');payload=payload[:-1];assert payload.startswith(('test-history-arrivals '+str(frame)+'\n').encode());dest=r/'boundaries'/('arrival-'+str(frame)+'.private.current');dest.parent.mkdir(exist_ok=True);assert not dest.exists();tmp=dest.with_suffix('.new');tmp.write_bytes(payload);os.replace(tmp,dest);tmp=r/'LAST.private.new';tmp.write_bytes(payload);os.replace(tmp,r/'LAST.private.current');frames.append({'arrival':frame,'path':str(dest),'sha256':h(payload),'bytes':len(payload),'separator_LF_removed':1});frame=None;parts=[]
    elif frame is not None:parts.append(line+b'\n')
    else:
     text=line.decode(errors='replace')
     if 'history_resumed completed_arrivals=5'in text and 'native_state_equal=true'in text:cold=True
     if 'history_progress arrival='in text:
      fields={k:int(val)for k,val in re.findall(r'([a-z_]+)=([0-9]+)',text)};now=time.monotonic_ns();fields['observed_whole_interval_ns']=now-last;last=now;assert fields['arrival']==6+len(progress);assert frames[-1]['arrival']==fields['arrival'];progress.append(fields);print(json.dumps({'phase':'arrival',**fields}),flush=True);save('PROGRESS.json',{'frames':frames,'progress':progress})
      rss=0
      for pid in [child.pid,*map(int,Path('/proc',str(child.pid),'task',str(child.pid),'children').read_text().split())]:
       try:rss+=int(next(x.split()[1]for x in Path('/proc',str(pid),'status').read_text().splitlines()if x.startswith('VmRSS:')))*1024
       except (FileNotFoundError,StopIteration):pass
      if rss>1073741824:stop='runtime1GiB memory reservation exceeded';terminate()
   if stop:break
  _,status,u=os.wait4(child.pid,0);code=os.waitstatus_to_exitcode(status);peak=u.ru_maxrss;wall=time.monotonic_ns()-runtime_start
 assert h(inputfile.read_bytes())==plan['input_sha256'];text=(r/'history.private.log').read_text();assert cold,'cold native-state equality marker absent';assert 'panicked at'not in text and 'test result: FAILED'not in text
except BaseException as e:
 failure=str(e);save('FAILURE.json',{'error':failure,'traceback':traceback.format_exc()})
 if child is not None:
  terminate()
  try:os.wait4(child.pid,0)
  except ChildProcessError:pass
complete=failure is None and stop is None and code==0 and [x['arrival']for x in progress]==[6,7,8]and [x['arrival']for x in frames]==[6,7,8]and re.findall(r'test result: ok\. (\d+) passed;',(r/'history.private.log').read_text())==['1']
result={'complete':complete,'source_sha256':h((v/'SOURCE.json').read_bytes()),'owner_source_sha256':plan['same_V2_source'],'binary':binary,'explicit_root_operational_rebudget':True,'requested_arrivals':[6,7,8],'completed_arrivals':[x['arrival']for x in progress],'cold_native_state_equal':cold,'exit':code,'stop_reason':stop,'failure':failure,'wall_ns':wall,'projection_ns':3143533218,'fixed_guard_seconds':4,'peak_child_KiB':peak,'frames':frames,'progress':progress,'incomplete_frame_discarded':frame is not None,'original_input_sha256_unchanged':h(inputfile.read_bytes()),'private_log_sha256':h((r/'history.private.log').read_bytes())if(r/'history.private.log').exists()else None,'old_per_unit_forecast_used_as_stop':False,'numerical_parameters_changed':False,'rebuild_old_controls_or_first5_replayed':False,'primary_GPU_or_live_source_run':False};save('RESULT.json',result);print(json.dumps({k:val for k,val in result.items()if k not in ['frames','progress']}),flush=True)
body='ROOT-authorized SAME-V2 saved5->6..8 terminal. '+str(r/'RESULT.json')+' '+json.dumps(result)
for target in ['task01a13807-af4c-77c4-bd34-f3646b9d5007','task01a11863-55c8-76c0-9e04-e12f658610cd']:
 subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to',target,'--topic','ROOT-authorized-sameV2-saved5-arrivals6to8-ACTUAL-TERMINAL','--body',body],stdout=subprocess.DEVNULL)
