from pathlib import Path
import hashlib,json,subprocess,sys,time,re,os,signal
q=Path(sys.argv[1]);c=json.loads(q.read_text());root=q.parent

def pin(p):
 b=Path(p).read_bytes();return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def prerequisites():
 assert json.loads(Path(c['owner_stage_acceptance']).read_text())['passed']
 assert json.loads(Path(c['owner_stage_release']).read_text())['quiescence_confirmed']
 assert json.loads(Path(c['requires_accepted_whole_owner']).read_text())['kernel_accepted']
 assert pin(c['owner_source'])['sha256']==c['expected_corrected_source_sha256']
 assert all(pin(p)==v for p,v in c['accepted_owner_parts'].items())
 assert all(not Path(p).exists() for p in c['accepted_owner_optional_absent'])
prerequisites();start=time.monotonic_ns();durations=[];projection_error=None
with (root/(c['label']+'.command.stdout')).open('xb') as out,(root/(c['label']+'.command.stderr')).open('xb') as err:
 p=subprocess.Popen(c['argv'],cwd=c['cwd'],stdout=subprocess.PIPE,stderr=err,start_new_session=True)
 for line in p.stdout:
  out.write(line);out.flush()
  if b'Built Holonics.' in line or re.search(rb'error|panic|Killed|exit',line,re.I):
   sys.stdout.buffer.write(line);sys.stdout.buffer.flush()
  m=re.search(rb'Built (Holonics\.[\w.]+) \(([0-9]+)(?:\.([0-9]+))?s\)',line)
  if m:
   whole=int(m[2]);fraction=m[3] or b'';grain=10**9//(10**len(fraction));ns=whole*10**9+(int(fraction)*grain if fraction else 0)
   durations.append({'target':m[1].decode(),'Lake_display_lower_ns':ns,'display_grain_ns':grain,'elapsed_ns':time.monotonic_ns()-start})
   if ns>c['producer_unit_upper_ns']:
    projection_error=durations[-1];os.killpg(p.pid,signal.SIGTERM);break
 if projection_error:
  try:p.wait(timeout=1)
  except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
 else:p.wait()
wall=time.monotonic_ns()-start;prerequisites()
s=(root/(c['label']+'.command.stdout')).read_bytes();e=(root/(c['label']+'.command.stderr')).read_bytes()
objects={}
fresh={t:('Built '+t+' (').encode() in s for t in c['targets']}
for t in c['targets']:
 base=Path(c['cwd'])/'lean/.lake/build/lib/lean'/t.replace('.','/')
 objects[t]={'source':pin(Path(c['cwd'])/'lean'/ (t.replace('.','/')+'.lean')),'parts':{str(base)+suffix:pin(str(base)+suffix) for suffix in ['.olean','.ilean','.trace'] if Path(str(base)+suffix).is_file()}}
sorry=b"declaration uses 'sorry'" in s+e or b'sorryAx' in s+e
accepted=p.returncode==0 and not sorry and projection_error is None and all(fresh.values()) and all(len(v['parts'])==3 for v in objects.values())
r={'label':c['label'],'argv':c['argv'],'exit':p.returncode,'command_wall_ns':wall,'expected_command_exit':accepted,'kernel_command_passed':accepted,'native_acceptance':accepted,'all_declared_producers_fresh':all(fresh.values()),'accepted_owner_source_and_parts_unchanged':True,'targets':c['targets'],'fresh':fresh,'producer_objects':objects,'unit_duration_readings':durations,'projection_error':projection_error,'sorry_rejected':sorry,'stdout_SHA256':hashlib.sha256(s).hexdigest(),'stderr_SHA256':hashlib.sha256(e).hexdigest(),'Framework_Physics_not_executed':True,'claim_scope':'Named producing partition only; actual Framework.Physics consumer acceptance separate.'}
with (root/(c['label']+'.RESULT.json')).open('x') as f:json.dump(r,f,indent=2);f.write('\n')
print(json.dumps(r),flush=True);raise SystemExit(0 if accepted else p.returncode or 125)
