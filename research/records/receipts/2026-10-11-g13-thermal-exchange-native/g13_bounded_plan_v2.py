from pathlib import Path
import hashlib,json,re,subprocess,sys,time
q=Path(sys.argv[1]);c=json.loads(q.read_text());root=q.parent;start=time.monotonic_ns()
with (root/(c['label']+'.command.stdout')).open('xb') as out,(root/(c['label']+'.command.stderr')).open('xb') as err:
 p=subprocess.run(c['argv'],cwd=c['cwd'],stdout=out,stderr=err)
s=(root/(c['label']+'.command.stdout')).read_bytes();e=(root/(c['label']+'.command.stderr')).read_bytes()
required=[];in_list=False
for line in (s+b'\n'+e).decode(errors='replace').splitlines():
 if 'Some required targets logged failures:' in line:in_list=True;continue
 if in_list:
  m=re.fullmatch(r'\s*- (Holonics\.[\w.]+)(?::olean)?\s*',line)
  if m:required.append(m[1])
  elif line.strip():in_list=False
# A valid changed-source plan has only the declared owner stale; cached imports must be ready.
accepted=p.returncode==3 and required==[c['target']] and b'sorryAx' not in s+e
r={'label':c['label'],'argv':c['argv'],'exit':p.returncode,'command_wall_ns':time.monotonic_ns()-start,'expected_command_exit':accepted,'cached_imports_ready':accepted,'required_targets':required,'plan_only':True,'native_acceptance':False,'compiler_launched':False,'stdout_SHA256':hashlib.sha256(s).hexdigest(),'stderr_SHA256':hashlib.sha256(e).hexdigest()}
with (root/(c['label']+'.RESULT.json')).open('x') as f:json.dump(r,f,indent=2);f.write('\n')
print(json.dumps(r),flush=True);raise SystemExit(0 if accepted else 125)
