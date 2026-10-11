from pathlib import Path
import hashlib,json,subprocess,sys,time
q=Path(sys.argv[1]);c=json.loads(q.read_text());root=q.parent
owner=json.loads(Path(c['requires_accepted_whole_owner']).read_text())
assert owner['kernel_accepted'] and owner['selector_count_matches'] and owner['standard_axioms_only'] and owner['fresh_target_built']
assert json.loads(Path(c['owner_stage_acceptance']).read_text())['passed']
assert json.loads(Path(c['owner_stage_release']).read_text())['quiescence_confirmed']
def pin(p):
 data=Path(p).read_bytes();return {'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}
assert pin(c['owner_source'])['sha256']==c['expected_corrected_source_sha256']
for p,expected in c['accepted_owner_parts'].items():assert pin(p)==expected,('owner part changed before consumer',p)
assert all(not Path(p).exists() for p in c['accepted_owner_optional_absent']), 'owner optional part appeared'
assert 'import Holonics.Physics.ConductiveFluidReflection' in Path(c['source']).read_text().splitlines()
start=time.monotonic_ns()
with (root/(c['label']+'.command.stdout')).open('xb') as out,(root/(c['label']+'.command.stderr')).open('xb') as err:
 done=subprocess.run(c['argv'],cwd=c['cwd'],stdout=out,stderr=err)
wall=time.monotonic_ns()-start
s=(root/(c['label']+'.command.stdout')).read_bytes();e=(root/(c['label']+'.command.stderr')).read_bytes()
sys.stdout.buffer.write(s);sys.stdout.buffer.flush();sys.stderr.buffer.write(e);sys.stderr.buffer.flush()
sorry=b"declaration uses 'sorry'" in s+e or b'sorryAx' in s+e
unchanged=all(not Path(p).exists() for p in c['accepted_owner_optional_absent']) and pin(c['owner_source'])['sha256']==c['expected_corrected_source_sha256'] and all(pin(p)==expected for p,expected in c['accepted_owner_parts'].items())
fresh=('Built '+c['target']).encode() in s
objects={p:pin(p) for p in c['consumer_parts'] if Path(p).is_file()}
accepted=done.returncode==0 and not sorry and unchanged and fresh and len(objects)==len(c['consumer_parts'])
r={'label':c['label'],'argv':c['argv'],'target':c['target'],'exit':done.returncode,'command_wall_ns':wall,'expected_command_exit':accepted,'kernel_command_passed':accepted,'native_acceptance':accepted,'sorry_rejected':sorry,'fresh_consumer_built':fresh,'accepted_owner_source_and_parts_unchanged':unchanged,'source_pin':pin(c['source']),'consumer_parts':objects,'stdout_SHA256':hashlib.sha256(s).hexdigest(),'stderr_SHA256':hashlib.sha256(e).hexdigest(),'plan_only':False,'owner_ten_query_acceptance_reused':True,'claim_scope':'Actual Framework.Physics importing repaired whole owner; does not certify terminal PDE/global hypotheses.'}
with (root/(c['label']+'.RESULT.json')).open('x') as f:json.dump(r,f,indent=2);f.write('\n')
print(json.dumps(r),flush=True)
raise SystemExit(0 if accepted else done.returncode or 125)
