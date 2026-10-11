from pathlib import Path
import hashlib,json,subprocess,sys,time
q=Path(sys.argv[1]);c=json.loads(q.read_text());root=q.parent

def pin(p):
 b=Path(p).read_bytes();return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def verify():
 k=json.loads(Path(c['kernel_receipt']).read_text())
 assert k['kernel_accepted'] and k['selector_count_matches'] and k['standard_axioms_only'] and len(k['axioms'])==12
 assert json.loads(Path(c['owner_stage_acceptance']).read_text())['passed']
 assert json.loads(Path(c['owner_stage_release']).read_text())['quiescence_confirmed']
 assert pin(c['owner_source'])==c['owner_source_pin']
 assert all(pin(p)==expected for p,expected in c['accepted_owner_parts'].items())
 assert all(not Path(p).exists() for p in c['accepted_owner_optional_absent'])
 for p,v in c['consumer_sources'].items():assert pin(p)==v
 assert 'import Holonics.Physics.Thermal.Exchange' in Path(c['consumer_source']).read_text().splitlines()
 assert 'import Holonics.Physics.Thermal.ViscousPort' in Path(c['consumer_source']).read_text().splitlines()
verify();start=time.monotonic_ns()
with (root/(c['label']+'.command.stdout')).open('xb') as out,(root/(c['label']+'.command.stderr')).open('xb') as err:
 completed=subprocess.run(c['argv'],cwd=c['cwd'],stdout=out,stderr=err)
wall=time.monotonic_ns()-start;verify()
s=(root/(c['label']+'.command.stdout')).read_bytes();e=(root/(c['label']+'.command.stderr')).read_bytes()
sys.stdout.buffer.write(s);sys.stdout.buffer.flush();sys.stderr.buffer.write(e);sys.stderr.buffer.flush()
sorry=b"declaration uses 'sorry'" in s+e or b'sorryAx' in s+e
fresh={t:('Built '+t+' (').encode() in s for t in c['required_fresh_targets']}
parts={t:{p:pin(p) for p in paths if Path(p).is_file()} for t,paths in c['consumer_parts'].items()}
accepted=completed.returncode==0 and not sorry and all(fresh.values()) and all(len(v)==3 for v in parts.values())
r={'label':c['label'],'argv':c['argv'],'exit':completed.returncode,'command_wall_ns':wall,'expected_command_exit':accepted,'kernel_command_passed':accepted,'native_acceptance':accepted,'fresh_consumer_built':all(fresh.values()),'fresh_targets':fresh,'accepted_owner_source_and_parts_unchanged':True,'consumer_sources':c['consumer_sources'],'consumer_parts':parts,'sorry_rejected':sorry,'stdout_SHA256':hashlib.sha256(s).hexdigest(),'stderr_SHA256':hashlib.sha256(e).hexdigest(),'owner_twelve_query_acceptance_reused':True,'completed_Conductive_owner_consumer_not_repeated':True,'claim_scope':'Actual existing Thermal aggregate and ViscousPort consume the newly accepted Exchange module; finite-bath protocol statements retain their conditions.'}
with (root/(c['label']+'.RESULT.json')).open('x') as f:json.dump(r,f,indent=2);f.write('\n')
print(json.dumps(r),flush=True);raise SystemExit(0 if accepted else completed.returncode or 125)
