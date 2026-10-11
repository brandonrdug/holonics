from pathlib import Path
import hashlib,json
N=Path(__file__).resolve().parent;G=N.parent/'thermal-g13'
def pin(p):
 h=hashlib.sha256();count=0
 with Path(p).open('rb') as f:
  while b:=f.read(2**20):h.update(b);count+=len(b)
 return {'sha256':h.hexdigest(),'bytes':count}
for label in ['g13-exchange-plan-20261011-v2','g13-exchange-imports-20261011-v1']:
 assert json.loads((N/(label+'.acceptance.json')).read_text())['passed']
 assert json.loads((N/(label+'.release.json')).read_text())['quiescence_confirmed']
q=json.loads((N/'g13-exchange.COMPILER_REQUEST.v1.json').read_text());assert pin(q['source'])['sha256']==q['corrected_source_sha256']
label='g13-exchange-owner-20261011-v1';c=json.loads((N/'g13-exchange-imports-20261011-v1.config.json').read_text())
c.update(label=label,scope_unit='holonics-prune-admission-'+label,projection_ns=180000000000,authorized_stage_wall_ceiling_ns=180000000000,aggregate_cpu_limit_us=180000000,authorized_stage_cpu_ceiling_us=180000000,argv=['/usr/bin/python3','-B',str(N/'lake_owner_audit.py'),str(N/'g13-exchange.COMPILER_REQUEST.v1.json')],outputs=[q['kernel_receipt']],acceptance_flags={'kernel_accepted':True,'selector_count_matches':True,'standard_axioms_only':True,'fresh_target_built':True},scope='Whole frozen G13 Thermal.Exchange owner, all12actual source selectors; native development measurement and acceptance in one fresh source-matched read',allocation_basis={'new_producing_proofs_unmeasured':True,'default_unmeasured_fixed_ceiling_ns':180000000000,'largest_relevant_accepted_owner_wall_ns':20599101732,'largest_current_metadata_unit_ns':43356026647,'resident_bytes':8589934592,'threads':1,'accepted_Conductive_owner_and_consumer_not_repeated':True})
c['inputs']=sorted(set(c['inputs']+[str(N/'g13-exchange.COMPILER_REQUEST.v1.json'),str(N/'lake_owner_audit.py'),q['import_seal'],str(N/'g13-exchange.preparation.v1.json'),str(N/'g13-exchange.SOURCE_REVIEW.v1.json')]+[str(N/(l+s)) for l in ['g13-exchange-plan-20261011-v2','g13-exchange-imports-20261011-v1'] for s in ['.acceptance.json','.release.json']]))
c['expected_inputs']={p:pin(p) for p in c['inputs']}
with (N/(label+'.config.json')).open('x') as f:json.dump(c,f,indent=2);f.write('\n')
print(json.dumps({'prepared':label,'source_sha256':q['corrected_source_sha256'],'pins':len(c['inputs']),'projection_ns':c['projection_ns']}))
