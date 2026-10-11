from pathlib import Path
import hashlib,json
N=Path(__file__).resolve().parent
old='complex-ns-framework-physics-consumer-20261011-v1';label='complex-ns-framework-physics-consumer-20261011-v2-prepared';plabel='complex-ns-framework-producing-owners-20261011-v1'
def pin(p):
 b=Path(p).read_bytes();return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
assert json.loads((N/(plabel+'.acceptance.json')).read_text())['passed']
assert json.loads((N/(plabel+'.release.json')).read_text())['quiescence_confirmed']
pr=json.loads((N/(plabel+'.RESULT.json')).read_text());assert pr['native_acceptance'] and pr['all_declared_producers_fresh']
c=json.loads((N/(old+'.config.json')).read_text());q=json.loads((N/(old+'.REQUEST.json')).read_text())
q.update(label=label,requires_accepted_producing_partition=str(N/(plabel+'.RESULT.json')),producer_stage_acceptance=str(N/(plabel+'.acceptance.json')),producer_stage_release=str(N/(plabel+'.release.json')))
qpath=N/(label+'.REQUEST.json')
with qpath.open('x') as f:json.dump(q,f,indent=2);f.write('\n')
c.update(label=label,scope_unit='holonics-prune-admission-'+label,argv=['/usr/bin/python3','-B',str(N/'framework_prepared_consumer_job_v2.py'),str(qpath)],outputs=[str(N/(label+'.RESULT.json'))],scope='Actual Framework.Physics after newly accepted named12producer partition; original180s cap retained, whole10owner reused',allocation_basis={'prior_fixed_consumer_ns':180000000000,'unchanged_ceiling':True,'changed_declared_import_read':'Twelve previously stale producers are now source-matched freshly accepted in separate named producing partition.','producer_receipt':q['requires_accepted_producing_partition'],'failed_consumer_evidence_commit':'c479dbf1e'})
paths=[str(qpath) if p==str(N/(old+'.REQUEST.json')) else p for p in c['inputs']]
paths += [str(N/'framework_prepared_consumer_job_v2.py'),str(N/'run_stage_runtime_aware_v1.py'),q['requires_accepted_producing_partition'],q['producer_stage_acceptance'],q['producer_stage_release']]
for row in pr['producer_objects'].values():paths+=list(row['parts'])
c['inputs']=sorted(set(paths));now={p:pin(p) for p in c['inputs']};changes=[p for p in c['inputs'] if p in c['expected_inputs'] and now[p]!=c['expected_inputs'][p]]
assert set(changes)<={str(Path(c['cwd'])/'lean/lakefile.toml')},changes
c['expected_inputs']=now
with (N/(label+'.config.json')).open('x') as f:json.dump(c,f,indent=2);f.write('\n')
print(json.dumps({'label':label,'pins':len(now),'changes':changes,'projection_ns':c['projection_ns']}))
