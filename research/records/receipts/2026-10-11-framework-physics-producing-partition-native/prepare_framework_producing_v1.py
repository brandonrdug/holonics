from pathlib import Path
import hashlib,json
N=Path(__file__).resolve().parent
old='complex-ns-framework-physics-consumer-20261011-v1';label='complex-ns-framework-producing-owners-20261011-v1'
c=json.loads((N/(old+'.config.json')).read_text());q=json.loads((N/(old+'.REQUEST.json')).read_text());cost=json.loads((N/'framework-producing.COST_MODEL.v1.json').read_text())
def pin(p):
 b=Path(p).read_bytes();return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
q.update(label=label,targets=cost['required_targets'],producer_unit_upper_ns=cost['largest_measured_owner_unit_wall_ns'])
q['argv']=q['argv'][:-1]+['+'+t+':olean' for t in q['targets']]
q.pop('consumer_parts');q.pop('target');q.pop('source')
qpath=N/(label+'.REQUEST.json')
with qpath.open('x') as f:json.dump(q,f,indent=2);f.write('\n')
c.update(label=label,scope_unit='holonics-prune-admission-'+label,projection_ns=cost['fixed_projection_ns'],authorized_stage_wall_ceiling_ns=cost['fixed_projection_ns'],aggregate_cpu_limit_us=cost['fixed_aggregate_CPU_ceiling_us'],authorized_stage_cpu_ceiling_us=cost['fixed_aggregate_CPU_ceiling_us'],argv=['/usr/bin/python3','-B',str(N/'framework_producing_job_v1.py'),str(qpath)],outputs=[str(N/(label+'.RESULT.json'))],acceptance_flags={'expected_command_exit':True,'kernel_command_passed':True,'all_declared_producers_fresh':True,'accepted_owner_source_and_parts_unchanged':True},scope=cost['source_read_change'],allocation_basis=cost)
paths=[str(qpath) if p==str(N/(old+'.REQUEST.json')) else p for p in c['inputs']]
paths += [str(N/'framework_producing_job_v1.py'),str(N/'run_stage_runtime_aware_v1.py'),str(N/'framework-producing.COST_MODEL.v1.json')]+[str(N/('complex-ns-framework-producing-plan-20261011-v1'+s)) for s in ['.RESULT.json','.acceptance.json','.release.json']]
c['inputs']=sorted(set(paths));now={p:pin(p) for p in c['inputs']};changes=[p for p in c['inputs'] if p in c['expected_inputs'] and now[p]!=c['expected_inputs'][p]]
assert set(changes)<={str(Path(c['cwd'])/'lean/lakefile.toml')},changes
c['expected_inputs']=now
with (N/(label+'.config.json')).open('x') as f:json.dump(c,f,indent=2);f.write('\n')
print(json.dumps({'label':label,'pins':len(now),'changes':changes,'projection_ns':c['projection_ns']}))
