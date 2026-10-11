from pathlib import Path
import json,hashlib,importlib.util
N=Path(__file__).resolve().parent
label='complex-ns-framework-physics-imports-20261011-v2-prepared'
consumer='complex-ns-framework-physics-consumer-20261011-v2-prepared'
assert json.loads((N/(consumer+'.acceptance.json')).read_text())['passed']
assert json.loads((N/(consumer+'.release.json')).read_text())['quiescence_confirmed']
r=json.loads((N/(consumer+'.REQUEST.json')).read_text());W=Path(r['cwd'])
def pin(path):
 b=Path(path).read_bytes();return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
ns=json.loads((N/'conductive.current-provider-namespace.json').read_text())
base=W/'lean/.lake/build/lib/lean/Holonics/Physics/ConductiveFluidReflection.olean'
ns['copies'].append({'module':'Holonics.Physics.ConductiveFluidReflection','source_pin':pin(r['owner_source']),'parts':{'main':{'path':str(base),'pin':pin(base)}},'acceptance_receipt':r['owner_stage_acceptance'],'kernel_receipt':r['requires_accepted_whole_owner']})
provider=N/'framework-physics.current-provider-namespace.v2.json'
provider.write_text(json.dumps(ns,indent=2)+'\n')
q=json.loads((N/'conductive-repair.PREPARATION_REQUEST.v2.json').read_text())
q['target']=r['target'];q['source']=r['source'];q['provider_namespace']=str(provider)
q['seal_output']=str(N/'framework-physics.imports.v2.json');q['preparation_receipt']=str(N/'framework-physics.preparation.v2.json')
q['code_inputs']=[x for x in q['code_inputs'] if not x.endswith('conductive.current-provider-namespace.json')]+[str(provider),str(N/(consumer+'.RESULT.json')),str(N/'conductive-repair.KERNEL_VALIDATION.v1.json'),str(N/'conductive-repair.SOURCE_IDENTITY.json')]
q['lookup_repair']='Actual fresh Framework.Physics consumer succeeded; complete current ordered source/parts postseal. Foreign headers/catalog unchanged; private custom source/objects read freshly; accepted repaired whole owner pinned explicitly. No compiler or dependency rebuild in this preparation.'
qp=N/'framework-physics.PREPARATION_REQUEST.v2.json';qp.write_text(json.dumps(q,indent=2)+'\n')
c=json.loads((N/'complex-ns-conductive-repair-imports-20261011-v2.config.json').read_text())
c['label']=label;c['scope_unit']='holonics-prune-admission-'+label;c['argv'][-1]=str(qp);c['outputs']=[q['preparation_receipt']]
c['scope']='Complete current ordered import seal for actual newly accepted Framework.Physics consumer, no compiler'
c['allocation_basis']={'reason':'Same60s/8GiB/oneCPU metadata preparation ceiling; full foreign imported closure extends cached current source-SHA graph, unused historical paths excluded. Previous complete preparation largest12743458868ns; Framework entire read unmeasured but new source closure count declared.'}
oldq=str(N/'conductive-repair.PREPARATION_REQUEST.v2.json');paths=[str(qp) if x==oldq else x for x in c['inputs']]+q['code_inputs']+[str(N/'run_stage_runtime_aware_v1.py')]+[str(N/(consumer+'.acceptance.json')),str(N/(consumer+'.release.json'))]
c['inputs']=sorted(set(paths));newpins={x:pin(x) for x in c['inputs']};changes=[x for x in c['inputs'] if x in c['expected_inputs'] and c['expected_inputs'][x]!=newpins[x]]
assert set(changes)<={str(W/'lean/lakefile.toml')},changes
c['expected_inputs']=newpins
with (N/(label+'.config.json')).open('x') as f:json.dump(c,f,indent=2);f.write('\n')
print(json.dumps({'prepared':label,'inputs':len(paths),'projection_ns':c['projection_ns'],'compiler_launched':False}))
