from pathlib import Path
import json,hashlib
N=Path(__file__).resolve().parent;G=N.parent/'thermal-g13';consumer='g13-thermal-consumer-20261011-v1'
def pin(p):
 h=hashlib.sha256();count=0
 with Path(p).open('rb') as f:
  while b:=f.read(2**20):h.update(b);count+=len(b)
 return {'sha256':h.hexdigest(),'bytes':count}
def save(p,v):
 with p.open('x') as f:json.dump(v,f,indent=2);f.write('\n')
assert json.loads((N/(consumer+'.acceptance.json')).read_text())['passed'];assert json.loads((N/(consumer+'.release.json')).read_text())['quiescence_confirmed']
r=json.loads((N/(consumer+'.REQUEST.json')).read_text());ns=json.loads((N/'g13-exchange.provider-namespace.v1.json').read_text());obj=G/'lean/.lake/build/lib/lean/Holonics/Physics/Thermal/Exchange.olean'
ns['copies'].append({'module':'Holonics.Physics.Thermal.Exchange','source_pin':r['owner_source_pin'],'parts':{'main':{'path':str(obj),'pin':pin(obj)}},'acceptance_receipt':r['owner_stage_acceptance'],'kernel_receipt':r['kernel_receipt']})
nsfile=N/'g13-thermal.provider-namespace.v1.json';save(nsfile,ns)
q=json.loads((N/'g13-exchange.PREPARATION_REQUEST.v1.json').read_text());q.update(target='Holonics.Physics.Thermal',source=r['consumer_source'],provider_namespace=str(nsfile),seal_output=str(N/'g13-thermal.imports.v1.json'),preparation_receipt=str(N/'g13-thermal.preparation.v1.json'))
q['code_inputs']=[p for p in q['code_inputs'] if p!=str(N/'g13-exchange.provider-namespace.v1.json')]+[str(nsfile),str(N/(consumer+'.RESULT.json')),r['kernel_receipt']]
q['lookup_repair']='Postseal actual newly accepted Thermal consumer, including Exchange and ViscousPort; unchanged Conductive source/cache remain in original integration tree. Current exact imported source and object parts sealed in copied private first namespace.'
qp=N/'g13-thermal.PREPARATION_REQUEST.v1.json';save(qp,q)
label='g13-thermal-imports-20261011-v1';c=json.loads((N/'g13-exchange-imports-20261011-v1.config.json').read_text());c.update(label=label,scope_unit='holonics-prune-admission-'+label,outputs=[q['preparation_receipt']],scope=q['lookup_repair']);c['argv'][-1]=str(qp)
c['inputs']=sorted(set([str(qp) if p==str(N/'g13-exchange.PREPARATION_REQUEST.v1.json') else p for p in c['inputs']]+q['code_inputs']+[str(N/(consumer+'.acceptance.json')),str(N/(consumer+'.release.json'))]))
c['expected_inputs']={p:pin(p) for p in c['inputs']};save(N/(label+'.config.json'),c)
print(json.dumps({'prepared':label,'pins':len(c['inputs']),'projection_ns':c['projection_ns']}))
