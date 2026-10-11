from pathlib import Path
import hashlib,json
N=Path(__file__).resolve().parent;G=N.parent/'thermal-g13'
def pin(p):
 h=hashlib.sha256();count=0
 with Path(p).open('rb') as f:
  while b:=f.read(2**20):h.update(b);count+=len(b)
 return {'sha256':h.hexdigest(),'bytes':count}
def save(p,d):
 with p.open('x') as f:json.dump(d,f,indent=2);f.write('\n')
owner='g13-exchange-owner-20261011-v1';assert json.loads((N/(owner+'.acceptance.json')).read_text())['passed'];assert json.loads((N/(owner+'.release.json')).read_text())['quiescence_confirmed']
k=N/'g13-exchange.KERNEL_VALIDATION.v1.json';assert json.loads(k.read_text())['kernel_accepted']
label='g13-thermal-consumer-20261011-v1';compiler=json.loads((N/'g13-exchange.COMPILER_REQUEST.v1.json').read_text());argv=compiler['compiler_argv'].copy();argv[-1]='+Holonics.Physics.Thermal:olean'
base=G/'lean/.lake/build/lib/lean/Holonics/Physics/Thermal/Exchange'
source=G/'lean/Holonics/Physics/Thermal/Exchange.lean';assert pin(source)['sha256']==compiler['corrected_source_sha256']
targets=['Holonics.Physics.Thermal.ViscousPort','Holonics.Physics.Thermal'];sources={str(G/'lean'/(t.replace('.','/')+'.lean')):pin(G/'lean'/(t.replace('.','/')+'.lean')) for t in targets}
q={'label':label,'argv':argv,'cwd':str(G),'kernel_receipt':str(k),'owner_stage_acceptance':str(N/(owner+'.acceptance.json')),'owner_stage_release':str(N/(owner+'.release.json')),'owner_source':str(source),'owner_source_pin':pin(source),'accepted_owner_parts':{str(base)+suffix:pin(str(base)+suffix) for suffix in ['.olean','.ilean','.trace']},'accepted_owner_optional_absent':[str(base)+suffix for suffix in ['.olean.private','.olean.server','.ir','.ir.sig'] if not Path(str(base)+suffix).exists()],'consumer_source':str(G/'lean/Holonics/Physics/Thermal.lean'),'consumer_sources':sources,'required_fresh_targets':targets,'consumer_parts':{t:[str(G/'lean/.lake/build/lib/lean'/t.replace('.','/'))+suffix for suffix in ['.olean','.ilean','.trace']] for t in targets}}
qp=N/(label+'.REQUEST.json');save(qp,q)
c=json.loads((N/(owner+'.config.json')).read_text());c.update(label=label,scope_unit='holonics-prune-admission-'+label,argv=['/usr/bin/python3','-B',str(N/'g13_thermal_consumer_job_v1.py'),str(qp)],outputs=[str(N/(label+'.RESULT.json'))],acceptance_flags={'expected_command_exit':True,'kernel_command_passed':True,'fresh_consumer_built':True,'accepted_owner_source_and_parts_unchanged':True},scope='Actual G13 Thermal aggregate and ViscousPort consumers, exact newly accepted Exchange source/parts reused; no Conductive or Framework.Physics repeat',allocation_basis={'whole_owner_development_wall_ns':json.loads((N/(owner+'.final.json')).read_text())['wall_ns'],'fixed_unmeasured_consumer_ceiling_ns':180000000000,'resident_bytes':8589934592,'threads':1,'declared_target_count':1,'affected_fresh_consumers':targets})
c['inputs']=sorted(set(c['inputs']+[str(qp),str(N/'g13_thermal_consumer_job_v1.py'),str(k),q['owner_stage_acceptance'],q['owner_stage_release']]+list(q['accepted_owner_parts'])))
c['expected_inputs']={p:pin(p) for p in c['inputs']};save(N/(label+'.config.json'),c)
print(json.dumps({'prepared':label,'pins':len(c['inputs']),'projection_ns':c['projection_ns']}))
