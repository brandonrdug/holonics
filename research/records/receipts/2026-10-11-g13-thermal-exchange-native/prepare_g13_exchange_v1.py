from pathlib import Path
import hashlib,json,re
N=Path(__file__).resolve().parent;V=N.parent;G=V/'thermal-g13';W=Path('/home/b/Workspaces/holonics/.local/wt/complex-ns-integration-20261011')
def pin(p):
 h=hashlib.sha256();count=0
 with Path(p).open('rb') as f:
  while b:=f.read(2**20):h.update(b);count+=len(b)
 return {'sha256':h.hexdigest(),'bytes':count}
def save(p,v):
 with p.open('x') as f:json.dump(v,f,indent=2);f.write('\n')
source=G/'lean/Holonics/Physics/Thermal/Exchange.lean';assert pin(source)['sha256']=='5c44e3728d63edc56c46fb75b0adc52971b019471a7c1695a47731a1957546bb'
selectors=re.findall(r'^#print axioms (\w+)',source.read_text(),re.M);assert len(selectors)==12
ns={'copies':[{'module':'Holonics.Physics.TwoCellEntropyTransport','source_pin':pin(G/'lean/Holonics/Physics/TwoCellEntropyTransport.lean'),'parts':{'main':{'path':str(G/'lean/.lake/build/lib/lean/Holonics/Physics/TwoCellEntropyTransport.olean'),'pin':pin(G/'lean/.lake/build/lib/lean/Holonics/Physics/TwoCellEntropyTransport.olean')}},'accepted_current_closure':str(N/'framework-physics.preparation.v2.json')}]}
nsfile=N/'g13-exchange.provider-namespace.v1.json';save(nsfile,ns)
q=json.loads((N/'conductive-repair.PREPARATION_REQUEST.v2.json').read_text())
q.update(target='Holonics.Physics.Thermal.Exchange',source=str(source),accepted_foreign_graph=str(N/'framework-physics.imports.v2.json'),provider_namespace=str(nsfile),seal_output=str(N/'g13-exchange.imports.v1.json'),preparation_receipt=str(N/'g13-exchange.preparation.v1.json'))
q['object_roots']=[p.replace(str(W),str(G)) for p in q['object_roots']];q['source_roots']=[p.replace(str(W),str(G)) for p in q['source_roots']]
q['code_inputs']=[p for p in q['code_inputs'] if not p.startswith(str(N))]+[str(nsfile),str(G/'SOURCE_SNAPSHOT.json'),str(N/'framework-physics.preparation.v2.json')]
q['lookup_repair']='New G13 source on an owned source/cache snapshot; complete current accepted Framework foreign catalogue reused only with matching source SHA and present-file identities. Imported custom source/object parts in copied first namespace freshly read. Copied original Exchange object is not accepted for changed target.'
qp=N/'g13-exchange.PREPARATION_REQUEST.v1.json';save(qp,q)
label='g13-exchange-imports-20261011-v1';c=json.loads((N/'complex-ns-conductive-repair-imports-20261011-v2.config.json').read_text());oldq=str(N/'conductive-repair.PREPARATION_REQUEST.v2.json')
paths=[str(qp) if p==oldq else p.replace(str(W),str(G)) for p in c['inputs']]+q['code_inputs']+[q['accepted_foreign_graph'],str(N/'run_stage_runtime_aware_v1.py')]
c.update(label=label,scope_unit='holonics-prune-admission-'+label,cwd=str(G),inputs=sorted(set(paths)),outputs=[q['preparation_receipt']],scope='Exact frozen G13 Thermal.Exchange complete source/import preparation; no compiler, independent of unchanged accepted Conductive cache')
c['argv'][-1]=str(qp);c['expected_inputs']={p:pin(p) for p in c['inputs']}
c['allocation_basis']={'unit':'Complete current import preparation','largest_prior_measured_whole_ns':43356026647,'projection_ns':60000000000,'new_target_read_unmeasured':True,'resident_bytes':8589934592,'threads':1}
save(N/(label+'.config.json'),c)
compiler=json.loads((N/'conductive-repair.COMPILER_REQUEST.v2.json').read_text());compiler.update(target=q['target'],source=str(source),import_seal=q['seal_output'],compiler_stdout=str(N/'g13-exchange.compiler.v1.stdout'),compiler_stderr=str(N/'g13-exchange.compiler.v1.stderr'),expected_selectors=selectors,kernel_receipt=str(N/'g13-exchange.KERNEL_VALIDATION.v1.json'),corrected_source_commit='a10a45110740a00bd55793a6d865d56ce0687abc',corrected_source_sha256=pin(source)['sha256'])
compiler['compiler_argv']=[p.replace(str(W),str(G)) for p in compiler['compiler_argv']];compiler['compiler_argv'][-1]='+'+q['target']+':olean'
save(N/'g13-exchange.COMPILER_REQUEST.v1.json',compiler)
readiness={'state':'prepared_waiting_Opus_quiet_event','source_snapshot':str(G/'SOURCE_SNAPSHOT.json'),'preparation_label':label,'whole_owner_selectors':selectors,'whole_owner_fixed_wall_ns':180000000000,'consumer_targets':['Holonics.Physics.Thermal','Holonics.Framework.Physics'],'consumer_fixed_wall_ns':180000000000,'postseal_fixed_wall_ns':60000000000,'resource_bytes':8589934592,'threads':1,'no_native_G13_launched':True,'quiet_request_message':'3d9ae9dde341498dbb1676406204f25c','Opus_routing_response':'2919ee6042764725911f6f1ca7812dec'}
save(G/'QUEUE_READY.v1.json',readiness)
print(json.dumps(readiness))
