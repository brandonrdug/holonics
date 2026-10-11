from pathlib import Path
import hashlib,json,gzip,shutil
N=Path(__file__).resolve().parent;G=N.parent/'thermal-g13';W=Path('/home/b/Workspaces/holonics/.local/wt/complex-ns-integration-20261011')
D=W/'research/records/receipts/2026-10-11-g13-thermal-exchange-native';D.mkdir(parents=True,exist_ok=True)
def pin(p):
 h=hashlib.sha256();count=0
 with Path(p).open('rb') as f:
  while b:=f.read(2**20):h.update(b);count+=len(b)
 return {'sha256':h.hexdigest(),'bytes':count}
def save(p,v):
 with p.open('x') as f:json.dump(v,f,indent=2);f.write('\n')
# Technical native artifacts only. Private mailbox originals and deliveries remain local.
files={p for p in N.glob('g13-*') if p.is_file()}
for name in ['g13_bounded_plan_v1.py','g13_bounded_plan_v2.py','g13_thermal_consumer_job_v1.py','prepare_g13_exchange_v1.py','prepare_g13_owner_after_imports_v1.py','prepare_g13_owner_after_imports_v2.py','prepare_g13_consumer_after_owner_v1.py','prepare_g13_postseal_after_consumer_v1.py','run_stage_runtime_aware_v1.py','archive_g13_terminal_v1.py']:
 p=N/name
 if p.exists():files.add(p)
# Source snapshot metadata and exact public candidate bytes are reproducibility evidence.
files.add(G/'SOURCE_SNAPSHOT.json');files.add(G/'lean/Holonics/Physics/Thermal/Exchange.lean')
rows={}
for src in sorted(files):
 assert 'agent-mailbox' not in str(src) and 'mailbox' not in src.name
 original=pin(src);compress=src.suffix in ['.stdout','.stderr','.ndjson'] or original['bytes']>4*2**20
 name='source-Exchange.lean' if src.name=='Exchange.lean' else src.name
 dst=D/(name+('.gz' if compress else ''))
 if compress:
  with src.open('rb') as f,dst.open('xb') as out,gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0) as z:shutil.copyfileobj(f,z)
  with gzip.open(dst,'rb') as f:
   h=hashlib.sha256();count=0
   while b:=f.read(2**20):h.update(b);count+=len(b)
  assert {'sha256':h.hexdigest(),'bytes':count}==original
 else:
  with src.open('rb') as f,dst.open('xb') as out:shutil.copyfileobj(f,out)
  assert pin(dst)==original
 rows[dst.name]={'original_path':str(src),'original_pin':original,'archived_pin':pin(dst),'lossless_gzip':compress}
stages={}
for label in ['g13-exchange-plan-20261011-v2','g13-exchange-imports-20261011-v1','g13-exchange-owner-20261011-v1','g13-thermal-consumer-20261011-v1','g13-thermal-imports-20261011-v1']:
 a=N/(label+'.acceptance.json')
 if not a.exists():continue
 assert json.loads((N/(label+'.release.json')).read_text())['quiescence_confirmed']
 f=json.loads((N/(label+'.final.json')).read_text());pub=N/(label+'.publication.json');pub=json.loads(pub.read_text()) if pub.exists() else {}
 stages[label]={'passed':json.loads(a.read_text())['passed'],'released':True,'wall_ns':f.get('wall_ns'),'projection_ns':f.get('projection_ns'),'aggregate_CPU_ns':f.get('final_CPU_ns'),'group_memory_peak_bytes':f.get('unit_properties',{}).get('MemoryPeak'),'peak_child_RSS_KiB':pub.get('outcome',{}).get('peak_child_RSS_KiB'),'outer_error':f.get('outer_error'),'measured_to_projected':{'numerator':f.get('wall_ns'),'denominator':f.get('projection_ns')}}
owner=N/'g13-exchange.KERNEL_VALIDATION.v1.json';consumer=N/'g13-thermal-consumer-20261011-v1.RESULT.json';post=N/'g13-thermal.preparation.v1.json'
summary={'source_commit':'a10a45110740a00bd55793a6d865d56ce0687abc','source_pin':pin(G/'lean/Holonics/Physics/Thermal/Exchange.lean'),'accepted_base':'50a4f18d76a1d786a6d6d510eac12f05fca4e212','stages':stages,'owner_kernel':json.loads(owner.read_text()) if owner.exists() else None,'actual_consumer':json.loads(consumer.read_text()) if consumer.exists() else None,'complete_post_import_seal':json.loads(post.read_text()) if post.exists() else None,'terminal_accepted':len(stages)==5 and all(v['passed'] for v in stages.values()),'completed_Conductive_acceptance_not_repeated':True,'private_mailbox_deliveries_exported':False,'private_mailbox_originals_preserved_locally':True,'record_scope':'Exact finite-bath law candidate and actual maintained Thermal aggregate; Rust G13 evidence is independent.'}
save(D/'CURRENT_VALIDATION.json',summary);save(D/'ARCHIVE_SEAL.json',{'files':rows,'private_mailbox_deliveries_exported':False})
print(json.dumps({'destination':str(D),'files':len(rows),'terminal_accepted':summary['terminal_accepted'],'stages':stages}))
