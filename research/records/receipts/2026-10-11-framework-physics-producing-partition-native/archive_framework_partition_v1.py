from pathlib import Path
import json,hashlib,gzip,shutil
N=Path(__file__).resolve().parent;W=Path('/home/b/Workspaces/holonics/.local/wt/complex-ns-integration-20261011')
D=W/'research/records/receipts/2026-10-11-framework-physics-producing-partition-native'
D.mkdir(parents=True,exist_ok=True)
def pin(p):
 h=hashlib.sha256();length=0
 with Path(p).open('rb') as f:
  while b:=f.read(2**20):h.update(b);length+=len(b)
 return {'sha256':h.hexdigest(),'bytes':length}
names=['complex-ns-framework-producing-plan-20261011-v1','complex-ns-framework-producing-owners-20261011-v1','complex-ns-framework-physics-consumer-20261011-v2-prepared','complex-ns-framework-physics-imports-20261011-v2-prepared']
for name in names:
 if (N/(name+'.acceptance.json')).exists():assert json.loads((N/(name+'.release.json')).read_text())['quiescence_confirmed']
files=set()
for name in names:files.update(p for p in N.glob(name+'.*') if p.is_file())
for name in ['framework-producing.COST_MODEL.v1.json','framework_producing_job_v1.py','prepare_framework_producing_v1.py','framework_prepared_consumer_job_v2.py','prepare_framework_prepared_consumer_v2.py','run_stage_runtime_aware_v1.py','prepare_framework_import_seal_v2.py','framework-physics.current-provider-namespace.v2.json','framework-physics.PREPARATION_REQUEST.v2.json','framework-physics.imports.v2.json','framework-physics.preparation.v2.json']:
 p=N/name
 if p.exists():files.add(p)
rows={}
for src in sorted(files):
 original=pin(src);compressed=src.suffix in ['.stdout','.stderr','.ndjson'] or original['bytes']>4*2**20
 dest=D/(src.name+('.gz' if compressed else ''))
 if not dest.exists():
  if compressed:
   with src.open('rb') as f,dest.open('xb') as out,gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0) as z:shutil.copyfileobj(f,z)
  else:
   with src.open('rb') as f,dest.open('xb') as out:shutil.copyfileobj(f,out)
 if compressed:
  with gzip.open(dest,'rb') as f:data=f.read()
  assert {'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}==original
 else:assert pin(dest)==original
 rows[dest.name]={'original_path':str(src),'original_pin':original,'archived_pin':pin(dest),'lossless_gzip':compressed}
terminal={}
for name in names:
 if (N/(name+'.acceptance.json')).exists():
  f=json.loads((N/(name+'.final.json')).read_text());a=json.loads((N/(name+'.acceptance.json')).read_text());r=json.loads((N/(name+'.release.json')).read_text())
  terminal[name]={'passed':a['passed'],'released':r['quiescence_confirmed'],'wall_ns':f.get('wall_ns'),'projection_ns':f.get('projection_ns'),'final_CPU_ns':f.get('final_CPU_ns'),'group_memory_peak_bytes':f.get('unit_properties',{}).get('MemoryPeak')}
for filename,body in [('TERMINAL.json',{'stages':terminal,'prior_failed_consumer_commit':'c479dbf1e','owner_ten_query_grade_reused':'conductive-repair.KERNEL_VALIDATION.v1.json','no_source_integration':True}),('ARCHIVE_SEAL.json',{'files':rows})]:
 with (D/filename).open('x') as f:json.dump(body,f,indent=2);f.write('\n')
print(json.dumps({'destination':str(D),'files':len(rows),'stages':terminal}))
