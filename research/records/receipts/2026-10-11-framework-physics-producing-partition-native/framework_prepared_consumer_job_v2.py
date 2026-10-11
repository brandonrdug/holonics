from pathlib import Path
import hashlib,json,runpy,sys
q=Path(sys.argv[1]);c=json.loads(q.read_text())
def pin(p):
 b=Path(p).read_bytes();return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
producer=json.loads(Path(c['requires_accepted_producing_partition']).read_text())
assert producer['native_acceptance'] and producer['all_declared_producers_fresh'] and producer['projection_error'] is None
assert json.loads(Path(c['producer_stage_acceptance']).read_text())['passed']
assert json.loads(Path(c['producer_stage_release']).read_text())['quiescence_confirmed']
for t,row in producer['producer_objects'].items():
 assert pin(Path(c['cwd'])/'lean'/(t.replace('.','/')+'.lean'))==row['source']
 for p,v in row['parts'].items():assert pin(p)==v,('changed producing part before consumer',p)
try:
 runpy.run_path(str(q.parent/'framework_consumer_job.py'),run_name='__main__')
except SystemExit as done:
 for t,row in producer['producer_objects'].items():
  assert pin(Path(c['cwd'])/'lean'/(t.replace('.','/')+'.lean'))==row['source']
  for p,v in row['parts'].items():assert pin(p)==v,('changed producing part after consumer',p)
 raise
