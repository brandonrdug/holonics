from pathlib import Path
import hashlib,json,re
p=Path(__file__).resolve().parent
r=json.loads((p/'RESULT.json').read_text());c=json.loads((p/'RUN_CONFIG_PROJECTION.json').read_text())
a=json.loads((p/'SOURCE_ASSOCIATION.json').read_text());text=(p/'consumer.log').read_text()
assert hashlib.sha256((p/'consumer.log').read_bytes()).hexdigest()==r['log_sha256']
units=[]
for line in text.splitlines():
 if line.startswith('unit='):
  units.append({k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',line)})
works=[]
for line in text.splitlines():
 if line.startswith('conditional_work '):
  unit=int(re.search(r'unit=(\d+)',line).group(1))
  counts={k:int(v) for k,v in re.findall(r'(\w+): (\d+)',line)}
  assert counts['prefix_reads']<=counts['prefix_read_bound']
  assert counts['terminal_words']<=counts['terminal_word_bound']
  assert counts['full_aperture_preflights']==counts['terminal_words']
  works.append({'unit':unit,**counts})
pubs=[line for line in text.splitlines() if line.startswith('local_publication ')]
final=[line for line in text.splitlines() if line.startswith(('source_streams=','actual generated raw bytes ','actual UTF8 reading ','held source regions','UTF8 unresolved'))]
if r['exit']==0:
 assert len(units)==c['actual_sections']==len(works)==len(pubs)
 assert all(x['landmarks']==4 and x['receiving']==4 for x in ({k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',line)} for line in pubs))
 assert len([x for x in final if x.startswith('source_streams=')])==1
 assert r['immutable_bindings_unchanged']
summary={'grade':'completed bounded public actual-ingress observation' if r['exit']==0 else 'incomplete bounded observation','source_manifest_sha256':r['source_manifest_sha256'],'binary_sha256':a['native_binary_custody_sha256'],'public_input_sha256':c['input_sha256'],'seed_bytes':c['seed_bytes'],'requested_actual_sections':c['actual_sections'],'complete_unit_readings':units,'conditional_owner_attempts':works,'actual_local_publications':pubs,'whole_output_and_completion_lines':final,'runtime':r,'qualification':'Conservative conditional cover traversal, no global joint-MAP/coattainability/full-memory or rational-op count. Code-series square is independently executed in conditional_receiving_release controls; this CLI prints publication/output/work, not station model/tree code series. No claimed useful language, unseen-family learning, score improvement, cost crossover, cold, World or GPU grade.'}
assert summary==json.loads((p/'SUMMARY.json').read_text()), 'retained-log derivation differs from published summary'
index=json.loads((p/'INDEX.json').read_text())
assert all(hashlib.sha256((p/n).read_bytes()).hexdigest()==digest for n,digest in index.items())
result={'summary_reconstructed_exactly':True,'original_payload_hashes_checked':len(index),'native_numerical_work_replayed':False,'scope':'pure retained-public-artifact derivation, no build/Word/candidate/teacher/publication'}
(p/'PUBLIC_VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
