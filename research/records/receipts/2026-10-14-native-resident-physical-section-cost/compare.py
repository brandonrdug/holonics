from pathlib import Path
import json,re,hashlib
B=Path(__file__).resolve().parent.parent
runs=[B/'physical-section-release-r1-v12',B/'physical-section-release-r2-v13']
rows=[]
for d in runs:
 result=json.loads((d/'RESULT.json').read_text());assert result['exit']==0 and result['source_unchanged'];assert len(result['units'])==4
 for unit in result['units']:
  assert unit['exit']==0
  log=d/(unit['name']+'.log');raw=log.read_bytes();assert hashlib.sha256(raw).hexdigest()==unit['log_sha256']
  text=raw.decode();line=next(x[x.index('PHYSICAL_PROFILE '):] for x in text.splitlines() if 'PHYSICAL_PROFILE ' in x)
  endpoint=d/(unit['name']+'.endpoint');data=endpoint.read_bytes();assert hashlib.sha256(data).hexdigest()==unit['endpoint_sha256']
  values={k:int(v) for k,v in re.findall(r'(matches|parameters|states|sections|full_ticks|setup_ns|fork_ns|card_open_ns|consumer_ns|card_free_ns|inclusive_ns)=(\d+)',line)}
  assert values['matches']==unit['matches'];values.update(arm=unit['arm'],repetition=unit['repetition'],endpoint_sha256=unit['endpoint_sha256'],endpoint_bytes=len(data),process_wall_ns=unit['process_wall_ns'],VmHWM_bytes=int(re.search(r'VmHWM:\s+(\d+) kB',text).group(1))*1024,VmRSS_bytes=int(re.search(r'VmRSS:\s+(\d+) kB',text).group(1))*1024,device_read=line.split(' device=',1)[1],binary_sha256=result['binary_sha256'])
  rows.append(values)
comparisons=[]
for m in (1,2):
 selected=[r for r in rows if r['matches']==m];assert len(selected)==4
 assert len({r['endpoint_sha256'] for r in selected})==1
 assert len({r['binary_sha256'] for r in selected})==1
 assert len({(r['states'],r['parameters'],r['sections'],r['full_ticks']) for r in selected})==1
 for rep in (1,2):
  h=next(r for r in selected if r['repetition']==rep and r['arm']=='host');c=next(r for r in selected if r['repetition']==rep and r['arm']=='cuda')
  comparisons.append(dict(matches=m,repetition=rep,endpoint_equal=True,host_inclusive_ns=h['inclusive_ns'],cuda_inclusive_ns=c['inclusive_ns'],cuda_minus_host_ns=c['inclusive_ns']-h['inclusive_ns'],cuda_over_host_exact=str(c['inclusive_ns'])+'/'+str(h['inclusive_ns']),host_consumer_ns=h['consumer_ns'],cuda_consumer_ns=c['consumer_ns'],host_VmHWM_bytes=h['VmHWM_bytes'],cuda_VmHWM_bytes=c['VmHWM_bytes']))
output={'status':'all8runtimecasesPASS;raw exact endpoint equality in each width acrossarms/repetitions','source_manifest':'bf148a7704b2fffcf127683748303fe7cc6edc3a770c78aabbbd8bc6a49c5469','timing_scope':'full public supplied/free native acknowledgement; inclusive fixture+fork+Cardopen/free+receiptcloses; endpoint formatting excluded; no reference in timed path','cache':'fresh process each case; CUDA system cache not cleared; no cold-start grade','memory_scope':'per execution process VmHWM before endpoint formatting; compiler cgroup peak and wire/kernel bounds separate; no measured whole VRAM','rows':rows,'comparisons':comparisons}
(B/'physical-section-cost-protocol/MATCHED_COMPARE.json').write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps(output,indent=2))
