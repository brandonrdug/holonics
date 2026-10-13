from pathlib import Path
import json, re, hashlib
D=Path(__file__).resolve().parent
c=json.loads((D/'RESULT.json').read_text())
out={'base':c['base'],'grid_wall_ns':c['wall_ns'],'projection_upper_ns':c['projection_upper_ns'],'deadline_ms':c['deadline_ms'],'mixed_cgroup_peak_bytes':c['compiler_and_case_peak_bytes'],'builds':c['builds'],'cases':[],'comparison_rule':'same native host law, complete population, full public entry through Resident acknowledgement; normalize ONLY backend retained_bits/operator_cache_bits_peak in evidence, keep raw hashes; workspace readings remain separate','units':'exact integer ns and bytes, paired differences'}
for matches, words in [(1,2),(1,8),(2,2),(2,8)]:
    family={'columns':24 if matches==1 else 96,'states':74 if matches==1 else 82,'words':words,'ticks':3*words,'readings':[]}
    canonical=[]
    for repeat in [1,2]:
        prior=next(x for x in c['cases'] if x['arm']=='prior' and x['matches']==matches and x['words']==words and x['repeat']==repeat)
        cand=next(x for x in c['cases'] if x['arm']=='candidate' and x['matches']==matches and x['words']==words and x['repeat']==repeat)
        physical_hashes={}; workspace_fields={}; memory={}
        for label, entry in [('prior',prior),('candidate',cand)]:
            evidence=(D/label/f'm{matches}-w{words}-r{repeat}/endpoint.txt').read_text()
            workspace_fields[label]=re.findall(r'(retained_bits|operator_cache_bits_peak): (\d+)',evidence)
            normalized=re.sub(r'(retained_bits|operator_cache_bits_peak): \d+',lambda q:q.group(1)+': <backend-workspace-reading>',evidence)
            physical_hashes[label]=hashlib.sha256(normalized.encode()).hexdigest()
            values={k:int(n)*1024 for k,n in re.findall(r'(VmHWM|VmRSS):\s+(\d+) kB',entry['process_read'])}
            memory[label]={'pre_evidence_process':values,'wait4_case_wrapper_and_artifact_peak_bytes':entry['maxrss_KiB']*1024}
        assert physical_hashes['prior']==physical_hashes['candidate']
        p,a=prior['readings'],cand['readings']
        def inclusive(row, which):
            return row['shared_setup_ns']+row[which+'_fork_ns']+row[which+'_consumer_ns']+row[which+'_free_ns']+(row['card_open_ns'] if which=='device' else 0)
        row={'repeat':repeat,'host_at_prior_consumer_ns':p['host_consumer_ns'],'prior_cuda_consumer_ns':p['device_consumer_ns'],'host_at_candidate_consumer_ns':a['host_consumer_ns'],'candidate_cuda_consumer_ns':a['device_consumer_ns'],'prior_minus_candidate_cuda_consumer_ns':p['device_consumer_ns']-a['device_consumer_ns'],'candidate_host_minus_cuda_consumer_ns':a['host_consumer_ns']-a['device_consumer_ns'],'candidate_host_inclusive_ns':inclusive(a,'host'),'candidate_cuda_inclusive_ns':inclusive(a,'device'),'prior_cuda_inclusive_ns':inclusive(p,'device'),'candidate_host_minus_cuda_inclusive_ns':inclusive(a,'host')-inclusive(a,'device'),'all_numerical_endpoint_hash':physical_hashes['prior'],'raw_endpoint_hashes':{'prior':prior['endpoint_sha256'],'candidate':cand['endpoint_sha256']},'workspace_fields':workspace_fields,'memory':memory}
        family['readings'].append(row); canonical.append(row['all_numerical_endpoint_hash'])
    assert len(set(canonical))==1
    out['cases'].append(family)
(D/'MATCHED_COMPARE.json').write_text(json.dumps(out,indent=2)+'\n')
for family in out['cases']:
    print({'columns':family['columns'],'ticks':family['ticks'],'prior_cuda_consumer_ns':[r['prior_cuda_consumer_ns'] for r in family['readings']],'candidate_cuda_consumer_ns':[r['candidate_cuda_consumer_ns'] for r in family['readings']],'candidate_host_consumer_ns':[r['host_at_candidate_consumer_ns'] for r in family['readings']],'candidate_inclusive_host_minus_cuda_ns':[r['candidate_host_minus_cuda_inclusive_ns'] for r in family['readings']],'candidate_peak_bytes':[r['memory']['candidate']['pre_evidence_process']['VmHWM'] for r in family['readings']]})
print('matched16cases,4exactnormalizednumericalendpoints;compareSHA',hashlib.sha256((D/'MATCHED_COMPARE.json').read_bytes()).hexdigest())
