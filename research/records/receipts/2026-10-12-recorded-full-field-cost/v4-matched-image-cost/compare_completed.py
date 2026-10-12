from pathlib import Path
import hashlib,json,re
p=Path(__file__).resolve().parent;q=p.parent/'full29-profile-v3'
a=json.loads((q/'LANE.RESULT.json').read_text());b=json.loads((p/'LANE.RESULT.json').read_text());assert a['exit']==b['exit']==0 and a['status']==b['status']=='complete'
assert (q/'INPUT.private.json').read_bytes()==(p/'INPUT.private.json').read_bytes()
old=(q/'profile.rs').read_text();new=(p/'profile.rs').read_text();oldpin=json.loads((q/'SOURCE.json').read_text())['source_pin'];newpin=json.loads((p/'SOURCE.json').read_text())['source_pin'];assert old.replace(oldpin,newpin).replace('packet-development-v3','packet-free-v14')==new,'physical harness changed beyond source binding/banner'
keys=['samples_consumed','J_ratios','J_total_bits','J_coordinate_bits','J_max_numerator_bits','J_max_denominator_bits','J_column_ticks','recording_ticks','primal_norm_abs_upper']
def units(t):return {int(re.search(r'unit=(\d+)',l)[1]):dict(re.findall(r'(\w+)=([^ ]+)',l)) for l in t.splitlines() if l.startswith('unit=')}
t1=(q/'CALIBRATION.log').read_text();t2=(p/'CALIBRATION.log').read_text();x,y=units(t1),units(t2);assert len(x)==len(y)==32
bad=[(i,k,x[i].get(k),y[i].get(k)) for i in x for k in keys if x[i].get(k)!=y[i].get(k)];assert not bad,bad
coeff=lambda t:[l for l in t.splitlines() if l.startswith(('participation ','coefficient ','recording operator_norm='))]
assert coeff(t1)==coeff(t2),'executed coefficient preflight differs'
result={'baseline_source':a['source_pin'],'optimized_source':b['source_pin'],'same_opaque_input_binding':True,'same_native_harness_except_source_pin_banner':True,'words':32,'samples':64,'physical_partition':'32fresh two-full-tick Words, no source-policy or section change','matched_measurement_keys':keys,'all32_measured_trajectories_equal':True,'actual_executed_coefficients_preflight_equal':True,'baseline_wall_ns':a['wall_ns'],'optimized_wall_ns':b['wall_ns'],'runtime_difference_ns':a['wall_ns']-b['wall_ns'],'runtime_ratio_baseline_over_optimized':[a['wall_ns'],b['wall_ns']],'baseline_peak_bytes':a['cgroup_peak_bytes'],'optimized_peak_bytes':b['cgroup_peak_bytes'],'baseline_build_wall_ns':json.loads((q/'BUILD.RESULT.json').read_text())['wall_ns'],'optimized_build_wall_ns':json.loads((p/'BUILD.RESULT.json').read_text())['wall_ns'],'scope':'finite single matched actual-input cost. Measured metadata/width trajectory is not a complete endpoint-vector equality proof. Independent executed-transpose and balanced-primal-difference controls certify the declared shared image operator at science seal; no broad/usability/capacity claim.'}
(p/'MATCHED_COMPARE.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
