"""Publish source-bound observations; never publish native current payloads.

This only reads existing receipts. It launches no HNN command.
"""
from pathlib import Path
from fractions import Fraction
import hashlib,json,re,subprocess

root=Path.cwd(); own=root/'.local/athena-continuing-strain-13807'
compiler=root/'.local/cuda-response-13dca/continuing-strain'
out=root/'research/records/receipts/2026-10-15-continuing-standing-history'
out.mkdir(parents=True,exist_ok=True)
origins=[]
sha=lambda b:hashlib.sha256(b).hexdigest()
def save(name,data):
 p=out/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
def writej(name,x):save(name,(json.dumps(x,indent=2)+'\n').encode())
def alias(text):
 return text.replace(str(root),'@PRIVATE_CHECKOUT@').replace(str(Path.home()),'@PRIVATE_HOME@')
def copy(src,name,mode='alias-paths'):
 src=Path(src);b=src.read_bytes()
 if mode=='exact':result=b
 elif mode=='alias-paths':result=alias(b.decode()).encode()
 elif mode=='selected-history-lines':
  selected=[];inside=False;frames=0
  for line in b.decode().splitlines(keepends=True):
   if line.startswith('history_state_begin '):
    assert not inside;inside=True;frames+=1;continue
   if line.startswith('history_state_end '):
    assert inside;inside=False;continue
   if inside:continue
   at=line.find('history_')
   if at<0:continue
   line=line[at:]
   if line.startswith(('history_resumed ','history_progress ','history_publication ','history_aeon_close ')):
    selected.append(line)
  assert not inside
  result=''.join(selected).encode()
  assert b'test-history-arrivals' not in result
 else:raise ValueError(mode)
 save(name,result);origins.append({'source':str(src.relative_to(root)),'source_sha256':sha(b),'source_bytes':len(b),'published':name,'published_sha256':sha(result),'published_bytes':len(result),'transform':mode})

for version in ['candidate-v1','candidate-v2']:
 v=version[-2:]; d=compiler/version
 names=['SOURCE.json','OWNER_SOURCE.json','OWNER_SOURCE.patch','PLAN.json','ADMISSION.json','RESULT.json','compile.log','BINARY_CUSTODY.json']
 if v=='v2':names+=['SOURCE_VALIDATION.json','CONTINUATION_RESULT.json','ACTUAL_CONTINUATION_OUTCOME.json','COLD_RESTORE_OBSERVATION.json','FINAL_HANDOFF.json','FAILURE.json','Gate_check.log','CONTINUATION_5_TO_8_PLAN.json','CUSTODY_TRANSPORT_ASSOCIATION.json','V1_V2_CUSTODY_ONLY.diff']
 for name in names:
  if (d/name).exists():copy(d/name,v+'/'+name,'exact' if name in ['SOURCE.json','OWNER_SOURCE.json','OWNER_SOURCE.patch','V1_V2_CUSTODY_ONLY.diff'] else 'alias-paths')
 copy(d/('history.log' if v=='v1' else 'history.private.log'),v+'/history.observations.log','selected-history-lines')
for name in ['PLAN.json','ADMISSION.json','RESULT.json','lints.log','docs.log']:
 copy(compiler/'candidate-v2/remaining-Gate-v1'/name,'v2/remaining-checks/'+name)
for name in ['ROOT_AUTHORIZED_PLAN.json','ADMISSION.json','RESULT.json','ASSOCIATION.json','FINAL_HANDOFF.json','RUN.py']:
 copy(compiler/'resume-6-to-8-v1'/name,'root-authorized6to8/'+name)
copy(compiler/'resume-6-to-8-v1/history.private.log','root-authorized6to8/history.observations.log','selected-history-lines')
for name in ['ROOT_AUTHORIZED_6_TO_8_PLAN.json','FULL_SOURCE_VERSUS_BASE.json']:
 copy(own/name,'custody/'+name)
for name in ['ATLAS_ADDITION.tsv','RECORDS_README_ADDITION.md']:
 copy(own/name,'integration-drafts/'+name,'exact')
copy(own/'REVIEWER_FINAL.md','INDEPENDENT_REVIEW.md','exact')
for name in ['SOURCE.json','SOURCE.patch','CANDIDATE.json','DESIGN.md']:
 copy(own/'candidate-v2'/name,'owner-v2/'+name,'exact')
for name in ['analyze_attained.py','summarize_widths_and_release.py','publish_packet.py']:
 copy(own/name,'analysis/'+name,'exact')
copy(own/'ARRIVAL4_CUSTODY_COMPATIBILITY.json','custody/ARRIVAL4_CUSTODY_COMPATIBILITY.json')

source=json.loads((own/'candidate-v2/SOURCE.json').read_text())
for path,meta in source.items():
 src=own/'candidate-v2/source'/path;b=src.read_bytes()
 assert sha(b)==meta['sha256']
 copy(src,'reviewed-source/'+path,'exact')
full=json.loads((compiler/'candidate-v2/SOURCE.json').read_text())
for path,digest in full.items():assert sha((compiler/'candidate-v2/source'/path).read_bytes())==digest
for v in ['candidate-v1','candidate-v2']:
 r=json.loads((compiler/v/'RESULT.json').read_text());binary=Path(r['binary']['path']);assert sha(binary.read_bytes())==r['binary']['sha256']

x=json.loads((own/'FIVE_ATTAINED.json').read_text())
w=json.loads((own/'FIVE_WIDTHS_AND_RELEASE.json').read_text())
F=lambda p:Fraction(*p)
summary=[]
for a in range(1,6):
 rows=[r for r in x['standing_rows']if r['arrival']==a]
 widths=[r for r in w['widths']if r['arrival']==a]
 summary.append({'arrival':a,'clocks':[[r['clock_before'],r['clock_after']]for r in rows],'gamma':[r['gamma']for r in rows],'normalization_h_after':[r['h_after']for r in rows],'incoming_retained_carry':[r['r_before']for r in rows],'outgoing_retained_carry':[r['r_after']for r in rows],'new_carry_changed':[r['new_carry_change']for r in rows],'raw_coordinate_changed':[r['raw_q_changed']for r in rows],'exact_requested_equals_eta_gradient_over_actual_h':all(r['requested_matches_eta_gradient_over_actual_h']for r in rows),'signed_approach_signs':[[(v[0]>0)-(v[0]<0)for v in r['signed_approach']]for r in x['contrast_rows']if r['arrival']==a],'widths':widths,'strict_published_same_target_code_below_before':next(r['strict_published_below_before']for r in x['code_rows']if r['arrival']==a)})
writej('analysis/FIVE_ARRIVAL_OBSERVATIONS.json',{'scope':'one generic continuing history, first4 V1 then exact cold4to5 V2; no prediction execution in analysis','private_exact_analysis_sha256':sha((own/'FIVE_ATTAINED.json').read_bytes()),'private_exact_analysis_bytes':(own/'FIVE_ATTAINED.json').stat().st_size,'attained_standing_rows':len(x['standing_rows']),'per_coordinate_conservation_checked':True,'carry_and_clock_continuity_checked':True,'observations':summary,'release_enclosures':[{k:r[k]for k in ['arrival','locus','declared_lattice_exponent','coarse_unit','actual_clock','gamma_weight_sum_over_observed_clocks','finite_prefix_release_enclosure','founding_half_unit','strictly_below_founding_half_unit']}for r in w['release_bounds']],'pure_interval_control_sets':len(x['predicate_controls']),'pure_interval_types':['equal','touching','overlapping'],'all_pure_predicate_controls_refused':all(r['all_refuse']for r in x['predicate_controls']),'natural_native_gate_refusals':0,'no_natural_crossing_or_strict_gate_offer':True,'whole_model_same_target_not_Standing_alone':True,'counter_qualification':x['counter_caveat'],'no_stationary_coherence_or_finite_turn_inference':True})

e=json.loads((own/'EIGHT_ATTAINED.json').read_text())
ew=json.loads((own/'EIGHT_WIDTHS_AND_RELEASE.json').read_text())
eight=[]
for a in range(1,9):
 rows=[r for r in e['standing_rows']if r['arrival']==a]
 eight.append({'arrival':a,'clocks':[[r['clock_before'],r['clock_after']]for r in rows],'gamma':[r['gamma']for r in rows],'normalization_h_after':[r['h_after']for r in rows],'incoming_retained_carry':[r['r_before']for r in rows],'outgoing_retained_carry':[r['r_after']for r in rows],'new_carry_changed':[r['new_carry_change']for r in rows],'raw_coordinate_changed':[r['raw_q_changed']for r in rows],'requested_equals_eta_gradient_over_actual_h':all(r['requested_matches_eta_gradient_over_actual_h']for r in rows),'signed_approach_signs':[[(v[0]>0)-(v[0]<0)for v in r['signed_approach']]for r in e['contrast_rows']if r['arrival']==a],'widths':[r for r in ew['widths']if r['arrival']==a],'strict_published_same_target_code_below_before':next(r['strict_published_below_before']for r in e['code_rows']if r['arrival']==a)})
writej('analysis/EIGHT_ARRIVAL_OBSERVATIONS.json',{'scope':'original first4 -> exactcold4to5 -> explicitly rootauthorized exactcold5to8; no replay/parameterchange','private_exact_analysis_sha256':sha((own/'EIGHT_ATTAINED.json').read_bytes()),'private_exact_analysis_bytes':(own/'EIGHT_ATTAINED.json').stat().st_size,'attained_standing_rows':len(e['standing_rows']),'per_coordinate_conservation_checked':True,'carry_and_clock_continuity_checked':True,'observations':eight,'release_enclosures':[{k:r[k]for k in ['arrival','locus','declared_lattice_exponent','coarse_unit','actual_clock','gamma_weight_sum_over_observed_clocks','finite_prefix_release_enclosure','founding_half_unit','strictly_below_founding_half_unit']}for r in ew['release_bounds']],'coordinate_and_carry_unchanged_updates':sum(not r['raw_q_changed']and not r['new_carry_change']for r in e['standing_rows']),'carry_changed_updates':sum(r['new_carry_change']for r in e['standing_rows']),'ending_nonzero_carry_reads':sum(r['ending_nonzero_carry']for r in e['standing_rows']),'pure_interval_control_sets':len(e['predicate_controls']),'pure_interval_types':['equal','touching','overlapping'],'all_pure_predicate_controls_refused':all(r['all_refuse']for r in e['predicate_controls']),'natural_native_gate_refusals':0,'no_natural_crossing_or_strict_gate_offer':True,'whole_model_same_target_not_Standing_alone':True,'counter_qualification':e['counter_caveat'],'no_stationary_coherence_or_finite_turn_inference':True})

def factors(n):
 original=n;f=[];d=2
 while d*d<=n:
  k=0
  while n%d==0:k+=1;n//=d
  if k:f.append([d,k])
  d=3 if d==2 else d+2
 if n>1:f.append([n,1])
 return {'integer':original,'prime_powers':f}
v1=json.loads((compiler/'candidate-v1/RESULT.json').read_text())
sv=json.loads((compiler/'candidate-v2/SOURCE_VALIDATION.json').read_text())
actual=json.loads((compiler/'candidate-v2/ACTUAL_CONTINUATION_OUTCOME.json').read_text())
resumed=json.loads((compiler/'resume-6-to-8-v1/RESULT.json').read_text())
phases=[('V1_compile',75351430667,76,v1['events'][0]['wall_ns'],v1['events'][0]['peak_child_KiB']),('V1_first4',120000000000,120,v1['runtime_wall_ns'],v1['events'][1]['peak_child_KiB'])]
for name,r in [('V2_compile',sv['compile']),*sv['required_components'].items()]:phases.append((name,r['projection_ns'],r['fixed_guard_seconds'],r['wall_ns'],r['peak_child_KiB']))
phases.append(('V2_requested5to8_firstmiss',1913564404,2,actual['command_wall_ns'],105900))
phases.append(('root_authorized_saved5_to8',resumed['projection_ns'],resumed['fixed_guard_seconds'],resumed['wall_ns'],resumed['peak_child_KiB']))
cost=[]
for name,projection,guard,wall,peak in phases:
 ratio=Fraction(wall,projection);cost.append({'phase':name,'projection_ns':factors(projection),'fixed_guard_seconds':guard,'wall_ns':factors(wall),'peak_child_KiB':factors(peak),'measured_to_projected':[ratio.numerator,ratio.denominator]})
writej('COST_AND_STATUS.json',{'components':cost,'V1_whole_runner_ns':factors(v1['whole_wall_ns']),'V2_original_controller_ns':factors(json.loads((compiler/'candidate-v2/RESULT.json').read_text())['wall_ns']),'V2_remaining_checks_runner_ns':factors(json.loads((compiler/'candidate-v2/remaining-Gate-v1/RESULT.json').read_text())['wall_ns']),'first4_whole_arrival_ns':[factors(r['observed_whole_interval_ns'])for r in v1['progress']],'V2_whole_arrival_ns':factors(actual['whole_arrival_ns']),'V2_Rust_arrival_meter_ns':factors(actual['Rust_arrival_meter_ns']),'V2_firstmiss_ns':factors(actual['whole_miss_ns']),'whole_arrival_measured_to_bound':[actual['whole_arrival_ns'],actual['whole_unit_upper_ns']],'historical_first5to8_read_complete':False,'explicit_root_operational_rebudget':True,'root_authorized6to8_complete':True,'last3_whole_arrival_ns':[factors(r['observed_whole_interval_ns'])for r in resumed['progress']],'complete_arrivals':list(range(1,9)),'not_completed':[],'first_Rust_meter_omits_initial_fixture':True,'outer_command_charges_setup_printing_and_custody':True,'same_source_binary_and_numerical_law':True,'all_jobs_terminal':True})
writej('TERMINAL_ASSOCIATION.json',{'base_git':'136b684c433a361a56183e471e4021e0d6a5e4d3','source_scope':'two test files only; old tests.rs gains mod history; no production law delta','owner_source_sha256':sv['owner_source_sha256'],'owner_patch_sha256':sv['owner_patch_sha256'],'full529_source_sha256':sv['full_source_sha256'],'binary':sv['binary']['sha256'],'source_validation_complete':True,'trajectory_complete_through_arrival8':True,'trajectory':'V1 original actual1..4 -> exact cold4to5 V2 -> explicitly rootauthorized exactcold5to8 SAME V2binary; no replay','original_first5to8_timing_stop_preserved_incomplete':True,'explicit_root_operational_budget_correction':'Timing forecast was operational, not mathematical/physical admission. Parent explicitly authorized safe completion6..8 from saved5 after preserving prior miss. Revised3*2*523922203ns projection/fixed4s; measured1301645622ns, numerical law unchanged.','V1_runtime_not_Gate_accepted':True,'historical_prelaunch_metadata_correction':'owner-v2 CANDIDATE/DESIGN are immutable prelaunch intent. Their V1 UNRUN/superseded-before-known-launch wording is superseded: V1 had ALREADY completed first4 before correction reached compiler. V1 Gate7 filesystem limitation remains; V2 only changes test custody transport.','original_V2_check_controller_forecaststop_preserved':True,'passed_check_not_replayed_remaining_only_lints_docs':True,'raw_cold_collector_false_corrected_by_exact_prefixed_marker':True,'private_native_frames_excluded':True,'private_exact_full_vectors_and_codes_excluded':True,'no_useful_generalization_Gpu_primary_or_natural_turn_grade':True})

writej('ORIGIN_TRANSFORMS.json',{'transforms':origins,'alias':'@PRIVATE_CHECKOUT@ substitutes checkout absolute prefix; @PRIVATE_HOME@ substitutes remaining home prefix (Cargo registry); no raw native current payload or private exact-vector dump published','history_filter':'retain only emitted resumed/progress/publication/aeon-close lines in original order, strip Rust runner prefix before history_; omit ALL native state frames and other exact diagnostic series','publisher_sha256':sha(Path(__file__).read_bytes())})
print(json.dumps({'out':str(out.relative_to(root)),'payloads_so_far':sum(p.is_file()for p in out.rglob('*')),'origin_transforms':len(origins),'source_inputs_verified':len(full)}))
