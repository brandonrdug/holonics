#!/usr/bin/env python3
"""Project computed verifier fields; never supply empirical result constants."""
from pathlib import Path
import json
import hashlib
p=Path(__file__).resolve().parent
v=json.loads((p/'VERIFICATION.json').read_text())
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
c=v['derived_later_counts']
out={
 'status':v['status'],
 'verifier_source_sha256':v['verifier_source_sha256'],
 'verification_result_sha256':h(p/'VERIFICATION.json'),
 'projection_source_sha256':h(Path(__file__)),
 'superseded_packet_INDEX_sha256':v['bindings']['prior_packet_INDEX_sha256'],
 'fixed_endpoint_equals_complete_historical_saved64':v['historical_equality']['fixed_equals_historical_saved64'],
 'historical_equality_basis':v['historical_equality']['basis'],
 'fixed_adaptive_endpoints_differ':not v['historical_equality']['adaptive_equals_fixed'],
 'actual_original_fixed_adaptive_mesh_exponents':v['historical_equality']['actual_original_fixed_adaptive_mesh_exponents'],
 'later_readings':dict(c),
 'later_actual_class_code_aggregate':v['actual_next_class_code'],
 'material_readings':v['material'],
 'post_native_normal_state_checks':v['historical_equality'],
 'runtime_assertion_evidence':v['runtime_assertion_evidence'],
 'legacy_artifacts_agree':v['legacy_private_artifact_verification'],
 'limitations':['no numerical log enclosure or population Scored code','no physical phase-loss or whole-family output grade','no new native execution','full historical Constitution equality is its actual bound runtime predicate; it is not independently reconstructed from checkpoints here'],
}
out['later_readings']['raw_station_leaders_changed']=sum(c[k] for k in ['native_raw_station_leaders_changed','combined_raw_station_leaders_changed'])
out['later_readings']['grain_station_leaders_changed']=sum(c[k] for k in ['native_cell_station_leaders_changed','combined_cell_station_leaders_changed'])
(p/'CORRECTED_SUMMARY.json').write_text(json.dumps(out,indent=2)+'\n')
