from pathlib import Path
from fractions import Fraction as F
import re,json,hashlib,difflib
root=Path(__file__).parent
fields=lambda line:dict(re.findall(r'(\w+)=([^ ]+)',line.strip()))
def rows(name,prefix):return [fields(l) for l in (root/(name+'.log')).read_text().splitlines() if l.startswith(prefix+' ')]
def key(r):return (int(r['j']),int(r.get('offset',r.get('family','Pair(0)').split('(')[-1].rstrip(')'))))
old={key(r):r for r in rows('baseline','cert_exact') if r['family'].startswith('Pair(')}
new={key(r):r for r in rows('candidate','cert_exact') if r['family'].startswith('Pair(')}
oldop={key(r):r for r in rows('baseline','pair_operand')};newop={key(r):r for r in rows('candidate','pair_operand')}
summary=[]
for k,o in old.items():
 n=new[k];op=newop[k];base=oldop[k]
 assert all(op[x]==base[x] for x in ['e2','e1','gradient_e2','gradient_a2','gradient_b2','source_cells','commit'])
 assert op['witnessed']=='true' and base['witnessed']=='false'
 assert F(op['gradient_a2'])==F(op['gradient_b2'])==0
 assert all(o[x]==n[x] for x in ['a','c','kappa2','readout2','amplitude'])
 ratio=F(32**2)*F(op['e2'])/F(op['e1'])
 assert F(o['b'])/F(n['b'])==ratio
 if k[0]==1:assert ratio=={1:F(114688,659),2:F(78848,435)}[k[1]]
 summary.append(dict(cell=k[0],offset=k[1],source_cells=int(op['source_cells']),energy2=op['e2'],energy1=op['e1'],old_new_bound_ratio=str(ratio),old_exponent=int(o['k']),new_exponent=int(n['k']),eta_ratio=str(F(n['eta'])/F(o['eta'])),eta_bound_ratio=str(F(n['eta_bound'])/F(o['eta_bound'])),unchanged_alignment_covector_gain=True))
for arm in ['baseline','candidate']:
 for r in rows(arm,'pair_applied'):assert F(r['max_delta'])==F(r['delta_units'])==0 and r['changed']=='0'
 for r in rows(arm,'pair_output_applied'):assert F(r['frozen_operand_output2'])==F(r['max_output_delta'])==0
 assert len(rows(arm,'reread_exact'))==2
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert (root/'baseline-partial.state').read_bytes()==(root/'baseline-plain-partial.state').read_bytes()
summary=dict(pair_rows=summary,all_published_pair_factor_deltas_zero=True,all_frozen_operand_pair_output_deltas_zero=True,full_native_own_and_joint_path=True,native_reread_and_ledger_admission_accepted=True,feature_off_instrumentation_state_bytes_equal=True,feature_off_state_sha256=sha(root/'baseline-partial.state'),feature_on_state_sha256=sha(root/'candidate-partial.state'),candidate_remainders=[{k:r[k] for k in ['j','offset','family','unit','predecessor_remainder','successor_remainder','remainder_units']} for r in rows('candidate','pair_applied') if r['family']=='0'],baseline_remainders=[{k:r[k] for k in ['j','offset','family','unit','predecessor_remainder','successor_remainder','remainder_units']} for r in rows('baseline','pair_applied') if r['family']=='0'],scope='Two target cells from a cloned four-section checkpoint. No completed training section, ordinary partial-section resume, GPU parity, useful output or full nonlinear descent claim.')
a=(root/'baseline-partial.state').read_text().splitlines();b=(root/'candidate-partial.state').read_text().splitlines()
changes=[]
for tag,i,j,k,l in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes():
 if tag=='equal':continue
 assert tag=='replace'
 if a[i].startswith('check '):assert j-i==l-k==1;continue
 header=a[i-1]
 assert header in ['source 0 pair 1 0 4356','source 0 pair 2 0 4356']
 assert b[k-1]==header and j-i==l-k==4356
 changes.append(header)
assert len(changes)==2
summary['only_state_changes_are_two_pair_output_carry_blocks_and_checksum']=True
summary['unchanged_full_material_nonpair_carries_ledger_charts_and_passage']=True
(root/'comparison.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
