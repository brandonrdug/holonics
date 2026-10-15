"""Read attained generic history logs only; no native execution or future query."""
from pathlib import Path
from fractions import Fraction
import re,json,hashlib,argparse
rat=re.compile(r'Ratio\s*\{\s*numer:\s*(-?\d+),\s*denom:\s*(\d+)\s*\}')
def rats(s):return [Fraction(int(a),int(b)) for a,b in rat.findall(s)]
def pair(x):return [x.numerator,x.denominator]
def scalar(line,k):
 m=re.search(r'(?:^| )'+re.escape(k)+r'=([^ ]+)',line);assert m,(k,line[:100]);return m.group(1)
def vector(line,k):
 m=re.search(r'(?:^| )'+re.escape(k)+r'=\[([^\]]*)\]',line);assert m,(k,line[:100]);return rats(m.group(1))
def analyze(paths):
 standing=[];contrasts=[];progress=[];codes=[];predicates=[];gates=[];origins=[]
 for path in paths:
  b=path.read_bytes();origins.append({'path':str(path),'sha256':hashlib.sha256(b).hexdigest()})
  in_state=False
  for line in b.decode().splitlines():
   if line.startswith('history_state_begin '):
    assert not in_state
    in_state=True;continue
   if line.startswith('history_state_end '):
    assert in_state
    in_state=False;continue
   if in_state:continue
   # libtest may prefix the first stdout line with its test name.
   at=line.find('history_')
   if at<0:continue
   line=line[at:]
   if line.startswith('history_standing '):
    r={'arrival':int(scalar(line,'arrival')),'locus':scalar(line,'locus'),'clock_before':int(scalar(line,'clock_before')),'clock_after':int(scalar(line,'clock_after')),'gamma':int(scalar(line,'gamma'))}
    for k in ['h_before','h_after','h_carry_before','h_carry_after','energy','eta','applied']:r[k]=Fraction(scalar(line,k))
    for k in ['requested','accepted','q_before','q_after','r_before','r_after','released']:r[k]=vector(line,k)
    m=re.search(r'gradient: \[([^\]]*)\]',line);assert m; r['gradient']=rats(m.group(1))
    assert all(x+y+z==a+b+c for x,y,z,a,b,c in zip(r['q_after'],r['r_after'],r['released'],r['q_before'],r['r_before'],r['accepted']))
    r['scale_release_from_exact_balance']=r['h_before']+r['h_carry_before']+r['energy']-r['h_after']-r['h_carry_after']
    r['new_carry_change']=any(a!=b for a,b in zip(r['r_before'],r['r_after']))
    r['ending_nonzero_carry']=any(r['r_after']);r['raw_q_changed']=r['q_before']!=r['q_after']
    r['requested_matches_eta_gradient_over_actual_h']=r['requested']==[r['eta']*g/r['h_after'] for g in r['gradient']]
    standing.append(r)
   elif line.startswith('history_contrast '):
    r={'arrival':int(scalar(line,'arrival')),'ring':int(scalar(line,'ring'))}
    for k in ['before','after','requested_drift','accepted_drift','signed_approach']:r[k]=vector(line,k)
    contrasts.append(r)
   elif line.startswith('history_progress '):
    keys=['arrival','commit','elapsed_ns','offered','turned','natural_refusals','all_released_family_updates','retained_family_reads','raw_moved_family_updates','sheet_element_changes'];progress.append({k:int(scalar(line,k)) for k in keys})
   elif line.startswith('history_code '):
    a=int(scalar(line,'arrival'));rr=rats(line);assert len(rr)==4;codes.append({'arrival':a,'before':rr[:2],'published':rr[2:],'phase':Fraction(scalar(line,'phase')),'strict_published_below_before':rr[3]<rr[0]})
   elif line.startswith('history_interval_refusals '):
    v=rats(line);assert len(v)==8
    assert v[0]<=v[1] and v[2:4]==v[0:2] and v[5]==v[0] and v[6]<=v[0]<=v[7]
    assert not(v[3]<v[0]) and not(v[5]<v[0]) and not(v[7]<v[0]);predicates.append({'attained':v[:2],'equal':v[2:4],'touching':v[4:6],'overlapping':v[6:8],'all_refuse':True,'predicate_only':True})
   elif line.startswith('history_gate '):gates.append(line)
  assert not in_state, 'incomplete private native-state frame'
 def encode(x):
  if isinstance(x,Fraction):return pair(x)
  if isinstance(x,dict):return {k:encode(v) for k,v in x.items()}
  if isinstance(x,list):return [encode(v) for v in x]
  return x
 # Observational accumulation is an analysis artifact, never native retention.
 accum=[]
 for locus in sorted({r['locus'] for r in standing}):
  ss=sorted([r for r in standing if r['locus']==locus],key=lambda r:r['arrival']);n=len(ss[0]['accepted']);s=[Fraction(0) for _ in range(n)];e=s.copy()
  for r in ss:
   assert len(r['accepted'])==n
   if r is not ss[0]:
    prev=ss[ss.index(r)-1]
    assert prev['q_after']==r['q_before'] and prev['r_after']==r['r_before'], 'continuation carry discontinuity'
    assert prev['clock_after']==r['clock_before'], 'continuation clock discontinuity'
   s=[a+b for a,b in zip(s,r['accepted'])];e=[a+b for a,b in zip(e,r['released'])]
   assert all(x+y+z==a+b+c for x,y,z,a,b,c in zip(r['q_after'],r['r_after'],e,ss[0]['q_before'],ss[0]['r_before'],s))
  accum.append({'locus':locus,'first_arrival':ss[0]['arrival'],'last_arrival':ss[-1]['arrival'],'accepted_sum':s,'released_sum':e,'initial_q':ss[0]['q_before'],'final_q':ss[-1]['q_after'],'initial_r':ss[0]['r_before'],'final_r':ss[-1]['r_after'],'new_carry_change_arrivals':[r['arrival'] for r in ss if r['new_carry_change']],'raw_q_change_arrivals':[r['arrival'] for r in ss if r['raw_q_changed']]})
 out={'scope':'already-attained generic native history only; no new workload','origins':origins,'progress':progress,'standing_rows':standing,'contrast_rows':contrasts,'code_rows':codes,'predicate_controls':predicates,'gate_lines':gates,'accumulation':accum,'largest_complete_unit_ns':max([r['elapsed_ns'] for r in progress],default=None),'continuation_projection':'No future coherence/magnitude/step stability assumed. Constant-last-impulse arithmetic is not a learned trajectory forecast.','counter_caveat':'retained_family_reads counts ending nonzero carry, not new retained impulses; explicit r_before/r_after decide actual retention onset.'}
 return encode(out)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('logs',type=Path,nargs='+');p.add_argument('--output',type=Path,required=True);a=p.parse_args();out=analyze(a.logs);a.output.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'output':str(a.output),'complete_unit_count':len(out['progress']),'standing_rows':len(out['standing_rows']),'largest_complete_unit_ns':out['largest_complete_unit_ns']}))
