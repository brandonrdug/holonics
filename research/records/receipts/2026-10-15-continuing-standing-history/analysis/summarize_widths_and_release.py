"""Exact derived observations of already-attained history rows, no native run."""
import json,argparse
from fractions import Fraction
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);a=p.parse_args();x=json.loads(a.input.read_text());F=lambda z:Fraction(*z);P=lambda z:[z.numerator,z.denominator]
def width(z):
 z=F(z);return {'numerator_bits':abs(z.numerator).bit_length(),'denominator_bits':z.denominator.bit_length()}
series=[];bounds=[];L={'Standing(0)':8,'Standing(1)':8,'Standing(2)':7}
for row in x['standing_rows']:
 w={}
 for k in ['gradient','requested','accepted','q_before','q_after','r_before','r_after','released']:
  ww=[width(z)for z in row[k]];w[k]={'largest_numerator_bits':max([z['numerator_bits']for z in ww],default=0),'largest_denominator_bits':max([z['denominator_bits']for z in ww],default=0),'nonzero_coordinates':sum(z[0]!=0 for z in row[k])}
 for k in ['h_before','h_after','energy','eta','applied']:w[k]=width(row[k])
 series.append({'arrival':row['arrival'],'locus':row['locus'],'clock_before':row['clock_before'],'clock_after':row['clock_after'],'gamma':row['gamma'],'widths':w,'incoming_retained_carry':row['r_before'],'outgoing_retained_carry':row['r_after'],'new_carry_changed':row['new_carry_change'],'raw_q_changed':row['raw_q_changed']})
for locus, exponent in L.items():
 rr=sorted([r for r in x['standing_rows']if r['locus']==locus],key=lambda r:r['arrival']);n=len(rr[0]['released']);signed=[Fraction(0)for _ in range(n)];absolute=signed.copy();u=Fraction(1,1<<exponent);weight=Fraction(0);seen=set()
 for row in rr:
  # Locus clocks may also advance at normalization; only actual release
  # crossings enter this observed finite prefix, never an invented reset.
  c=row['clock_after']
  if c>row['clock_before']:
   assert c not in seen, 'duplicate advancing clock'
   seen.add(c);weight+=Fraction(1,1<<row['gamma'])
  else:assert all(F(e)==0 for e in row['released']), 'release without advancing clock'
  signed=[v+F(e)for v,e in zip(signed,row['released'])];absolute=[v+abs(F(e))for v,e in zip(absolute,row['released'])]
  enclosure=u*weight/2;assert all(abs(v)<=enclosure and abs(v)<u/2 for v in signed);assert all(v<=enclosure and v<u/2 for v in absolute)
  bounds.append({'arrival':row['arrival'],'locus':locus,'declared_lattice_exponent':exponent,'coarse_unit':P(u),'actual_clock':c,'gamma_weight_sum_over_observed_clocks':P(weight),'finite_prefix_release_enclosure':P(enclosure),'founding_half_unit':P(u/2),'signed_release_sum':list(map(P,signed)),'absolute_release_sum':list(map(P,absolute)),'strictly_below_founding_half_unit':True})
out={'input':str(a.input),'scope':'exact algebraic analysis of already attained typed readings; no source/model execution','widths':series,'release_bounds':bounds,'retained_influence_scope':'incoming/outgoing carry and native per-update accounting exhibit actual represented contribution; a sheet-only physical change is graded only when actual element decomposition changes. No norm or varying sign series is called coherent pressure.','grains':'8/8/7 are unchanged originalchain declarations, not tuned from readings','future_crossing':'unmeasured; no extrapolation of stationary residual or eta*g/h from this prefix'};a.output.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'output':str(a.output),'width_rows':len(series),'release_bound_rows':len(bounds)}))
