#!/usr/bin/env python3
"""Run a saved learned model or plan a finite-effort action with it.

This executable does not construct or inspect the source medium.
  python use_model.py results/learned_model.json --target .05 --time 2 --release 1 --effort 1
  python use_model.py results/learned_model.json --drive input.json
"""
import argparse,json
from pathlib import Path
import numpy as np
from experiment import Packet

p=argparse.ArgumentParser()
p.add_argument('model',type=Path)
p.add_argument('--drive',type=Path,help='JSON array of scalar input samples')
p.add_argument('--target',type=float,default=.05)
p.add_argument('--time',type=float,default=2.)
p.add_argument('--release',type=float,default=1.)
p.add_argument('--effort',type=float,default=1.)
p.add_argument('--out',type=Path)
a=p.parse_args()
d=json.loads(a.model.read_text());dt=d['dt']
m=Packet(np.array(d['A']),np.array(d['b']),np.array(d['c']),'loaded')
if a.drive:
 u=np.array(json.loads(a.drive.read_text()),dtype=float)
 result={'input':u.tolist(),'predicted_output':m.run(u).tolist()}
else:
 n=int(round(a.time/dt));active=int(round(a.release/dt))
 if n<1 or not 0<active<=n or a.effort<0:p.error('Require positive time, 0 < release <= time, and nonnegative effort')
 h=m.impulse(n)[::-1][:active]
 maxface=float(np.sqrt(a.effort/dt*(h@h)))
 chosen=float(np.sign(a.target)*min(abs(a.target),maxface))
 u=np.zeros(n);u[:active]=chosen*h/(h@h)
 result={'target':a.target,'predicted_reachable':abs(a.target)<=maxface,
         'predicted_maximum_magnitude':maxface,'chosen_endpoint':chosen,
         'effort':float(dt*(u@u)),'input':u.tolist(),'predicted_output':m.run(u).tolist()}
s=json.dumps(result,indent=2)+'\n'
if a.out:a.out.write_text(s)
else:print(s,end='')
