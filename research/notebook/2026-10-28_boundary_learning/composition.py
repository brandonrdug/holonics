#!/usr/bin/env python3
"""Compose learned regions through their actual sampled boundary relation.

Each region: x_i+ = A_i x_i + b_i u_i; y_i = c_i x_i+.
The common contact law: u = f - K y, K an actual weighted graph Laplacian.
Solve only at ports: (I + D K)y = v + D f, D_i=c_i b_i,
v_i=c_i A_i x_i. Then advance each retained interior with its reached u_i.

The full interior is never assembled into a dense global transition matrix.
This is a specified discrete interconnect of the sampled local relations, not
an assertion that its tick equals the exact flow of a continuous coupled ODE.
"""
from __future__ import annotations
from dataclasses import dataclass
import time
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu
from experiment import Packet


def laplacian(count,edges):
    rows=[];cols=[];data=[]
    for i,j,w in edges:
        rows.extend([i,i,j,j]);cols.extend([i,j,i,j]);data.extend([w,-w,-w,w])
    return sparse.coo_matrix((data,(rows,cols)),shape=(count,count)).tocsc()


class RegionalSystem:
    """One coupled whole retaining each region's learned state and boundary."""
    def __init__(self,packets:list[Packet],edges):
        self.count=len(packets)
        self.K=laplacian(self.count,edges)
        self.edges=list(edges)
        self.groups=[]
        ranks=np.array([len(p.b) for p in packets])
        self.D=np.array([p.c@p.b for p in packets])
        if np.any(self.D<=0):raise ValueError('This reciprocal port solver requires positive immediate response')
        self.sqrtD=np.sqrt(self.D)
        for r in np.unique(ranks):
            idx=np.where(ranks==r)[0]
            self.groups.append({'indices':idx,
                'A':np.stack([packets[i].A for i in idx]),
                'b':np.stack([packets[i].b for i in idx]),
                'c':np.stack([packets[i].c for i in idx]),
                'state':np.zeros((len(idx),r))})
        root=sparse.diags(self.sqrtD)
        matrix=sparse.eye(self.count,format='csc')+root@self.K@root
        self.port_solver=splu(matrix.tocsc())
        self.state_coordinates=int(ranks.sum())
        self.local_operator_scalars=int(sum(p.A.size+p.b.size+p.c.size for p in packets))
        self.port_factor_nonzeros=int(self.port_solver.L.nnz+self.port_solver.U.nnz)
        self.reset()

    def reset(self):
        for g in self.groups:g['state'].fill(0)
        self.local_seconds=0.;self.contact_seconds=0.;self.steps=0

    def advance(self,exterior):
        t=time.perf_counter()
        v=np.empty(self.count);free=[]
        for g in self.groups:
            z=np.einsum('ijk,ik->ij',g['A'],g['state'])
            free.append(z)
            v[g['indices']]=np.einsum('ij,ij->i',g['c'],z)
        self.local_seconds+=time.perf_counter()-t
        t=time.perf_counter()
        y=self.sqrtD*self.port_solver.solve(v/self.sqrtD+self.sqrtD*exterior)
        u=exterior-self.K@y
        self.contact_seconds+=time.perf_counter()-t
        t=time.perf_counter()
        for g,z in zip(self.groups,free):
            g['state']=z+g['b']*u[g['indices'],None]
        self.local_seconds+=time.perf_counter()-t
        self.steps+=1
        return y

    def run(self,drive):
        result=np.empty_like(drive)
        for t,f in enumerate(drive):result[t]=self.advance(f)
        return result

    def read(self):
        y=np.empty(self.count)
        for g in self.groups:y[g['indices']]=np.einsum('ij,ij->i',g['c'],g['state'])
        return y
