#!/usr/bin/env python3
"""Deterministic Boolean encoding of the original all-center certificate.
No SAT solver is imported; proof discovery is kept separate.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['VECLIB_MAXIMUM_THREADS']='1'
import sys,json,time,hashlib
if sys.flags.optimize:
 raise RuntimeError('Certificate encoding requires assertions enabled; do not run with -O or -OO')
sys.path.insert(0,'scripts')
from collections import Counter
from itertools import combinations
from pathlib import Path
import numpy as np
from probe_yang_mills_collective_center_cuts import I
from probe_yang_mills_curved_center_escape import D,COL
class CNF:
 def __init__(self):self.top=1;self.clauses=[[-1]];self.cache={};self.labels={1:'FALSE'}
 def fresh(self,label=None):
  self.top+=1
  if label:self.labels[self.top]=label
  return self.top
 def clause(self,*ls):
  ss=set(ls)
  if -1 in ss or any(-x in ss for x in ss):return
  ss.discard(1);self.clauses.append(sorted(ss,key=lambda x:(abs(x),x)))
 def neg(self,a):return -a
 def AND(self,a,b):
  if a==1 or b==1 or a==-b:return 1
  if a==-1:return b
  if b==-1 or a==b:return a
  key=('and',*sorted((a,b)))
  if key in self.cache:return self.cache[key]
  v=self.fresh();self.cache[key]=v
  self.clause(-v,a);self.clause(-v,b);self.clause(v,-a,-b);return v
 def OR(self,a,b):return -self.AND(-a,-b)
 def XOR(self,a,b):
  if a==1:return b
  if b==1:return a
  if a==-1:return -b
  if b==-1:return -a
  if a==b:return 1
  if a==-b:return -1
  key=('xor',*sorted((a,b)))
  if key in self.cache:return self.cache[key]
  v=self.fresh();self.cache[key]=v
  self.clause(a,b,-v);self.clause(-a,-b,-v);self.clause(a,-b,v);self.clause(-a,b,v);return v
 def MAJ(self,a,b,c):
  if a==b:return a
  if a==c:return a
  if b==c:return b
  if a==-b:return c
  if a==-c:return b
  if b==-c:return a
  if 1 in (a,b,c):
   x=list((a,b,c));x.remove(1);return self.AND(*x)
  if -1 in (a,b,c):
   x=list((a,b,c));x.remove(-1);return self.OR(*x)
  key=('maj',*sorted((a,b,c)))
  if key in self.cache:return self.cache[key]
  v=self.fresh();self.cache[key]=v
  for x,y in ((a,b),(a,c),(b,c)):self.clause(-x,-y,v);self.clause(x,y,-v)
  return v
 def any(self,seq):
  seq=list(seq)
  if not seq:return 1
  while len(seq)>1:seq=[self.OR(seq[i],seq[i+1]) if i+1<len(seq) else seq[i] for i in range(0,len(seq),2)]
  return seq[0]
 def add(self,a,b):
  out=[];carry=1
  for j in range(max(len(a),len(b))):
   x=a[j] if j<len(a) else 1;y=b[j] if j<len(b) else 1
   out.append(self.XOR(self.XOR(x,y),carry));carry=self.MAJ(x,y,carry)
  if carry!=1:out.append(carry)
  while len(out)>1 and out[-1]==1:out.pop()
  return out
 def weighted_atmost(self,lits,weights,bound):
  count=Counter()
  for lit,w in zip(lits,weights):
   if lit==-1:bound-=w
   elif lit!=1 and w:count[lit]+=w
  if bound<0:self.clause();return
  if sum(count.values())<=bound:return
  rows=[[lit if (w>>j)&1 else 1 for j in range(w.bit_length())] for lit,w in sorted(count.items())]
  while len(rows)>1:rows=[self.add(rows[i],rows[i+1]) if i+1<len(rows) else rows[i] for i in range(0,len(rows),2)]
  bits=rows[0];width=max(len(bits),bound.bit_length());bits=bits+[1]*(width-len(bits))
  # For each zero bit of bound: a matching HIGH prefix requires this bit0.
  for j in range(width):
   if (bound>>j)&1:continue
   prefix=[-bits[k] if (bound>>k)&1 else bits[k] for k in range(j+1,width)]
   self.clause(*prefix,-bits[j])


def build(core_path):
 C=CNF();g=[[C.fresh(f'g_{t}_{v}') for v in range(107)] for t in range(4)]
 for t in range(4):C.clause(-g[t][0])
 z=[[C.XOR(g[t][u],g[t][v]) for u,v in I['G']] for t in range(4)]
 b=[]
 for t in range(4):
  for row in I['BE']:
   ids=np.flatnonzero(row);b.append(C.XOR(g[t][int(ids[0])],g[t][int(ids[1])]) if len(ids) else 1)
 for t in range(5):
  for e in range(180):b.append(z[0][e] if t==0 else z[3][e] if t==4 else C.XOR(z[t-1][e],z[t][e]))
 C.clause(*b[:1096])
 active=[C.any(z[t]) for t in range(4)]
 unequal=[]
 for t in range(4):
  for u in range(t+1,4):unequal.append(C.AND(C.AND(active[t],active[u]),C.any(C.XOR(z[t][e],z[u][e]) for e in range(180))))
 C.clause(*unequal)
 for e in range(720):
  for triple in combinations(np.flatnonzero(D[:,e]),3):C.clause(*[-b[int(p)] for p in triple])
 core=json.loads(Path(core_path).read_text())['core'];maxnorm=0;maxfourth=0
 for idx,row in enumerate(core):
  v=np.zeros(720,dtype=np.int64)
  for k,n in row['vector_nonzero']:v[k]=n
  legal=[]
  if np.all(v[np.tile(COL==4,4)]==0):legal.append('A')
  if np.all(v[np.tile(COL==0,4)]==0):legal.append('B')
  assert legal==row['legal_blocks']
  dv=D@v;qq=dv*dv
  maxnorm=max(maxnorm,int(v@v));maxfourth=max(maxfourth,sum(int(x)**4 for x in dv))
  C.weighted_atmost(b,list(map(int,qq)),int(sum(qq)//2))
 return C,dict(core_tests=len(core),max_norm_squared=maxnorm,max_quartic=maxfourth)

def dimacs(c):
 return (f"p cnf {c.top} {len(c.clauses)}\n"+"".join(" ".join(map(str,cl))+" 0\n" for cl in c.clauses)).encode()

if __name__=="__main__":
 import argparse
 p=argparse.ArgumentParser();p.add_argument("certificate");p.add_argument("--output",required=True);a=p.parse_args()
 c,meta=build(a.certificate);raw=dimacs(c);Path(a.output).write_bytes(raw);print(json.dumps(dict(**meta,variables=c.top,clauses=len(c.clauses),sha256=hashlib.sha256(raw).hexdigest())))
