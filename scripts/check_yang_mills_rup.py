#!/usr/bin/env python3
"""Independent deletion-aware RUP checker. No SAT library is imported.

Every added clause must follow by unit propagation from the current CNF
and the negation of that clause. Deletions only remove clauses. A verified
empty addition proves the initial CNF unsatisfiable. RAT-only steps are
rejected, not silently accepted.
"""
from collections import defaultdict
from pathlib import Path
import argparse,hashlib,json,time
import sys
if sys.flags.optimize:
    raise RuntimeError('Proof verification requires assertions enabled; do not run with -O or -OO')

class RUP:
    def __init__(self,nvars):
        self.nvars=nvars;self.values=[0]*(nvars+1)
        self.clauses=[];self.active=[];self.positions=[]
        self.watch=defaultdict(list);self.units=[];self.empty=[]
        self.by_key=defaultdict(list);self.propagations=0
    @staticmethod
    def key(clause):return tuple(sorted(set(clause),key=lambda x:(abs(x),x)))
    def add(self,clause):
        c=self.key(clause)
        assert all(0<abs(x)<=self.nvars for x in c)
        if any(-x in c for x in c):return
        cid=len(self.clauses);self.clauses.append(c);self.active.append(True)
        self.by_key[c].append(cid)
        if not c:self.empty.append(cid);self.positions.append(None)
        elif len(c)==1:self.units.append(cid);self.positions.append(None)
        else:
            self.positions.append([0,1]);self.watch[c[0]].append(cid);self.watch[c[1]].append(cid)
    def delete(self,clause):
        key=self.key(clause);ids=self.by_key.get(key,[])
        while ids and not self.active[ids[-1]]:ids.pop()
        if ids:self.active[ids.pop()]=False
    def val(self,lit):return self.values[abs(lit)]*(1 if lit>0 else -1)
    def rup(self,clause):
        trail=[]
        def assign(lit):
            value=1 if lit>0 else -1;old=self.values[abs(lit)]
            if old:return old==value
            self.values[abs(lit)]=value;trail.append(lit);return True
        try:
            if any(self.active[cid] for cid in self.empty):return True
            for lit in clause:
                if not assign(-lit):return True
            for cid in self.units:
                if self.active[cid] and not assign(self.clauses[cid][0]):return True
            head=0
            while head<len(trail):
                false=-trail[head];head+=1;self.propagations+=1
                watched=self.watch[false];i=0
                while i<len(watched):
                    cid=watched[i]
                    if not self.active[cid]:watched[i]=watched[-1];watched.pop();continue
                    c=self.clauses[cid];pos=self.positions[cid]
                    if c[pos[0]]==false:which=0
                    elif c[pos[1]]==false:which=1
                    else:raise AssertionError('stale watched literal')
                    otherpos=pos[1-which];other=c[otherpos]
                    if self.val(other)==1:i+=1;continue
                    replacement=None
                    for j,lit in enumerate(c):
                        if j!=pos[which] and j!=otherpos and self.val(lit)!=-1:
                            replacement=j;break
                    if replacement is not None:
                        pos[which]=replacement;watched[i]=watched[-1];watched.pop()
                        self.watch[c[replacement]].append(cid);continue
                    if not assign(other):return True
                    i+=1
            return False
        finally:
            for lit in trail:self.values[abs(lit)]=0

def read_cnf(path):
    clauses=[];pending=[];nvars=None;declared=None
    for line in Path(path).read_text().splitlines():
        if not line or line.startswith('c'):continue
        if line.startswith('p'):
            _,fmt,nv,nc=line.split();assert fmt=='cnf';nvars=int(nv);declared=int(nc);continue
        for token in line.split():
            lit=int(token)
            if lit:pending.append(lit)
            else:clauses.append(pending);pending=[]
    assert nvars is not None and not pending and len(clauses)==declared
    return nvars,clauses

def self_test():
    r=RUP(2);r.add([1,2]);r.add([-1,2]);assert r.rup([2]);assert not r.rup([1]);assert not r.rup([])
    r.add([2]);r.add([-2]);assert r.rup([])
    r.delete([-2]);assert not r.rup([]);assert r.rup([2])
    r.delete([2]);assert not r.rup([])
    r=RUP(3)
    for c in ([1,2],[-1,2],[1,-2],[-1,-2]):r.add(c)
    assert r.rup([2]);r.add([2]);assert r.rup([])
    r=RUP(2);r.add([1]);assert not r.rup([2]);assert r.rup([1,2]);assert r.rup([2,-2])
    return True

def check(cnf,proof,retain_deleted=False):
    start=time.time();self_test();nvars,clauses=read_cnf(cnf);r=RUP(nvars)
    for cl in clauses:r.add(cl)
    additions=deletions=0;proved=False
    with Path(proof).open() as f:
        for lineno,line in enumerate(f,1):
            tok=line.split()
            if not tok or tok[0]=='c':continue
            deleting=tok[0]=='d'
            if deleting:tok=tok[1:]
            values=list(map(int,tok));assert values and values[-1]==0
            c=values[:-1];assert all(0<abs(x)<=nvars for x in c)
            if deleting:
                if not retain_deleted:r.delete(c)
                deletions+=1;continue
            assert r.rup(c),f'Non-RUP addition on proof line {lineno}'
            r.add(c);additions+=1
            if not c:proved=True
            if additions%1000==0:print('RUP additions',additions,'elapsed',round(time.time()-start,2),flush=True)
    assert proved,'No checked empty clause'
    return dict(status='VERIFIED UNSAT',checker='independent Python unit propagation; no SAT library',
      variables=nvars,initial_clauses=len(clauses),verified_RUP_additions=additions,deletions=deletions,
      deletion_steps_ignored=retain_deleted,
      proof_semantics='Deletion-free RUP addition subsequence: all initial clauses and all previously verified additions retained' if retain_deleted else 'Deletion-aware RUP trace',
      propagations=r.propagations,verified_empty_clause=True,self_tests=True,elapsed_seconds=time.time()-start,
      sha256={str(p):hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in (cnf,proof)})

def main():
    p=argparse.ArgumentParser();p.add_argument('cnf');p.add_argument('proof');p.add_argument('--output',required=True);p.add_argument('--retain-deleted',action='store_true');a=p.parse_args()
    result=check(a.cnf,a.proof,a.retain_deleted);Path(a.output).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
