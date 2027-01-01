"""Numerical search for dual certificates. Only the separate replay verifies bounds."""
import sys
from wilson_plaquette_bootstrap import *
import numpy as np
import scipy.sparse as sp


def blocks(size=0):
    for kind in ("n","s","l"):
        for dst in [ZERO,(1,0,0,0),(2,0,0,0),(1,1,0,0),(2,1,0,0),(1,1,1,0)]:
            j=sum(dst)
            k=(4 if size==0 else (4 if j%2==0 else 5)) if kind!='l' else (3 if size==0 else 4 if size==1 else 5)
            t=[p for h in range(j,k+1,2) for p in paths(h,dst) if kind=='n' or halfspace(p)]
            if len(t)<=1: continue
            if dst==ZERO:
                z=[p for p in t if p<=inv(p)]
                yield kind+'r',z
                if len(z)>2:
                    yield kind+'i',z[1:]
            else:
                yield kind,t


def instance(k,size):
    labels={():0,SQUARE:1}
    def index(p):
        return labels.setdefault(p,len(labels))
    eq=[]
    seen=set()
    for p,d,row in equations(k):
        if not row[0][1] and all(not a for _,a,_ in row):
            row=tuple((x,b,0) for x,a,b in row)
        if row[0][1]<0 or (row[0][1]==0 and row[0][2]<0):
            row=tuple((x,-a,-b) for x,a,b in row)
        if row not in seen:
            seen.add(row)
            eq.append((p,d,[(index(x),a,b) for x,a,b in row]))
    groups=[]
    for mode,t in blocks(size):
        A=[]
        for i,p in enumerate(t):
            for j,q in enumerate(t[:i+1]):
                for w,c in gramentries(mode,p,q):
                    A.append((i,j,index(w),c))
                    if i!=j: A.append((j,i,index(w),c))
        groups.append((mode,t,A))
    print(len(eq),len(labels),[(m,len(l)) for m,l,a in groups])
    return eq,groups,labels


def solve(k,size,b=1.02):
    import cvxpy as cp
    eq,groups,labels=instance(k,size)
    x=cp.Variable(len(labels))
    C=[x[0]==1,x<=1,x>=-1]
    A=sp.coo_matrix(([a+b*c for _,_,q in eq for j,a,c in q],([i for i,(_,_,q) in enumerate(eq) for _ in q],[j for _,_,q in eq for j,a,c in q])),shape=(len(eq),len(labels))).tocsr()
    C.append(A@x==0)
    for m,t,g in groups:
        n=len(t)
        G=sp.coo_matrix(([v for i,j,w,v in g],([i+n*j for i,j,w,v in g],[w for i,j,w,v in g])),shape=(n*n,len(labels))).tocsr()
        C.append(cp.reshape(G@x,(n,n),order='F')>>0)
    model=cp.Problem(cp.Maximize(x[1]),C)
    v=model.solve(solver='SCS',eps=1e-5,max_iters=4000,verbose=False)
    print('m',v,model.status,model.solver_stats.solve_time)
    for i,(p,d,row) in enumerate(eq):
        if abs(C[3].dual_value[i])>1e-6 and i<12:print(p,d,C[3].dual_value[i])
    print([(m,len(t),round(float(np.linalg.norm(C[j+4].dual_value)),6)) for j,(m,t,a) in enumerate(groups)])
    return C,eq,groups,x,labels


def extra(eq,groups,labels,limit=12):
    def index(w):
        return labels.setdefault(w,len(labels))
    seen=set()
    for p in list(labels):
        if len(p)>limit: continue
        for a,b in splitloop(p):
            for c,d in changebase(a,b):
                z=pairrow(a,b,c,d)
                r=tuple(sorted((k,t) for k,t in z.items() if t))
                if not r or r in seen:
                    continue
                seen.add(r)
                eq.append(((a,b,c,d),0,[(index(k),v,0) for k,v in r]))
    print('kinematic',len(seen))
    seen=set()
    for p in list(labels):
        if len(p)>limit: continue
        for m,d,x,y in cuts(p):
            if max(len(x),len(y))+(1 if m=='l' else 0)>limit//2:
                continue
            v,w=sorted((normword(m,d,x),normword(m,d,y)))
            if (v,p,w) not in seen:
                seen.add((v,p,w))
                index(v)
                index(w)
    print('cuts',len(seen))
    return sorted(seen)


def mat(rows,n):
    R=[]
    for i,row in enumerate(rows):
        for j,v in row:
            R.append((i,j,v))
    if not R: return None
    i,j,v=zip(*R)
    return sp.coo_matrix((v,(i,j)),shape=(len(rows),n)).tocsr()


def optimize(k,size,b=1.02,steps=8,limit=12):
    import scipy.optimize as so
    eq,groups,labels=instance(k,size)
    raw=extra(eq,groups,labels,limit)
    n=len(labels)
    B=mat([[(j,r+b*s) for j,r,s in row] for p,d,row in eq],n)
    C=[]
    bounds=[(1,1)]+[(-1,1)]*(n-1)
    c=np.zeros(n); c[1]=-1
    for v,p,w in raw:
        a,t,f=[labels[q] for q in (v,p,w)]
        bounds[a]=(max(0,bounds[a][0]),1);bounds[f]=(max(0,bounds[f][0]),1)
        for g in (.25,.5,1,2,4):
            for h in (-1,1):
                C.append([(a,-1),(f,-g*g),(t,h*2*g)])
    m=len(C)
    print('lp',n,len(eq),m)
    GG=[]
    for mode,t,G in groups:
        N=len(t)
        M=sp.coo_matrix(([v for i,j,w,v in G],([i+N*j for i,j,w,v in G],[w for i,j,w,v in G])),shape=(N*N,n)).tocsr()
        GG.append((N,M))
    A=mat(C,n)
    Ncuts=[]
    for l in range(steps):
        res=so.linprog(c,A,np.zeros(A.shape[0]),B,np.zeros(B.shape[0]),bounds=bounds,method="highs",options={'threads':1})
        print(l,res.fun,res.message[:18],len(Ncuts))
        if not res.success: break
        x=res.x
        R=[]
        for j,(N,M) in enumerate(GG):
            y=(M@x).reshape((N,N))
            u,V=np.linalg.eigh(y)
            for i in np.where(u<-.0001)[0][:7]:
                v=V[:,i]
                R.append(-(np.outer(v,v).ravel()@M))
                Ncuts.append((j,v))
        if not R: break
        A=sp.vstack((A,sp.csr_matrix(np.array(R))),format='csr')
    return res,eq,groups,labels,raw,Ncuts


from itertools import permutations,product

def inner(q):
    t=[]
    for d in q:
        if t and t[-1]==-d:
            t.pop()
        else:
            t.append(d)
    return tuple(t)


def twolevel(star=False):
    P=list(paths(4))
    out={(),*P}
    for p in P:
        for q in P:
            if star and ({p[0],-p[-1]}.isdisjoint({q[0],-q[-1]})): continue
            a=clean(p+q)
            for i in range(len(a)):
                out.add(a[i:]+a[:i])
    return sorted(out,key=lambda p:(len(p),p))


def groupactions(dst):
    s=len([q for q in dst[:3] if q])
    for p in permutations(range(1,4)):
        if any(dst[i]!=dst[j-1] for i,j in enumerate(p)): continue
        for signs in product([-1,1], repeat=3-s):
            u=[j*a for a,j in zip((1,)*s+signs,p)]+[4]
            yield {k:(u[k-1] if k>0 else -u[-k-1]) for k in D}


def orbitgroup(mode,dst,lines,rev=1):
    # aggregate the trivial representation, or the negative under reversal
    gg=list(groupactions(dst))
    seen=set()
    out=[]
    for p in lines:
        if p in seen: continue
        tail=inv(p) if dst==ZERO else tuple(-i if abs(i)<=3 else i for i in inv(p))
        t={tuple(s[i] for i in p) for s in gg}
        r={tuple(s[i] for i in tail) for s in gg}
        seen.update(t)
        seen.update(r)
        if rev==-1 and r&t: continue
        out.append([(a,1) for a in sorted(t)]+[(a,rev) for a in sorted(r-t)])
    return out


def orbitblocks(size):
    for md in ('s','l'):
        for dst in [(1,0,0,0),(1,1,0,0),(2,0,0,0),(2,1,0,0),(1,1,1,0)]:
            j=sum(dst)
            k=5 if size<2 else (6 if md=='s' and j==2 else 5)
            t=[p for h in range(j,k+1,2) for p in paths(h,dst) if halfspace(p)]
            for r in [1,-1]:
                z=orbitgroup(md,dst,t,r)
                if len(z)>1:
                    yield md,z
        P=[p for p in twolevel(size<1) if halfspace(p)]
        for r in [1,-1]:
            z=orbitgroup(md,ZERO,P,r)
            if len(z)>1:
                yield md,z


def orbitmatrix(mode,t,index):
    M=[]
    for i,rows in enumerate(t):
        p=rows[0][0]
        for j,cs in enumerate(t[:i+1]):
            C=Counter()
            for q,w in cs:
                for z,u in gramentries(mode,p,q):
                    C[index(z)] += len(rows)*w*u
            for z,c in C.items():
                if c==0: continue
                # Scale each averaged path to roughly a unit size.
                a=c/(len(rows)*len(cs))**.5
                M.append((i,j,z,a))
                if i!=j:
                    M.append((j,i,z,a))
    return M


def makeorbit(k=8,size=0,top=True):
    labels={():0,SQUARE:1}
    def index(w):
        return labels.setdefault(w,len(labels))
    eq=[]
    seen=set()
    for p,d,row in equations(k):
        if all(not a for _,a,_ in row):
            row=tuple((x,b,0) for x,a,b in row)
        if row[0][1]<0 or (row[0][1]==0 and row[0][2]<0):
            row=tuple((x,-a,-b) for x,a,b in row)
        if row not in seen:
            seen.add(row)
            eq.append((p,d,[(index(x),a,b) for x,a,b in row]))
    groups=[]
    for mode,t in orbitblocks(size):
        if not top and sum(len(p) for p in t)>200:
            continue
        M=orbitmatrix(mode,t,index)
        groups.append((mode,t,M))
    print('orbit',len(labels),len(eq),len(groups))
    seen=set()
    for p in list(labels):
        for a,b in splitloop(p):
            for c,d in changebase(a,b):
                z=pairrow(a,b,c,d)
                r=tuple(sorted((k,t) for k,t in z.items() if t))
                if not r or r in seen:
                    continue
                seen.add(r)
                eq.append(((a,b,c,d),0,[(index(k),v,0) for k,v in r]))
    print('kinematic',len(seen),'total',len(labels),len(eq))
    return eq,groups,labels


def orbitsolve(igr,b=1.02,its=1200,eps=1e-5,ext=None):
    import cvxpy as cp
    eq,groups,labels=igr
    x=cp.Variable(len(labels))
    C=[x[0]==1,x<=1,x>=-1]
    A=mat([[(j,r+b*s) for j,r,s in row] for p,d,row in eq],len(labels))
    C.append(A@x==0)
    for m,t,g in groups:
        n=len(t)
        G=sp.coo_matrix(([v for i,j,w,v in g],([i+n*j for i,j,w,v in g],[w for i,j,w,v in g])),shape=(n*n,len(labels))).tocsr()
        C.append(cp.reshape(G@x,(n,n),order='F')>>0)
    if ext:
        C.extend(ext(labels,x,b))
    model=cp.Problem(cp.Maximize(x[1]),C)
    v=model.solve(solver='SCS',eps=eps,max_iters=its,verbose=False)
    print('m',v,model.status,model.solver_stats.solve_time)
    print([(m,len(t),round(float(np.linalg.norm(C[j+4].dual_value)),6)) for j,(m,t,a) in enumerate(groups)])
    return C,eq,groups,x,labels


