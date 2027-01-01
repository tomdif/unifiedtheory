#!/usr/bin/env python3
"""Exact alternate-mode Laurent jets for WILSON_ALTERNATING_CURVATURE.md.
Fine link amplitude 3. Output amplitude 3+48/alpha. Angle alternates in
coordinate zero at coarse sites. The power corrections are exact integers.
"""
from wilson_first_step_flux import *
from fractions import Fraction as Fr
L=401*W**2
def walk_alt(start,path,free):
    x=list(start)
    phase=0
    es=[]
    for h,(i,s) in enumerate(path):
        if s<0: x[i]-=1
        t=(3,0,-3,0)[x[0]%4] if i==1 else 0
        if s<0: phase-=t
        r=4*sum((v%2)<<j for j,v in enumerate(x))+i
        if r in free:
            e=(tuple(v//2 for v in x),free[r])
            es.append((h,s,e,phase))
        if s>0: phase+=t; x[i]+=1
    return es,phase
def raw(tree,extra,alpha):
    """Integer rows for H, T, C, N, scaled by L. extra = v-3."""
    F=basis(tree)
    table=defaultdict(lambda:[0]*4)
    def add(e,f,h,t,c,n,mult):
        key,_=pair(e,f)
        row=table[key]
        row[0]+=h*mult
        row[1]+=(-1 if e[0][0]%2 else 1)*t*mult
        row[2]+=c*mult
        row[3]+=n*mult
    for start in product((0,1),repeat=4):
        for i,j in combinations(D,2):
            es,phi=walk_alt(start,((i,1),(j,1),(i,-1),(j,-1)),F)
            for h,s,e,a in es:
                for l,t,f,b in es:
                    d=2*(b-a)+((h>l)-(h<l))*phi
                    add(e,f,1,d,-(phi if h==l else d)**2,-phi**2,s*t*L)
    for i in D:
        items=[(w,*walk_alt((0,)*4,p,F)) for w,p in paths(i)]
        m=(0,3,0,0)[i]
        var=(18,9,0,0)[i]
        assert sum(w*phi for w,_,phi in items)==m*W
        assert sum(w*(phi-m)**2 for w,_,phi in items)==var*W
        v=m+(extra if i==1 else 0)
        delta=m-v
        E=defaultdict(lambda:[0]*5)
        for w,es,phi in items:
            for h,s,e,a in es:
                d=2*a-phi
                for j,z in enumerate([1,d,d*d,phi-m,(phi-m)**2]):
                    E[e][j]+=w*s*z
                # The second derivative of the path itself. It is multiplied
                # by a vanishing gradient at alignment.
                for l,t,f,b in es:
                    sign=(h>l)-(h<l)
                    dv=2*(b-a)+sign*(phi-v)
                    dm=2*(b-a)+sign*(phi-m)
                    nc=401*((phi-m)**2-(phi-v)**2)+400*delta**2
                    cc=nc if h==l else 401*(dm**2-dv**2)+400*delta**2
                    add(e,f,0,401*(dv-dm),cc,nc,s*t*w*W*alpha)
        for e,(r,a,A,p,P) in E.items():
            for f,(s,b,B,q,Q) in E.items():
                common=(801*var-400*delta**2)*r*s
                cc=common-401*(A*s+B*r-2*a*b)
                nc=common-401*(P*s+Q*r)+800*delta*(p*s+q*r)
                add(e,f,401*r*s,401*(r*b-s*a),cc,nc,alpha)
    return {k:tuple(r) for k,r in table.items() if any(r)}
def tables(tree=OPT,soft=False):
    """(base + (alpha/12-1)*slope)/(641601 L) at the selected alpha.
    As alpha/12=sqrt(641601/641600), its reciprocal is 641600/641601 times it.
    """
    a=raw(tree,4,12)
    b=raw(tree,0,12)
    c=raw(tree,-4,12)
    w=raw(tree,0,0)
    keys=sorted(set(a)|set(b)|set(c)|set(w))
    zero=(0,)*4
    out={}
    for k in keys:
        p,q,r,s=(x.get(k,zero) for x in (a,b,c,w))
        slope=tuple(641601*(y-z)+320800*(x+u-2*y) for x,y,u,z in zip(p,q,r,s))
        assert all((x+u-2*y)%2==0 for x,u,y in zip(p,r,q))
        base=tuple(641601*x-((x+u-2*y)//2 if soft else 0) for x,u,y in zip(p,r,q))
        if soft:
            # Separate the rational part and the coefficient of r=alpha/12.
            for a0,a1,u,v,j,h in zip(base,slope,p,r,q,s):
                assert 2*(a0-a1)==641601*(2*h+u-v)
                assert 2*a1==2*641601*(j-h)+641600*(u+v-2*j)
        out[k]=(base,slope)
    for (d,i,j),(p,s) in out.items():
        assert max(map(abs,d))<=1
        for u,v in zip((p,s),out[tuple(-x for x in d),j,i]):
            h,t,c0,n=u
            assert v==(h,(1 if d[0]%2 else -1)*t,c0,n)
    den,flat=coefficients(tree)
    assert all(row[0]*den==flat.get(k,(0,))[0]*L*641601 for k,(row,_) in out.items())
    assert all(k in out or z[0]==0 for k,z in flat.items())
    return out
def diag(data,q,soft=False):
    delta=((641601/641600)**.5-1) if soft else 0
    v=3+4/(1+delta)
    ds=np.array(list(product((-1,0,1),repeat=4)),int)
    block=np.zeros((81,4,49,49))
    for (d,i,j),(base,slope) in data.items():
        m=sum((x+1)*3**(3-l) for l,x in enumerate(d))
        block[m,:,i,j]=np.array(base)/(641601*L)+delta*np.array(slope)/(L*641601)
    k=np.array(list(product(range(q),repeat=4)))*(2*np.pi/q)
    cap=np.zeros(7)
    sums=np.zeros(3)
    for j in range(0,len(k),32):
        phase=np.exp(1j*(k[j:j+32]@ds.T))
        H,T,C,N=(phase@block.reshape(81,-1)).reshape(-1,4,49,49).transpose(1,0,2,3)
        Hpi=((phase*((-1.)**ds[:,0]))@block[:,0].reshape(81,-1)).reshape(-1,49,49)
        g=np.linalg.inv(H)
        gp=np.linalg.inv(Hpi)
        X=gp@T
        Y=g@T.conj().transpose(0,2,1)
        cap=np.maximum(cap,[np.linalg.norm(a,axis=(1,2)).max() for a in [H,T,C,N,g,X,Y]])
        sums+=np.real(np.column_stack((-.5*tr(g,N),-tr(g,C),tr(X,Y)))).sum(0)
    den=48*v
    value=((sums.sum()/q**4)-81/802)/den
    return dict(q=q,soft=soft,caps=cap.tolist(),parts=(sums/(den*q**4)).tolist(),radial=-81/(802*den),decrement=float(value))
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    out={}
    for k,tree in [('balanced',OPT),('lex',LEX)]:
        data=tables(tree)
        row=[diag(data,n) for n in (4,6)]
        row.append(diag(tables(tree,True),6,True))
        out[k]=row
        print(k,len(data),row,flush=True)
    if args.write:
        (ROOT/'data/wilson_alternating_curvature.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main()
