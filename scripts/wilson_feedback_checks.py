#!/usr/bin/env python3
"""Check the single-reversal calculation on small rings and bound constants."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from flint import arb, arb_mat, fmpq as Q, fmpq_mat as Mat, ctx
from random import Random
import argparse
import json

OUT=Path(__file__).resolve().parents[1]/'data/wilson_feedback_checks.json'
if not __debug__:
    raise RuntimeError("assertions required")


def square(x):
    return x*x


def equal(x,y):
    a=arb(x-y)
    assert a.contains(0) and abs(a)<arb('1e-50')


def nonnegative(x):
    assert x>=0 or (x.contains(0) and abs(x)<arb('1e-50'))


def check(K,n,out):
    N=K.nrows()
    I=range(N)
    pairs=list(product(I,repeat=2))

    @lru_cache(None)
    def V(i):
        return arb_mat(K**i)

    @lru_cache(None)
    def Z(i):
        return sum(V(i)[j,j] for j in I)

    def Y(i):
        return Z(i).log()

    @lru_cache(None)
    def mu(j):
        return [[V(j)[x,y]*V(n-j)[x,y]/Z(n) for y in I] for x in I]

    @lru_cache(None)
    def F(j):
        return sum(mu(j)[x][y]*V(j)[x,y].log() for x,y in pairs)

    A=n//2-n//8
    B=n//2-3*n//32
    assert A<B
    # Verify the normalized likelihood of the shorter ring.
    chi=Z(n)*Z(n-2)/Z(n-1)**2-1
    s2=0
    for x,y in pairs:
        w=mu(n//2)[x][y]
        R=V(n//2-1)[x,y]*Z(n)/(V(n//2)[x,y]*Z(n-1))
        s2+=w*square(R-1)
    equal(s2,chi)
    assert chi>0
    out['half_path_checks']+=1
    for l in (n//2-n//16,n//2-n//32,n//2-n//64):
        a0,b0,c0,d0=K**l,K**(n-l),K**(l-1),K**(n-l+1)
        f=[[1 if a0[x,y]*b0[x,y]>=c0[x,y]*d0[x,y] else -1 for y in I] for x in I]
        E,E1=[sum(mu(j)[x][y]*f[x][y] for x,y in pairs) for j in (l,l-1)]
        nonnegative(E-E1)
        kl_total=arb(0)
        cost=arb(0)
        sq=arb(0)
        mart=arb(0)
        for i in range(A,B):
            a=l-i-1
            b=n-l
            T=n-i-1
            def H(x,y,extra):
                return sum(V(a+extra)[y,z]*f[x][z]*V(b)[z,x] for z in I)/V(T+extra)[y,x]
            H0={(x,y):H(x,y,0) for x,y in pairs}
            H1={(x,y):H(x,y,1) for x,y in pairs}
            kl=arb(0)
            G=arb(0)
            G2=arb(0)
            R2=arb(0)
            M2=arb(0)
            for x,u,y in product(I,repeat=3):
                p=V(i)[x,u]*V(1)[u,y]*V(T)[y,x]/Z(n)
                pstar=V(i)[x,y]*V(1)[y,u]*V(T)[u,x]/Z(n)
                q=V(i+1)[x,y]*V(1)[y,u]*V(T+1)[u,x]/Z(n+2)
                kl+=p*(p/q).log()
                R2+=square(p.sqrt()-pstar.sqrt())
                D=H0[x,y]-H0[x,u]
                G+=p*D
                G2+=p*D*D
                M2+=p*square(H0[x,y]-H1[x,u])
                out['triples']+=1
            equal(kl,F(i)-F(i+1)+F(T)-F(T+1)+Y(n+2)-Y(n))
            nonnegative(kl)
            nonnegative(G2*R2-G*G)
            EH=sum(mu(i)[x][y]*H0[x,y] for x,y in pairs)
            equal(G,E-EH)
            correction=sum(mu(i)[x][y]*square(H1[x,y]-H0[x,y]) for x,y in pairs)
            equal(G2,M2+correction)
            short=sum(V(i)[x,y]*V(T)[y,x]*H0[x,y]/Z(n-1) for x,y in pairs)
            equal(short,sum(V(l-1)[x,z]*V(b)[x,z]*f[x][z]/Z(n-1) for x,z in pairs))
            nonnegative(chi-square(EH-short))
            nonnegative(chi-square(E1-short))
            kl_total+=kl
            cost+=R2
            sq+=G2
            mart+=M2
            out['single_reversals']+=1
        assert mart<1
        nonnegative(Y(2*A)+Y(2*n-2*B)-2*Y(n)+(B-A)*(Y(n+2)-Y(n))-kl_total)
        nonnegative((cost*sq).sqrt()/(B-A)+2*chi.sqrt()-(E-E1))
        out['centered_sums']+=1

def arithmetic(bits,out):
    ctx.prec=bits
    assert arb('.42').exp()<arb('1.53')
    assert 4*338*189*16*128**2<10**11
    assert 26*arb('189e-12').sqrt()<arb('0.25')
    assert arb('-0.022').exp()>arb('.9369')
    assert -2*(1-arb('.0031')).log()<arb('.0063')
    assert 4*arb('1e-36').sqrt()+2*arb('1e-36')+300*arb('1e-20').sqrt().sqrt()<arb('.0031')
    assert 2*arb(724*24).sqrt()+arb(48).sqrt()<300
    assert 2*(arb(1).exp()-arb(-1).exp())<5
    assert 2*arb('1.5').exp()*arb(5).sqrt()<24
    assert (1-arb(-2).exp())/2>arb('.4')
    q=arb('1e-25')
    t=q*10**4/(1-16*q)+arb('1e-45')
    assert t<arb('2e-21')
    for N in (3,4,7,16,64,512):
        y=arb(10)**(4*N)
        w=4*y*y+8*y+8
        h=arb(0)
        for j in reversed(range(N)):
            r=(arb(1)/(j+1)**2+arb(1)/N)/100
            h+=14*r
            w=q*(1/r**2+w)
            assert 1-10*r>(-14*r).exp() and r<arb(1)/32
        assert h<arb('.42') and w<t
        out['time_windows']+=N
    out['precisions'].append(bits)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    out=dict(precisions=[],half_path_checks=0,triples=0,centered_sums=0,
             single_reversals=0,time_windows=0)
    rng=Random(271720)
    ctx.prec=384
    for N in (2,3,4):
        I=range(N)
        for scale in (5,211,10**6):
            V=Mat([[rng.randrange(1,9) for j in I] for i in I])
            M=V+V.transpose()
            s=scale*max(sum(M[i,j] for j in I) for i in I)
            K=Mat([[M[i,j] if i!=j else s-sum(M[i,l] for l in I if i!=l)
                    for j in I] for i in I])/s
            for n in (128,256):
                check(K,n,out)
    for prec in (128,256,384):
        arithmetic(prec,out)
    body=json.dumps(out,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert body==OUT.read_text()
    print(body)


if __name__=='__main__':
    main()
