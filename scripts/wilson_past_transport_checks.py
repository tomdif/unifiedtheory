"""Exact graded sign and pullback tests with mixed earlier and later fields."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
import wilson_joint_flow_checks as q
from wilson_joint_flow_checks import (
    F, add, scale, mul, slot, order, der, lap, heat, analytic, evaluate
)
from wilson_joint_future_checks import blocks

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_past_transport_checks.json"


def earlier(cnt):
    a,x,y=[slot(i) for i in [-1,-2,-3]]
    c,b,u,v,w,z=[slot(i) for i in range(6)]
    V=add(order(add(mul(a,a,a),mul(b,a,c))),
          order(add(mul(a,a,a,a),scale(mul(b,a,a,c),-2)),2))
    density=analytic(scale(V,-1),"exp")
    marks=[x,u,v,mul(x,x),mul(x,u),mul(x,v),mul(u,v),mul(x,u,v),mul(x,x,v)]
    tests=[a,c,b,mul(a,y),mul(a,w),mul(b,z),mul(c,y),mul(c,b,w,z),mul(a,a,w,z)]
    A=[[F(1),0,0],[0,0,F(1)],[0,F(-1),0]]
    labels=[[-1,0,1],[-2,2,3]]
    for s,t in [(F(1,4),F(2,3)),(F(1,4),F(1,4))]:
        Q=blocks([1,1-s,1-t],product(range(3),repeat=2))
        def normal(h):
            return evaluate(heat(h,Q))
        Qprime=blocks([0,-1,0],[(1,1),(0,1),(1,0)])
        current=blocks([0,1,0],[(1,1)])
        for h,U in product(marks,tests):
            direct=normal(lap(mul(h,U,density),Qprime))
            rhs=scale(mul(lap(h,current),U),-1)
            previous={}
            for i,j in product(range(3),repeat=2):
                if A[i][j]:
                    k=labels[0][j]
                    test=mul(der(h,labels[1][i]),U)
                    rhs=add(rhs,scale(mul(der(V,k),test),A[i][j]))
                    previous=add(previous,scale(der(test,k),-A[i][j]))
            assert direct==normal(mul(add(rhs,previous),density))
            cnt["mixed_test_derivatives"]+=1
            if normal(mul(previous,density)):
                cnt["earlier_derivative_required"]+=1
    assert cnt["earlier_derivative_required"]>20


def paths(cnt):
    old=(q.zero,q.one)
    try:
        q.zero=(0,)*6
        q.one={(0,q.zero,0):F(1)}
        def slot(i):
            if i>=0:
                return q.slot(i)
            return {(0,tuple(int(-i-1==j) for j in range(6)),0):F(1)}
        I=q.one
        S=range(4)
        def label(t,i):
            return -1-2*t-i if i<2 else 2*t+i-2
        def partial(f,t,i):
            return der(f,label(t,i))
        def mat(fn):
            return [[fn(i,j) for j in S] for i in S]
        def mm(a,b):
            return mat(lambda i,j:add(*(mul(a[i][k],b[k][j]) for k in S)))
        def mv(a,b):
            return [add(*(mul(a[i][k],b[k]) for k in S)) for i in S]
        unit=mat(lambda i,j:I if i==j else {})
        L={}
        C={}
        step={}
        for t in [1,2]:
            x,y,c,b=[slot(label(t,i)) for i in S]
            V=add(order(add(mul(x,x,y),scale(mul(y,y,x),t),mul(x,c,b),
                            scale(mul(y,c,b),-2*t))),
                  order(add(mul(x,x,y,y),mul(x,y,c,b)),2))
            force=[partial(V,t,i) for i in S]
            A=[[2,t,0,0],[t,5,0,0],[0,0,0,2],[0,0,-2,0]]
            drift=[add(*(scale(force[j],A[i][j]) for j in S)) for i in S]
            L[t]=mat(lambda k,j:partial(drift[j],t,k))
            C[t]=mat(lambda k,j:add(*(scale(partial(force[k],t,i),A[i][j]) for i in S)))
            for k,j in product(S,repeat=2):
                assert C[t][k][j]==scale(L[t][k][j],(-1)**((j//2)*(1+k//2)))
                if C[t][k][j]:
                    cnt["hessian_signs"]+=1
            step[t]=mat(lambda k,j:add(unit[k][j],scale(L[t][k][j],-1)))
        def T(v,t):
            a=unit
            for u in range(v+1,t):
                a=mm(step[u],a)
            return a
        T30=T(0,3)
        def rec(t,k,U):
            value=add(*(partial(U,v,k) for v in range(t)))
            for u in range(1,t):
                for j in S:
                    value=add(value,scale(rec(u,j,mul(C[u][k][j],U)),-1))
            return value
        def trans(t,k,U):
            return add(*(mul(T(v,t)[k][j],partial(U,v,j)) for v in range(t) for j in S))
        x,y,c,b=[slot(label(0,i)) for i in S]
        marks=[x,c,mul(x,b),mul(y,c,b),mul(slot(-3),slot(3),slot(5),x)]
        for k,U in product(S,marks):
            assert rec(3,k,U)==trans(3,k,U)
            cnt["earlier_recursions"]+=1
        for ax,ay in [(y,scale(x,-1)),(mul(x,y),mul(y,y)),
                      (mul(x,x),mul(y,y)),(I,{})]:
            alpha=[ax,ay,{},{}]
            W=mv(T30,alpha)
            A=mat(lambda i,k:rec(3,k,W[i]))
            for i,k in product(S,repeat=2):
                assert A[i][k]==trans(3,k,W[i])
                cnt["transported_row_recursions"]+=1
            def pull(i,k):
                return add(*(mul(T30[k][j],T30[i][a],partial(alpha[a],0,j))
                             for j,a in product(range(2),repeat=2)))
            def skew(i,k,fn):
                return add(fn(i,k),scale(fn(k,i),-(-1)**((k//2)*(i//2))))
            for i,k in product(S,repeat=2):
                v=skew(i,k,lambda a,b:A[a][b])
                assert v==skew(i,k,pull)
                cnt["graded_exterior_derivatives"]+=1
                if A[i][k]!=pull(i,k):
                    cnt["nonzero_transport_derivative_removed"]+=1
                if v and i>=2 and k>=2:
                    cnt["nonzero_odd_pair_contractions"]+=1
        assert cnt["nonzero_transport_derivative_removed"]>=10
        assert cnt["nonzero_odd_pair_contractions"]>=2
    finally:
        q.zero,q.one=old


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    earlier(cnt)
    paths(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite exact tests of graded earlier derivatives and two ordered transport steps through degree three only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

