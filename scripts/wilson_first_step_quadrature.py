#!/usr/bin/env python3
"""Finite quadrature checks for WILSON_FIRST_STEP_QUADRATURE.md.
The C++ program takes the Laurent coefficients and roots generated here.
Run without -O. See also wilson_first_step_checks.py for analytic strips.
"""
from wilson_first_step_flux import *
from fractions import Fraction as Fr
from flint import arb,ctx
import subprocess,sys,struct,tempfile
def root_table(q):
    ctx.prec=160
    t=[]
    for j in range(q):
        a=2*arb.pi()*j/q
        for x in [a.cos(),a.sin()]:
            y=float(x)
            assert abs(x-y)<arb(2)**-52
            t.append(y)
    return struct.pack('<'+'d'*len(t),*t)
def rows():
    den,x=coefficients()
    wden,y=coefficients(OPT,0)
    assert den%wden==0 and set(y)<=set(x)
    size=[[[0]*8 for i in range(49**2)] for j in range(2)]
    data=[]
    for (d,i,j),row in sorted(x.items()):
        pin=tuple(z-r*(den//wden) for z,r in zip(row,y.get((d,i,j),[0]*6)))
        pos=sum((v+1)*3**(3-a) for a,v in enumerate(d))
        data.append((pos,i,j,row,pin))
        for f,t in enumerate([row,pin]):
            for l,v in enumerate((*t,d[0]*t[0],d[0]*t[0])):
                size[f][i*49+j][l]+=abs(v)
    for m,caps in enumerate([(59,42,35,51,60,28,14,14),(19,29,18,30,58,20,10,10)]):
        assert all(sum(r[l]**2 for r in size[m])<(c*den)**2 for l,c in enumerate(caps))
    return den,data
def coeff_table(den,data,shift):
    # sqrt(641601/641600)-1. Use a rational enclosure with dyadic-sized error.
    scale=10**25
    from math import isqrt
    t=(isqrt(641601*scale**2//641600)-scale) if shift else 0
    if shift:
        assert (t+scale)**2*641600<641601*scale**2<(t+scale+1)**2*641600
        assert 0<t<t+1<scale//10**6
    known={}
    def quantize(a,b):
        if (a,b) not in known:
            u=a*scale+b*t
            v=den*scale
            x=u/v
            p,r=x.as_integer_ratio()
            assert abs(p*v-u*r)*2**52<=abs(u)*r
            known[a,b]=x
        return known[a,b]
    out=bytearray(struct.pack('<q',len(data)))
    for d,i,j,row,pin in data:
        out.extend(struct.pack('<3q6d',d,i,j,*(quantize(a,b) for a,b in zip(row,pin))))
    return out
def check(q,jobs):
    assert not sys.flags.optimize and sys.byteorder=='little'
    result={}
    den,table=rows()
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'nodes'
        subprocess.run(['c++','-std=c++17','-O3','-pthread','-fno-fast-math','-ffp-contract=off',
                        str(Path(__file__).with_name('wilson_first_step_nodes.cpp')),'-o',str(exe)],check=True)
        for shift in [False,True]:
            name='alpha_12_015_soft' if shift else 'alpha_12'
            data=root_table(q)+coeff_table(den,table,shift)
            out=subprocess.run([str(exe),str(q),str(jobs)],input=data,stdout=subprocess.PIPE,check=True)
            fields=out.stdout.decode('ascii').split()
            assert len(fields)==17
            sums=list(map(int,fields[:3]))
            peaks=[float(a)**.5 for a in fields[3:]]
            components=[Fr(v,(1<<26)*q**4*16) for v in sums]
            value=sum(components)-Fr(3,3208)
            print(q,name,[float(v) for v in components],float(value),flush=True)
            print('maxima',peaks,flush=True)
            result[name]=dict(sums=sums,norm_diagnostics=peaks,decrement_diagnostic=float(value))
            if q==26: assert Fr(829023,10**6)<value<Fr(829025,10**6)
    return result
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--jobs',type=int,default=5)
    parser.add_argument('--q',type=int,default=26)
    args=parser.parse_args()
    out=dict(q=args.q,denominator=16*(1<<26)*args.q**4,results=check(args.q,args.jobs))
    if args.write:
        assert args.q==26
        (ROOT/'data/wilson_first_step_quadrature.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main()
