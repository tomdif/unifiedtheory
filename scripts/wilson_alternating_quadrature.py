#!/usr/bin/env python3
"""Quadrature check of the alternating test. Run the first-step strips first."""
from wilson_alternating_curvature import *
from wilson_first_step_quadrature import coeff_table,root_table,subprocess,tempfile,sys
from wilson_first_step_bounds import budget
def alt_rows(soft):
    data=tables(soft=soft)
    den1,w=coefficients(OPT,0)
    assert L%den1==0
    size=[[[0]*4 for _ in range(49**2)] for _ in range(2)]
    out=[]
    def pack(row,d):
        return (*row,(-1 if d[0] else 1)*row[0],0)
    for (d,i,j),(row,cor) in data.items():
        assert cor[0]==row[0]-641601*w.get((d,i,j),(0,))[0]*(L//den1)
        base=row
        for f,terms in enumerate([base,cor]):
            for l,y in enumerate(terms):size[f][i*49+j][l]+=abs(y)
        pos=sum((v+1)*3**(3-a) for a,v in enumerate(d))
        out.append((pos,i,j,pack(base,d),pack(cor,d)))
    den=L*641601
    for m,caps in enumerate([(59,98,807,429),(19,54,438,167)]):
        assert all(sum(r[l]**2 for r in size[m])<(c*den)**2 for l,c in enumerate(caps))
    return den,out
def bounds():
    budget()
    rho=Fr(9,2)
    M=((83*99*rho)**2+83*rho*(808+215))/335
    assert M<4200000
    quad=8*4200000/(rho**22-1)
    assert quad<Fr('1.5e-7')
    e=Fr('3.2e-11')
    dx=(e*115+Fr('2e-14')*14*80+14*Fr('2e-12'))/(1-e)
    assert dx<Fr('4e-9')
    err=(231*dx+841*14*e/(1-e)+22*Fr('2e-11')+Fr('1e-7')+Fr(3,2**27))/335
    assert err<Fr('1e-8')
    return dict(node_error=float(err),quadrature_error=float(quad))
def check(q,jobs):
    assert not sys.flags.optimize and sys.byteorder=='little'
    r=bounds()
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'nodes'
        subprocess.run(['c++','-std=c++17','-O3','-pthread','-fno-fast-math','-ffp-contract=off','-DALTERNATING_TEST',
                        str(Path(__file__).with_name('wilson_first_step_nodes.cpp')),'-o',str(exe)],check=True)
        for shift in [False,True]:
            den,table=alt_rows(shift)
            name='alpha_12_015_soft' if shift else 'alpha_12'
            data=root_table(q)+coeff_table(den,table,shift)
            out=subprocess.run([str(exe),str(q),str(jobs)],input=data,stdout=subprocess.PIPE,check=True)
            fields=out.stdout.decode('ascii').split()
            assert len(fields)==17
            sums=list(map(int,fields[:3]))
            peaks=[float(a)**.5 for a in fields[3:]]
            num=Fr(sum(sums),(1<<26)*q**4)-Fr(81,802)
            # 48 v=48(3+4/r), r in [1,1+10^-6].
            lo=num/336
            hi=num/(48*(3+4/(1+Fr('1e-6'))))
            if q==22: assert Fr('.780748')<lo<hi<Fr('.780751')
            print(q,name,sums,float(lo),float(hi),peaks,flush=True)
            r[name]=dict(sums=sums,norm_diagnostics=peaks,before_errors=[float(lo),float(hi)])
    return r
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--jobs',type=int,default=5)
    parser.add_argument('--q',type=int,default=22)
    args=parser.parse_args()
    out=dict(q=args.q,denominator=(1<<26)*args.q**4,results=check(args.q,args.jobs))
    if args.write:
        assert args.q==22
        (ROOT/'data/wilson_alternating_quadrature.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main()
