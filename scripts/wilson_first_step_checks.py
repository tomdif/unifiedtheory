#!/usr/bin/env python3
"""Certified one-coordinate strips, see WILSON_FIRST_STEP_QUADRATURE.md.
The FFT only proposes integers. The check uses 64- and 128-bit integers and
unbounded Python integers. Regenerates the witness and stores just the bounds.
"""
from wilson_first_step_flux import *
from scipy.fft import rfftn,irfftn
from fractions import Fraction as Fr
from math import isqrt,ceil
import sys,subprocess,tempfile
SCALE=1<<44
D0=3072
m=6
N=2*m+1
L=N+2
def witness(data):
    ds,block=symbols(data)
    h=np.zeros((N,)*4+(49,49))
    for d,b in zip(ds,block[:,:49**2]): h[tuple(d)]=b.reshape(49,49)
    a=rfftn(h,axes=D,workers=2)
    del h
    v=a.reshape(-1,49,49)
    assert np.shares_memory(a,v)
    for i in range(0,len(v),128):
        v[i:i+128]=np.linalg.inv(v[i:i+128])
    g=irfftn(a,axes=D,s=(N,)*4,workers=2,overwrite_x=True)
    del a,v
    b=np.roll(g,m,axis=D).reshape(N**4,49,49)
    del g
    b=.5*(b+b[::-1].transpose(0,2,1))
    return np.rint(b*SCALE).astype(np.int64)
def run(data,jobs):
    assert not (sys.flags.optimize or sys.byteorder!='little')
    den,table=data
    terms=[]
    for (d,i,j),(h,t,*_) in table.items():
        assert h*D0%den==t*D0%den==0
        if h or t:
            pos=sum((x+1)*3**(3-a) for a,x in enumerate(d))
            terms.append((pos,i,j,h*D0//den,t*D0//den,d[0]))
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'check'
        subprocess.run(['c++','-std=c++17','-O3','-pthread',str(Path(__file__).with_name('wilson_first_step_strips.cpp')),'-o',str(exe)],check=True)
        with tempfile.TemporaryFile() as f:
            witness(data).tofile(f)
            np.array([len(terms)],dtype=np.int64).tofile(f)
            np.array(terms,dtype=np.int64).tofile(f)
            f.seek(0)
            out=subprocess.run([str(exe),str(jobs)],stdin=f,stdout=subprocess.PIPE,check=True).stdout
    w=np.frombuffer(out,np.uint64).reshape(L**4,5,2)
    costs=[[0]*5 for _ in range(L)]
    hist=[[[0]*5 for _ in range(L)] for _ in D]
    for pos,row in zip(product(range(L),repeat=4),w.tolist()):
        up=[]
        for lo,hi in row:
            z=lo+(hi<<64)
            up.append(1+isqrt(z-1) if z else 0)
        for j,h in enumerate(pos):
            for i,x in enumerate(up):hist[j][h][i]+=x
    return hist
def weighted(hist,rho):
    z=rho.numerator
    b=rho.denominator
    f=[z**h*b**(L-1-h) for h in range(L)]
    den=(z*b)**(m+1)*SCALE
    return [max(Fr(sum(v[i]*w for v,w in zip(u,g)), den if i==0 else den*D0)
                for u in hist for g in [f,f[::-1]]) for i in range(5)]
def upper(x):return ceil(x*10**7)/1.e7
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--jobs',type=int,default=5)
    args=parser.parse_args()
    data=coefficients()
    hist=run(data,args.jobs)
    out={'scale':SCALE,'sums_of_ceil_norms':hist,'bounds':{}}
    for q in [1,4,Fr(9,2),5]:
        raw=weighted(hist,Fr(q))
        print(q,[upper(x) for x in raw],flush=True)
        out['bounds'][str(q)]=[upper(x) for x in raw]
    if args.write:
        (ROOT/'data/wilson_first_step_checks.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main()
