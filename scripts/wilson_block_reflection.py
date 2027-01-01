"""Independent test of reflection and force identities. See WILSON_BLOCK_REFLECTION.md."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import tempfile
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
ROUTE=ROOT/'mass_gap_swarm_20261221'/'route_f_formal_comp'/'wave16_alpha18_rg_results.json'
SOURCE=Path(__file__).with_suffix('.cpp')
LABELS=['original']+[f'{pin}_{kernel}_{step}' for pin in ('hard','soft')
                     for kernel in ('sym27','slice') for step in (1,2)]


def tv(p,r):
    return 2*max(0,p*p-r)/(4+4*p+r)


def reported():
    data=json.loads(ROUTE.read_text())
    reports=[]
    for case in data['raw_rg_results']:
        if case['group']!='SU2' or case['tag']!='xover_3step':continue
        for j,z in enumerate(case['levels']):
            p,r=z['plaq'],z['rect']
            u,v=z['plaq_se'],z['rect_se']
            # The joint covariance is unavailable. Use the triangle inequality.
            reports.append(dict(alpha=case['alpha'],b=case['beta'],L=z['L'],j=j,
                p=p,p_se=u,r=r,r_se=v,delta=p*p-r,linear_se_cap=2*abs(p)*u+v,
                tv=tv(p,r),tv_5se_shift=tv(max(0,p-5*u),r+5*v)))
    return sorted(reports,key=lambda a:(str(a['alpha']),a['b'],a['j']))


def diagnostics(s,force):
    t,q,f,g,h=s[:5]
    p=(t+q)/2
    r=(f+g+2*h)/4
    ans=dict(p=p,r=r,deficit=p*p-r,tv=tv(p,r),pt=t,ps=q,rt=f,rx=g,rs=h,
             temporal_deficit=t*t-f,spatial_deficit=q*q-h)
    if not force:return ans
    tt,ts,tr,ss,sr,rr=s[5:]
    # Gram of the three summed gradients divided by the number of links.
    G=np.array([[tt,ts,tr],[ts,ss,sr],[tr,sr,rr]])
    c=np.array([9*t,9*q,54*r])
    b=18*p/(tt+2*ts+ss)
    z=np.linalg.solve(G[:2,:2],c[:2])
    assert np.linalg.eigvalsh(G)[0]>0
    qr=np.linalg.solve(G,c)
    residual=c[2]-b*(tr+sr)
    f2=c@qr-18*p*b
    assert f2>=-1e-10
    ans.update(b_sd=b,bt=z[0],bs=z[1],bt3=qr[0],bs3=qr[1],br3=qr[2],
               rectangle_residual=residual,force_lower=np.sqrt(max(0,f2)),
               projected_force2=f2)
    return ans


def evaluate(raw,idx):
    n=len(raw)
    total=raw.sum(0)
    def score(x):return diagnostics(x[idx],idx>0)
    mean=score(total/n)
    jack=[score((total-row)/(n-1)) for row in raw]
    se={k:float(np.std([row[k] for row in jack])*np.sqrt(n-1)) for k in mean}
    half=[score(raw[i::2].mean(0)) for i in range(2)]
    return dict(value=mean,se=se,haar_start=half[0],identity_start=half[1])


def run(args):
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'sample'
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(SOURCE),'-o',str(exe)],check=True)
        def one(i):
            out=subprocess.run([str(exe),'16',str(args.beta),str(args.warm),str(args.records),
                          str(args.seed+1009*i),str(i%2)],stdout=subprocess.PIPE,text=True,check=True)
            return np.fromstring(out.stdout,sep=' ').reshape(9,11)
        with ThreadPoolExecutor(args.workers) as pool:
            raw=np.array(list(pool.map(one,range(args.chains))))
    return dict(args=vars(args),source_sha256=hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
                sampling_sha256=hashlib.sha256((ROOT/'scripts'/'wilson_corner_sampler.cpp').read_bytes()).hexdigest(),
                labels=LABELS,tests={k:evaluate(raw,i) for i,k in enumerate(LABELS)},chains=raw.tolist())


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--wave16',action='store_true')
    ap.add_argument('--warm',type=int,default=192)
    ap.add_argument('--records',type=int,default=256)
    ap.add_argument('--chains',type=int,default=8)
    ap.add_argument('--beta',type=float,default=2.3)
    ap.add_argument('--workers',type=int,default=2)
    ap.add_argument('--seed',type=int,default=23004497)
    args=ap.parse_args()
    if args.wave16:
        result=dict(source=ROUTE.name,sha256=hashlib.sha256(ROUTE.read_bytes()).hexdigest(),
                    tests=reported())
    else:
        assert args.chains>=4 and args.chains%2==0
        result=run(args)
    print(json.dumps(result,indent=2))

