"""Two-vertex, four-edge graph. Neutral, invariant under exchange of halves.

SU(2) uses the fundamental character and a buffered matrix exponential.
O(2) uses signed Fourier sectors. U(1) includes charge conjugation.
All enclosures are computed with real balls and absolute tail estimates.
"""
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from math import factorial
from flint import arb, arb_mat, ctx
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_missing_exchange.json"
ZERO = arb(0)
ONE = arb(1)
ROOTS = (1,2,3)
EXTEND = 0
CASES = {102:(14,8),140:(15,8),200:(16,10),250:(18,12),400:(22,16)}


def interval(x, digits=8):
    m = 10**digits
    lo = int((x*m).lower().floor().unique_fmpz())
    hi = int((x*m).upper().ceil().unique_fmpz())
    return [lo,hi]


def addtrace(H, clocks, doubled):
    # Eigenvalues of V K agree with those of K^1/2 V K^1/2.
    powers = {}
    for q in ([2,4,6,8,12,16,24,32] if doubled else [2,4,6,8,12,16]):
        if q==2:
            powers[q] = H*H
        elif q==6:
            powers[q] = powers[2]*powers[4]
        else:
            powers[q] = powers[q//2]*powers[q//2]
        clocks[q] += powers[q].trace()


class Data:
    def __init__(self, cents):
        self.b = arb(cents)/100
        self.J,self.R = CASES[cents]
        self.J += EXTEND
        self.R += 2*EXTEND
        self.N = 36+EXTEND
        self.I = [self.b.bessel_i(i) for i in range(2*self.N+5)]
        self.a = [(self.I[i]-self.I[i+2])/(i+1) for i in range(2*self.N+1)]
        self.eb = self.b.exp()

    @lru_cache(None)
    def outerI(self, i):
        return (2*self.b).bessel_i(i)

    def exterior(self, T):
        m = self.R+2
        q = (self.b/(m+1))**(4*T)
        assert q<1
        return ((self.eb*self.outerI(m))**(2*T)
                *((m//2+2)/(1-q)+q/(1-q)**2))

    def su2(self,r,s):
        # r,s are twice the two endpoint spins. r <= s are even.
        J,b = self.J,self.b
        clocks = {q:ZERO for q in (2,4,6,8,12,16,24,32)}
        for parity in (0,1):
            if r==0 and parity:
                continue
            pairs = [(n,d) for n in range(s//2,J+1)
                     for d in range(parity,r//2+1)]
            h = {v:i for i,v in enumerate(pairs)}
            C = arb_mat(len(h),len(h))
            K = arb_mat(len(h),len(h))
            for (n,d),i in h.items():
                u,v = n+d,n-d
                K[i,i] = self.a[u]*self.a[v]
                z = (u+1)*(v+1)
                for x,y in ((n+1,d),(n,d+1)):
                    if (x,y) not in h:
                        continue
                    if x!=n:
                        def f(k):
                            return (2*n+3)**2-(k+1)**2
                    else:
                        def f(k):
                            return (k+1)**2-(2*d+1)**2
                    w = (x+y+1)*(x-y+1)
                    mult = 2 if y!=d and d==0 else 1
                    C[i,h[x,y]] = C[h[x,y],i] = (b/8)*(arb(mult*f(r)*f(s))/(z*w)).sqrt()
            addtrace(C.exp()*K,clocks,r==s)
        entries = [sum(((self.a[n+d]*self.a[n-d]).sqrt()
                        for d in range(-r//2,r//2+1)),ZERO)
                   if n>=s//2 else ZERO for n in range(J+1)]
        tay = [b**i/factorial(i) for i in range(2*J+3)]
        e = sum((x*y*tay[2*J+2-n-m] for n,x in enumerate(entries)
                 for m,y in enumerate(entries)),ZERO)
        ratio = b/(2*J+3)
        tail = self.outerI(2*J+2)/(1-ratio**2)
        return clocks,self.eb*(e+tail)

    def harmonic(self,g,m,l):
        # O(2) zero labels represented by 0 and -1.
        # U(1) zero labels represented by 0 (even) and -1 (odd).
        N,I,b = self.N,self.I,self.b
        clocks = {q:ZERO for q in (2,4,6,8,12,16,24,32)}
        if g=="O2" and m!=l and l>0:
            k = max(m,0)
            eig = I[(l+k)//2]*I[(l-k)//2]/4
            return {q:(1+int(k!=0))*eig**q for q in clocks},ZERO
        if l<=0:
            alt = m!=l if g=="O2" else m==-1
            ext = g=="O2" and not alt
            sign = 1 if m==0 else -1
            ns = list(range(int(alt),N+1))
            dim = len(ns)+int(ext)
            K,V = arb_mat(dim,dim),arb_mat(dim,dim)
            for i,n in enumerate(ns):
                K[i,i] = I[n]**2/(4 if g=="O2" else 1)
                for j,a in enumerate(ns):
                    if a*n:
                        V[i,j] = I[abs(a-n)]+(-1 if alt else 1)*I[a+n]
                    elif n+a:
                        V[i,j] = arb(2).sqrt()*I[a+n]
                    else:
                        V[i,j] = I[0]
            if ext:
                k = dim-1
                V[k,k] = ONE
                K[0,0] = K[k,k] = (I[0]**2+sign)/4
                K[0,k] = K[k,0] = I[0]*(1+sign)/4
        else:
            assert m==l
            dim = 2*N+1+2*int(g=="O2")
            K,V = arb_mat(dim,dim),arb_mat(dim,dim)
            for n in range(-N,N+1):
                K[n+N,n+N] = I[abs(n)]*I[abs(m-n)]/(4 if g=="O2" else 1)
                for a in range(-N,N+1):
                    V[n+N,a+N] = I[abs(a-n)]
            if g=="O2":
                for i,n in enumerate((m,0)):
                    k = 2*N+1+i
                    V[k,k] = ONE
                    K[k,k] = I[m]*I[0]/4
                    K[k,n+N] = K[n+N,k] = I[m]/4
        addtrace(V*K,clocks,m==l)
        return clocks,self.eb*2*I[0]*I[N+1]/(1-b/(2*N+4))

def results(traces,err,T):
    p = [ZERO]+traces
    e = [ONE]
    for i in range(1,5):
        e.append(sum(((-1)**(k-1)*e[i-k]*p[k] for k in range(1,i+1)),ZERO)/i)
    live = [ONE]
    for i in range(1,5):
        # Pointwise maxima dominate the two lists in a common matching.
        # Any increase in e_i is at most err times the preceding e_(i-1).
        upper = e[i-1] if i==1 else live[i-1].upper()
        live.append(e[i]+arb(0,(err*upper).upper()))
    assert all(x>0 for x in live)
    return [interval(-(live[r+1]/(live[r]*live[1])).log()/T) for r in ROOTS]


def check(cents,g):
    data = Data(cents)
    labels = list(range(0,data.R+1,2))
    if g!="SU2":
        labels.insert(1,-1)
    work = {T:{name:[ZERO]*4 for name in ("diag","full")} for T in (2,4)}
    err = {T:{name:data.exterior(T) for name in ("diag","full")} for T in (2,4)}
    even = None
    count = 0
    for j,l in enumerate(labels):
        for r in labels[:j+1]:
            if g=="U1" and r!=l:
                continue
            c,d = data.su2(r,l) if g=="SU2" else data.harmonic(g,r,l)
            count += 1
            if g=="U1" and r==l==0:
                even = c,d
            for T in (2,4):
                delta = T*d*(c[2].sqrt()+d)**(T-1)
                cost = delta*(2*c[T]+delta)
                for name in ("full","diag"):
                    if name=="diag" and r!=l:
                        continue
                    err[T][name] += cost
                    for i in range(4):
                        q = T*(i+1)
                        work[T][name][i] += (c[q]**2+c[2*q])/2 if r==l else c[q]**2
                if g=="U1" and r==-1:
                    # Previous count keeps even x odd at zero winding.
                    y,z = even
                    de = T*z*(y[2].sqrt()+z)**(T-1)
                    err[T]["diag"] += de*(c[T]+delta)+y[T]*delta
                    for i in range(4):
                        q = T*(i+1)
                        work[T]["diag"][i] += c[q]*y[q]
    output = {"blocks":count,"clocks":{}}
    for T in (2,4):
        output["clocks"][str(T)] = {
            "all_e8":results(work[T]["full"],err[T]["full"],T),
            "prior_rule_e8":results(work[T]["diag"],err[T]["diag"],T)}
    return output



def photon(side,T):
    # One modeled state per signed-permutation orbit, one vacuum.
    from itertools import combinations_with_replacement
    z = [(arb.pi()*j/side).sin()**2 for j in range(side//2+1)]
    e = [ONE, ZERO, ZERO, ZERO, ZERO]
    n = 0
    for i,j,k in combinations_with_replacement(range(len(z)),3):
        energy = 4*(z[i]+z[j]+z[k]).sqrt().asinh()
        if energy>2:
            continue
        assert energy<2
        y = (-T*energy).exp()
        n += 1
        for r in range(4,0,-1):
            e[r] += e[r-1]*y
    return {"count":n,"g_e8":[interval(-(e[r+1]/(e[r]*e[1])).log()/T)
                              for r in range(1,min(n,4))]}


def compare(record):
    # Four decimal bounds from MH1AI section 1.1, rank order as printed.
    samples = {
        "102": ([29562,49273,54585,29633,52081],[25510,32711,37405,27052,34503],[15447,21594]),
        "140": ([25102,37904,44002,25455,39648],[16434,21801,26338,18893,22255],[12622,18136]),
        "200": ([20904,27684,34389,22557,27579],[7966,14331,18595,7331,15124],[10085,15611]),
        "250": ([17961,23999,30130,19947,23692],[6340,12920,18297,4050,11651],[8844,14774]),
        "400": ([11820,20365,25315,11893,21930],[5771,11489,19327,3236,7854],[7189,13599])}
    rejected = {}
    for key, groups in record.items():
        for label,prior in zip(("SU2","O2","U1"),samples[key]):
            clocks = groups[label]["clocks"]
            for i,v in enumerate(prior):
                t = "2" if i<3 else "4"
                pos = i%3
                lower = label=="SU2" or (label=="O2" and pos>0)
                old = clocks[t]["prior_rule_e8"][pos]
                new = clocks[t]["all_e8"][pos]
                q = v*10000
                if lower:
                    assert q<=old[0] and old[1]<=q+10000,(key,label,i,old,q)
                    bad = new[1]<q
                    assert bad or new[0]>=q
                else:
                    assert q>=old[1] and old[0]>=q-10000,(key,label,i,old,q)
                    bad = new[0]>q
                    assert bad or new[1]<=q
                desc = label+"_T"+t
                rejected[desc] = rejected.get(desc,0)+int(bad)
        for t in ("2","4"):
            for r in range(3):
                a,b,c = [groups[label]["clocks"][t]["all_e8"][r] for label in ("SU2","O2","U1")]
                assert a[0]>max(b[1],c[1])
    assert rejected==dict(SU2_T2=15,SU2_T4=8,O2_T2=10,O2_T4=4,U1_T2=10)
    for key,bound in [("200",2063),("250",2877)]:
        x,y,_ = record[key]["O2"]["clocks"]["4"]["all_e8"]
        assert 1000*y[1]<bound*x[0]
    print("Rejected prior one-sided bounds",rejected,flush=True)
    return rejected


def verify(test=False):
    record = {}
    for cents in ([200] if test else CASES):
        record[str(cents)] = {}
        for g in ("SU2","O2","U1"):
            cell = check(cents,g)
            record[str(cents)][g] = cell
            print(cents,g,cell["clocks"]["2"]["all_e8"],
                  cell["clocks"]["4"]["all_e8"],flush=True)
    if test:
        return record
    cases = {str(s):{str(t):photon(s,t) for t in [4,10]} for s in [4,6,8,12,16]}
    print('Photon check',cases['16'])
    return dict(rejected=compare(record),graph=record,model=cases)


if __name__=="__main__":
    ap = ArgumentParser()
    ap.add_argument("--write",action="store_true")
    ap.add_argument("--extended",action="store_true")
    ap.add_argument("--test",action="store_true")
    ap.add_argument("--bits",type=int,default=216)
    args = ap.parse_args()
    ctx.prec = args.bits
    EXTEND = int(args.extended)
    obj = verify(args.test)
    record = json.dumps(obj,indent=2,sort_keys=True)+"\n"
    if args.test:
        print(obj)
    elif args.extended:
        prior = json.loads(OUT.read_text())
        for k,g in obj['graph'].items():
            for label,cell in g.items():
                for t,ct in cell['clocks'].items():
                    for name,items in ct.items():
                        for u,v in zip(items,prior['graph'][k][label]['clocks'][t][name]):
                            assert u[0]<=v[1] and v[0]<=u[1]
        assert obj['model']==prior['model']
        print('All 180 clock enclosures intersect the previous ones.')
    elif args.write:
        OUT.write_text(record)
    else:
        assert OUT.read_text()==record

