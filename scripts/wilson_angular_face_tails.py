"""Exact endpoint certificates for the SU(2) mixed plaquette estimate.

No external input files for the proof. The polynomial witnesses were found by
floating point linear programming. All checks below use integers and rationals.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction as F
from math import factorial, comb
from pathlib import Path
import json
import argparse

if not __debug__:
    raise RuntimeError("Enable assertions")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_angular_face_tails.json"
SCALE = 10**14


def char_poly(m):
    # Monomial coefficients of sum_j m_j U_j(x).
    p = [0] * len(m)
    a, b = [], [1]
    for c in m:
        for i, t in enumerate(b):
            p[i] += c * t
        w = [0] + [2*y for y in b]
        for i, t in enumerate(a):
            w[i] -= t
        a, b = b, w
    return p


def product_poly(a, b):
    u = [0]*(len(a)+len(b)-1)
    for i, t in enumerate(a):
        for j, z in enumerate(b):
            u[i+j] += t*z
    return u


def exp_lower_poly(b,c,n=24):
    # Truncation of exp(b(c-x)), scaled by n! h^n.
    u,v = b*c,-b
    h = u.denominator*v.denominator
    a,d = int(u*h),int(v*h)
    f = [1]
    den = 1
    for k in range(1,n+1):
        f = product_poly(f,[a,d])
        den *= (n+1-k)*h
        f[0] += den
    return f,den


def positive(poly,a,b):
    # Bernstein coefficients on [a,b], common positive scale.
    n = len(poly)-1
    h = a.denominator*b.denominator
    x,d = int(h*a),int(h*(b-a))
    z = [0]*(n+1)
    for j,w in enumerate(poly):
        c = w*h**(n-j)
        for k in range(j+1):
            z[k] += c*comb(j,k)*x**(j-k)*d**k
    co = [sum(z[k]*comb(i,k)*(factorial(n)//comb(n,k)) for k in range(i+1))
          for i in range(n+1)]
    def rec(p,r):
        if min(p)>=0:
            return 1,r
        if p[0]<0 or p[-1]<0 or r>28:
            raise AssertionError((r,p[0]<0,p[-1]<0))
        lft,rgt=[p[0]<<n],[p[-1]<<n]
        for j in range(1,n+1):
            p=[x+y for x,y in zip(p,p[1:])]
            lft.append(p[0]<<(n-j))
            rgt.append(p[-1]<<(n-j))
        m1,d1=rec(lft,r+1)
        m2,d2=rec(rgt[::-1],r+1)
        return m1+m2,max(d1,d2)
    return rec(co,0)


def exp_upper(x,n=125):
    assert 0<=x<n+1
    t,s=F(1),F(1)
    for j in range(1,n+1):
        t=t*x/j
        s+=t
    return s + t*x/(n+1-x)


def lower_w(j,b,n=60):
    h=b/2
    t=h**j/factorial(j)
    s=t
    for k in range(1,n+1):
        t=t*h*h/(k*(j+k+1))
        s+=t
    return s


def witness(b,c,threshold,m):
    assert b>0 and 0<=c<1 and threshold>0
    if c not in (F(0), F(1,2)):
        assert c==F(707107,1000000) and 2*c*c>1
    expbc=exp_upper(b*c)
    ratios=[expbc*abs(x)/(SCALE*lower_w(j,b)) for j,x in enumerate(m)]
    q=max(ratios)
    assert q*threshold < 1, (b,int(10**6/q))
    f=char_poly(m)
    lo,den=exp_lower_poly(b,c)
    p=product_poly(f,lo)
    p[0]-=den*SCALE
    neg=positive(p,F(-1),c)
    pos=positive(f,c,F(1))
    return dict(b=str(b),c=str(c),target_reciprocal=str(threshold),
                certified_reciprocal_floor_millionths=int(10**6/q),
                degree=len(m)-1,active_fourier_index=ratios.index(q),
                negative_side=neg,positive_side=pos)

WITNESSES=[
    ('4.39', '0', '12.72', [49743112609997, -8990052019736, -31666274017800, 7281594085486, 16256913549382, -6452029609988, -2183730326804, 601579765410, 168008112091, 39312346661, 8333765986, 1614364135, 287841835, 47531572, -7308076, -1051082]),
    ('5.6', '0', '33.62', [44848739615974, -740445545235, -29767369463424, -2863523491685, 19799280070136, 106055237704, -5044598924983, -1833277512443, 593235184982, 172899801332, 45816006572, 11125447717, 2492325184, 518063082, -100421888, 18232734]),
    ('5.91', '0', '43.57', [43682601677558, -6873711660843, -30244463779254, 5256462883276, 19311598748358, -6394075776340, -5944947053186, 2258401749783, 765122390291, -62641126787, -64993677694, -16572906967, -3901136206, -852517725, -173809866, -33203484]),
    ('7.08', '0', '119.65', [39592580068891, 819279780236, -28572052617794, 1417388831199, 20227918859480, 86969624026, -9733034719116, -333169219560, 1675296145760, -596506116325, -194034099175, 58064630522, 16081332292, 4143579654, 997842508, 225496968]),
    ('8.0', '0', '264', [37636856005736, 4477160096655, -27716026744645, -2633072486319, 20415159499960, 3760440348181, -11073974221963, -3900357839133, 2743110731282, 848200427730, -388214471898, 128946295678, 39723460379, 11405233630, 3065135863, 774009268]),
    ('9.65', '0.5', '12.72', [24832901867569, 23607118681124, 1174696873455, -16936253451486, -14695190123668, -98615414686, 9657085357250, 7752189437740, 1271899935689, -1738498879016, -725899422118, 280852941780, 101178908673, -34085657343, 10779120500, 3210803179, -903662154, 240978701, 61043675, 14723336, -3388485, -745581, -157132, -31772]),
    ('12.07', '0.5', '33.62', [22740697717411, 23142946649540, 4828796896315, -14160475073420, -14034523768517, -1641270366757, 10893750876567, 10818041699950, 4849643478913, -1701781593417, -1964075230906, -898767237916, 385144343130, 155103483648, -58887417635, -21138724474, 7193370574, 2326107232, -716362406, 210537389, 59161658, -15923112, -4111501, -1020042]),
    ('12.7', '0.5', '43.57', [22171573810973, 21849736801458, 3910891421598, -15285354414018, -14365595639094, -2155446428615, 10588515868567, 9683032376774, 3885618278736, -2939000602570, -2392160453706, -1134473694961, 504554145656, 211149803303, -83398797451, -31175358679, 11057046948, 3729468269, -1198837086, 367988793, 108059654, -30407769, -8212673, -2132087]),
    ('15.0', '0.5', '119.65', [20010007810446, 19571805217871, 2135516801306, -15250107414855, -14197122150679, -1776353103066, 10572930730466, 9406727469044, 2157360792757, -5093818962963, -4213722099768, -1578919684980, 1113077873817, 524892002631, 234536618371, -99531788577, 40202780047, 15486590037, -5699824117, 2007791285, 677990005, -219799732, 68507971, 20556019]),
    ('17.0', '0.707107', '12.72', [12554122686030, 17361546090887, 12420859014512, 1382848822890, -8062904194058, -11342172517508, -7541372508735, -843560540932, 4549248418375, 5964635804359, 4127497009919, 1399347361217, -392780686472, -652462738519, -317806145647, 54136955376, 65283562038, 27631871064, -11198622252, 273525681, 1624486896, -583063180, 201499563, -67128981, 21583083, -6704220, 2013974, -585662]),
    ('21.03', '0.707107', '33.62', [11378453368164, 15938351856771, 11815537691788, 1920695341354, -6844112113214, -10326659110129, -6893357366722, -425983675864, 5585445489573, 7337869733556, 5675534358784, 1921671000898, -617617840787, -1635114348244, -909641426704, -238251786196, 247521697691, 121411489332, 57258321832, -25993767352, 11372140861, 4799791835, 1956370493, -770811598, -293842025, 108475033, -38811498, -13469582]),
    ('22.1', '0.707107', '43.57', [11112213269509, 15538945867317, 11451976481466, 1706080909066, -6989512683417, -10422210164687, -7080458803614, -563244734539, 5402957634537, 7249573457735, 5510024054908, 1718223014167, -964696413151, -1974615275698, -1130207939936, -287986040477, 324877110704, 165475871801, 80655698526, -37878915027, 17158693724, 7504701378, 3172209628, -1297079893, -513484051, 196972117, -73273440, -26453564]),
    ('26.1', '0.707107', '119.65', [10107736245683, 14025610586308, 10177739080956, 952110621499, -7142337752480, -10398452246425, -6975731913925, -618957548195, 5368759101030, 7029520158894, 5101258664411, 781812802909, -2249649741918, -3434172564473, -2147054731159, -719994859142, 493482412179, 419718346459, 226915169340, -118046216489, -59964873976, -29359898319, 13930399692, 2286928676, -2862324785, 1241292576, 523119230, -214375207]),
]


@lru_cache(None)
def meets(c, edge):
    ans = []
    active = [i for i in range(4) if c[i]%2]
    assert len(active)==2
    for dims in combinations(active,2-int(edge)):
        for signs in product((-1,1),repeat=len(dims)):
            a=list(c)
            for j,s in zip(dims,signs):
                a[j]+=s
            ans.append(tuple(a))
    return frozenset(ans)
@lru_cache(None)
def neighbors(c, edge):
    ans=set()
    for p in meets(c,edge):
        for dims in combinations([i for i in range(4) if p[i]%2==0],2-int(edge)):
            for signs in product((-1,1),repeat=len(dims)):
                a=list(p)
                for j,s in zip(dims,signs): a[j]+=s
                ans.add(tuple(a))
    ans.remove(c)
    return frozenset(ans)
def canon(seq):
    cols=[[],[]]
    for z in zip(*seq):
        y=tuple(t-z[-1] for t in z)
        cols[z[-1]%2].append(min(y,tuple(-u for u in y)))
    mix=sorted(cols[0])+[tuple(i+1 for i in y) for y in sorted(cols[1])]
    return tuple(zip(*mix))
def build(edge,h):
    apex=(0,0,1,1)
    nb=neighbors(apex,edge)
    assert len(nb)==(20 if edge else 72)
    touches={q:meets(q,edge) for q in nb}
    def expand(prefix):
        locked=set()
        for c in prefix[:-1]: locked.update(meets(c,edge))
        cts=Counter()
        for q,m in touches.items():
            if not locked.isdisjoint(m):continue
            cts[canon(prefix[-(h-1):]+(q,))]+=1
        return cts
    paths={(apex,):1}
    for _ in range(h-1):
        later=Counter()
        for p,m in paths.items():
            for y,n in expand(p).items():later[y]+=n*m
        paths=later
    order=sorted(paths)
    ix={p:i for i,p in enumerate(order)}
    R=[{ix[q]:a for q,a in expand(p).items()} for p in order]
    return R,sum(paths.values())
def cw(edge,h,it=16):
    R,tot=build(edge,h)
    x=[1]*len(R)
    for _ in range(it):
        y=[sum(n*x[j] for j,n in row.items()) for row in R]
        x=y
    y=[sum(n*x[j] for j,n in row.items()) for row in R]
    assert min(x)>0
    bound=max((1000000*b+a-1)//a for a,b in zip(x,y))
    assert all(1000000*b<=bound*a for a,b in zip(x,y))
    return len(R),tot,bound

def animals(edge,h,r):
    R,tot=build(edge,h)
    # Supersolution y/S >= r^{-1} product (1+y_i/S)**a_i.
    S=10**9
    x=[0]*len(R)
    d=[S**sum(row.values())*r.numerator for row in R]
    for k in range(2000):
        y=[]
        for row,den in zip(R,d):
            raw=S*r.denominator
            for j,m in row.items(): raw*=(S+x[j])**m
            y.append((raw+den-1)//den)
        if x==y:
            for i,row in enumerate(R):
                rhs=S*r.denominator
                for j,m in row.items():
                    rhs *= (S+x[j])**m
                assert x[i]*d[i]>=rhs
            return dict(orbit_count=len(R),history_count=tot,
                        rounds=k+1,upper_vector=x,scale=S,
                        reciprocal=str(r),memory=h)
        assert all(a<=b<S for a,b in zip(x,y))
        x=y
    raise ValueError("No supersolution")


def verify():
    results=[witness(F(b),F(c),F(t),m) for b,c,t,m in WITNESSES]
    cards=[("0","4.39","5.6","5.91","7.08"),
           ("0.5","9.65","12.07","12.7","15"),
           ("0.707107","17","21.03","22.1","26.1")]
    targets=["12.72","33.62","43.57","119.65"]
    assert len(results)==13
    for c,*bb in cards:
        for b,t in zip(bb,targets):
            assert any(F(d["c"])==F(c) and F(d["b"])==F(b)
                       and F(d["target_reciprocal"])==F(t) for d in results)
    info={}
    for edge,h,threshold,ha,r,ra in [
            (True,5,12700045,4,"12.72","33.55"),
            (False,4,43410379,3,"43.57","119.50")]:
        n,p,bound=cw(edge,h)
        assert bound==threshold and bound < F(r)*10**6
        assert F(ra)<F("33.62" if edge else "119.65")
        name="edge" if edge else "vertex"
        info[name]=dict(path=dict(orbit_count=n,history_count=p,
                               memory=h,upper_millionths=bound,matvecs=16),
                        animal=animals(edge,ha,F(ra)))
    return dict(witnesses=results,enumeration=info)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    arg=ap.parse_args()
    res=verify()
    j=json.dumps(res,sort_keys=True,indent=2)+"\n"
    if arg.write:
        OUT.write_text(j)
    else:
        assert OUT.read_text()==j
    print(len(res["witnesses"]),"exact face witnesses")
    for name,d in res["enumeration"].items():
        print(name,d["path"],"animal iterations",d["animal"]["rounds"])

