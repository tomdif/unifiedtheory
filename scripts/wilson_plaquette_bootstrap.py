"""Small, translation and axis averaged SU(2) loop equations on a periodic box."""

from collections import Counter, defaultdict
from functools import lru_cache

D = (-4,-3,-2,-1,1,2,3,4)
ZERO = (0,0,0,0)


def step(p,e):
    q = list(p)
    q[abs(e)-1] += 1 if e>0 else -1
    return tuple(q)


def inv(p):
    return tuple(-x for x in p[::-1])


def clean(p):
    q = []
    for j in p:
        if q and q[-1]==-j:
            q.pop()
        else:
            q.append(j)
    a = 0
    while a*2 < len(q) and q[a]==-q[-1-a]:
        a += 1
    return tuple(q[a:len(q)-a])


def letters(p):
    d = {}
    v = []
    for x in p:
        if x not in d:
            k = len(d)//2+1
            d[x] = k
            d[-x] = -k
        v.append(d[x])
    return tuple(v)


@lru_cache(100000)
def loop(p):
    q=clean(p)
    if not q:
        return ()
    return min(letters(r[j:]+r[:j]) for r in (q,inv(q)) for j in range(len(q)))


SQUARE = loop((1,2,-1,-2))


def paths(k, dest=ZERO, q=ZERO, p=(), lim=0):
    # Enumerate all open paths, or modulo the hyperoctahedral group at dest=0.
    if k==0:
        if q==dest:
            yield p
        return
    for d in (list(range(-lim+1,0))+list(range(1,min(lim,4)+1)) if lim else D):
        if p and p[-1]==-d:
            continue
        z=step(q,d)
        if sum(abs(x-y) for x,y in zip(z,dest))<k:
            yield from paths(k-1,dest,z,p+(d,),max(lim,abs(d)+1) if lim else 0)


def loops(k):
    return sorted({loop(p) for p in paths(k,lim=1) if p[0]!=-p[-1]})


def sd(p,e):
    # Left derivative on the link from the origin to e, at this base.
    # A + b B = 0. Twice the identity in the text.
    a, b = Counter(), Counter()
    q=ZERO
    for j,d in enumerate(p):
        r=step(q,d)
        i=1 if q==ZERO and d==e else (-1 if r==ZERO and d==-e else 0)
        if i:
            cut=j if i>0 else (j+1)
            a[loop(p)] -= 2*i
            a[loop(p[:cut]+inv(p[cut:]))] -= 4*i
        q=r
    assert q==ZERO
    for d in D:
        if abs(d)!=abs(e):
            f=(e,d,-e,-d)
            b[loop(p+inv(f))] += 1
            b[loop(p+f)] -= 1
    return a,b


def equations(k,extra=True):
    seen=set()
    for j in range(4,k+1,2):
        for t in loops(j):
            for p in (t,inv(t)):
                for i in range(j):
                    q=p[i:]+p[:i]
                    for e in (D if extra else (q[0],)):
                        a,b=sd(q,e)
                        row=tuple(sorted((l,a[l],b[l]) for l in a.keys()|b.keys() if a[l] or b[l]))
                        if row and row not in seen:
                            seen.add(row)
                            yield q,e,row


def reflect(p):
    return tuple(-d if abs(d)==4 else d for d in p)


def gram(mode,p,q):
    def term(a):
        if mode[0]=='n':
            return loop(p+inv(a))
        if mode[0]=='s':
            return loop(p+inv(reflect(a)))
        if mode[0]=='l':
            return loop((4,)+p+(-4,)+inv(reflect(a)))
        raise ValueError(mode)
    if len(mode)==1:
        return (term(q),)
    if mode[1] in 'ri':
        return term(q),term(inv(q))
    raise ValueError(mode)


def gramentries(mode,p,q):
    z=gram(mode,p,q)
    if len(z)==1:
        return ((z[0],1),)
    return (z[0],1),(z[1],1 if mode[1]=='r' else -1)


def halfspace(p):
    z=m=M=0
    for d in p:
        if abs(d)==4:
            z+=d//4
            m=min(z,m)
            M=max(z,M)
    return not z and m==0 and M<=2


def positions(p):
    q=ZERO
    out=[]
    for d in p:
        out.append(q)
        q=step(q,d)
    return out,q


def splitloop(p):
    a,q=positions(p)
    assert q==ZERO
    for i,x in enumerate(a):
        for j in range(i+4,len(p)):
            if x==a[j]:
                yield p[i:j],p[j:]+p[:i]


def straight(a):
    k=0
    while k<len(a)//2 and a[k]==-a[-1-k]:
        k+=1
    return a[:k],a[k:len(a)-k]


def changebase(a,b):
    # use all common vertices on the two cyclic words
    p,x=straight(a)
    q,y=straight(b)
    s,h=positions(p)
    t,k=positions(q)
    u,_=positions(x)
    v,_=positions(y)
    for i,m in enumerate(u):
        for j,n in enumerate(v):
            if all(m[r]+h[r]==n[r]+k[r] for r in range(4)):
                yield x[i:]+x[:i],y[j:]+y[:j]


def pairrow(a,b,c,d):
    row=Counter()
    row[loop(a+b)]+=1
    row[loop(a+inv(b))]+=1
    row[loop(c+d)]-=1
    row[loop(c+inv(d))]-=1
    return row


def cis(p,dim):
    h=m=M=0
    for x in p:
        if abs(x)==dim:
            h+=1 if x>0 else -1
            m=min(m,h)
            M=max(M,h)
    return m,M,h


def swap(p,dim):
    return tuple(-x if abs(x)==dim else x for x in p)


def normword(mode,d,p):
    r=inv(swap(p,abs(d)))
    return loop((d,)+p+(-d,)+r) if mode=='l' else loop(p+r)


def cuts(p):
    n=len(p)
    for i in range(n):
        a=p[i:]+p[:i]
        d=a[0]
        for j in range(1,n):
            if a[j]==-d:
                x=a[1:j]
                y=inv(a[j+1:])
                z=cis(x,abs(d))
                w=cis(y,abs(d))
                if z[2]==w[2]==0 and (z[0]>=0 and z[1]<=2 and w[0]>=-2 and w[1]<=0 if d>0 else
                    w[0]>=0 and w[1]<=2 and z[0]>=-2 and z[1]<=0):
                    yield 'l',d,x,swap(y,abs(d))
        for d in range(1,5):
            if not any(abs(i)==d for i in a):
                continue
            for j in range(1,n//2+1):
                x,y=a[:j],inv(a[j:])
                z,w=cis(x,d),cis(y,d)
                if z[2]==w[2]==0 and ((z[0]>=0 and z[1]<=2 and w[0]>=-2 and w[1]<=0) or
                    (w[0]>=0 and w[1]<=2 and z[0]>=-2 and z[1]<=0)):
                    yield 's',d,x,swap(y,d)

