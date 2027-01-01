"""Full input-ball estimate for the SU(2) Wilson star. See WILSON_STAR_RETURN_GAP.md."""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

from flint import arb as A, ctx


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


N = tuple(range(8))
pairs = list(combinations(N, 2))


def edge(i, j):
    return i//2 != j//2


def up(x, scale=10**10):
    return int((scale*x).upper().ceil().unique_fmpz())


def down(x, scale=10**10):
    return int((scale*x).lower().floor().unique_fmpz())


def pinned(b):
    g = b/4
    t = 10*b*b/(8+26*b*b)
    d = 25*b**4/(12*(8+26*b*b))*(1+t/(3*(1-t)))
    C = g*g-d/4
    require(C > 0 and 2*d < 1 and t < 1 and 25*b*b < 8, "star parameters")
    for q in range(3):
        row = ((6-q)*g+5*q*g*g)/(1-q*d/4)
        require(row < 1 and 5*g+g*row < 1, "marginal comparison")

    @lru_cache(None)
    def pivot(U, i):
        M = [[A(int(a == c))-g*int(edge(a, c)) for c in U] for a in U]
        k = U.index(i)
        for l in range(len(U)):
            if l == k:
                continue
            require(M[l][l] > 0, "Schur pivot")
            live = [j for j in range(len(U)) if j > l or j == k]
            for a in live:
                r = M[a][l]/M[l][l]
                for c in live:
                    M[a][c] -= r*M[l][c]
        require(M[k][k] > 0, "diagonal")
        q = max(sum(j//2 == a for j in U) for a in range(4) if i//2 != a)
        return 1/(M[k][k]+q*C)

    @lru_cache(None)
    def answer(U, i):
        v = [A(int(j == i)) for j in N]
        rest = tuple(j for j in U if j != i)
        for j in rest:
            if edge(i, j):
                z = answer(rest, j)
                for k in N:
                    v[k] += g*z[k]
        m = pivot(U, i)
        return tuple(x*m for x in v)

    r = [x/4 for x in answer(N[1:], 2)]
    return r, [r[i] for i in (2, 3, 0, 1, 4, 5, 6, 7)]


def bessel(j, x):
    # f_j = j! sum_m x^m / (m! (m+j)!), x = r^2/4
    require(x < 2, "Taylor domain")
    t = s = A(1)
    for n in range(1, 17):
        t = t*x/(n*(n+j))
        s += t
    return s+A(0, (t/100).upper())


def remainders(b, cells):
    # All maxima are outward. Retain the two support functions for every interval.
    D = 10**10
    table = []
    lo = A(1)
    for j in range(cells):
        a, c = 6*b*j/cells, 6*b*(j+1)/cells
        r = A((a+c)/2, ((c-a)/2).upper())
        x = r*r/4
        f1 = bessel(1, x)
        p = bessel(2, x)/(4*f1)
        negdp = r*(p*p-bessel(3, x)/(24*f1))
        mp = 1-3*p-r*r*p*p
        lo = min(lo.lower(), mp.lower(), p.lower())
        cap = min(up(5*b), up(c+b))
        table.append((down(p), up(p), up(b*abs(negdp)), cap, up(c)))
    # Nonnegative p and m' are eigenvalues of a covariance, at most 1/4.
    lo = max(0, down(lo))
    out = []
    for u in range(162, 226):
        z = u*(D//1000)
        lk = b*max(D//4-z, z-lo)/D
        la, la0 = 0, 0
        for p, q, d, cap, c in table:
            e = max(q-z, z-p)
            la = max(la, cap*(e+d))
            la0 = max(la0, c*e)
        out.append((A(u)/1000, lk, A(la)/(D*D), A(la0)/(D*D)))
    return out


def covariance(b, cells):
    rows = pinned(b)
    rem = remainders(b, cells)
    y = {(i, j): min((v[i]+v[j]).upper() for v in rows) for i, j in pairs}
    updates = {}
    for i, j in pairs:
        actions = []
        for a, e in [(i, j), (j, i)]:
            if e in (0, 2):
                continue
            friends = [k for k in N if edge(e, k) and k != a]
            donors = [(min(a, k), max(a, k)) for k in friends]
            prices = []
            for p, lk, la, la0 in rem:
                h = la if edge(a, e) else la0
                r = min((row[a]*h+sum(row[k] for k in friends)*lk).upper() for row in rows)
                prices.append((b*p, r))
            actions.append((donors, prices))
        updates[i, j] = actions
    for _ in range(12):
        new = y.copy()
        for pair in pairs:
            for donors, prices in updates[pair]:
                cost = sum(y[q] for q in donors)
                new[pair] = min(new[pair], min((c*cost+r).upper() for c, r in prices))
        y = new
    return sum(y[i, j] for i, j in pairs if edge(i, j)), [up(a) for a in rows[0]]


def record(cap, cells):
    b = A(cap)
    g = b/4
    w = 1/(1-g)
    a = (1-4*g)*w
    eig = (1+a-((1-a)**2+24*g*g*w).sqrt())/2
    require(0 < eig < w and 0 < eig < 1, "pinned gap")
    linv = 1-6*g-6*w*g*g+eig
    lam = 3*linv/8
    cov, row = covariance(b, cells)
    ratio = b*(cov/lam).sqrt()
    require(lam > 0 and ratio < 1, "star contraction at "+cap)
    return dict(b=cap, row=row, pinned_gap=down(eig), invariant_gap=down(linv),
                pair_gap=down(lam), covariance=up(cov), star_ratio=up(ratio),
                rate=down(-ratio.log()))


def run(bits):
    ctx.prec = bits
    cells = 4096
    rows = [record(cap, cells) for cap in
        ("0.431", "0.44", "0.4415", "0.45", "0.453", "0.458", "0.46", "0.461", "0.4612")]
    rate = A(1)/4000
    theta = (A(rows[-1]["star_ratio"])/10**10)**2*(2*rate).exp()
    cost = 1+A(8)/3*(2*rate).exp()*theta/(1-theta)
    require(theta < 1 and 9*cost < 65536, "odd seam average")
    return dict(scale=10**10, cells=cells, rows=rows, seam_cost=up(cost))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bits", type=int, choices=(160, 256), default=160)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    output = json.dumps(run(args.bits), indent=2, sort_keys=True) + "\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data/wilson_star_return_gap.json").write_text(output)
    print(output, end="")

