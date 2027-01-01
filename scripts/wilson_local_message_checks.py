"""Finite checks for period changes, local codes and the midpoint argument."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from itertools import product
from math import exp, log, sqrt

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_local_message_checks.json"

powm = np.linalg.matrix_power
tr = np.trace


def near(x, y):
    np.testing.assert_allclose(x, y, rtol=1e-9, atol=3e-11)


def kernels(rng):
    # The second group includes nearly trapped states with very small Perron mass.
    for d in (2, 3, 5, 9):
        for _ in range(12):
            a = rng.random((d, d))
            a = a @ a.T + rng.uniform(.03, 10)*np.eye(d)
            yield a / np.linalg.eigvalsh(a)[-1]
    for mass in (1e-12, 1e-8, .01, .5):
        for q in (.1, .7, .98, .999999):
            v = np.sqrt([mass, 1-mass])
            yield q*np.eye(2)+(1-q)*np.outer(v, v)


def circles(T, rng, cnt):
    eig, vec = np.linalg.eigh(T)
    Z = lambda a: np.sum(eig**a)
    H = 64
    for w in (4, 8):
        d = H//2-w
        A = powm(T, w)*rng.random(T.shape)  # intentionally nonsymmetric
        B = powm(T, d)
        E = vec.T @ A @ vec
        marked = tr(A @ powm(T, H-w))
        twice = tr(A @ B @ A.T @ B)
        near(twice, np.sum(E**2*np.outer(eig**d, eig**d)))
        assert np.sum(np.diag(E)**2*eig**(2*d)) <= twice+1e-10 <= marked+2e-10
        for L in (16, 17, 25, 32, 40, 61, 64, 102, 200):
            g = L-w
            for t in (.125, .25, .5, 1):
                if 2*(g-t*d) < 1:
                    continue
                val = tr(A @ powm(T, g))
                rhs = sqrt(Z(2*(g-t*d))*Z(2*w)**(1-t)*marked**t)
                assert val <= rhs+1e-10
                cnt["period_changes"] += 1


def tilted(T, cnt):
    K = T @ T
    z = tr(K @ K)
    prob = K**2/z
    eig, U = np.linalg.eigh(K)
    q = eig[-2]
    x = U[:, -2]
    f, g = np.maximum(x, 0), np.maximum(-x, 0)
    f, g = f/np.linalg.norm(f), g/np.linalg.norm(g)
    c = f @ K @ g
    r, s = f @ K @ f, g @ K @ g
    assert min(r, s) >= q-1e-10 and c <= 1-q+1e-10
    near(c*c, (r-q)*(s-q))
    mids = []
    for a in (f, g):
        ray = a @ K @ a
        D = z*np.outer(a,a)/(ray*K)
        near(np.sum(prob*D), 1)
        near(np.sum(prob*D**2), z/ray**2)
        # law of x, y and z before and after the tilt
        triple = np.einsum('ij,ik,kj->ijk',K,T,T)/z
        near(np.sum(triple, axis=2), prob)
        mid = np.einsum('ijk,ij->k',triple,D)
        near(mid, (T @ a)**2/ray)
        mids.append(mid)
        if ray >= .5:
            good = (D>=1/16)&(D<=64*z)
            assert np.sum((prob*D)[good]) >= 7/8-1e-10
            cnt["large_rayleigh_tilts"] += 1
        cnt["tilted_moments"] += 1
    aff = np.sum(np.sqrt(mids[0]*mids[1]))
    near(aff, c/sqrt(r*s))
    assert np.minimum(*mids).sum() <= aff+1e-10
    p = np.sqrt(prob.sum(0))
    assert p @ np.sqrt(prob) @ p <= 1/sqrt(z)+1e-10
    cnt["midpoint_overlaps"] += 1


def bands(T, rng, cnt):
    # Add a sector with a slowly moving sign, then randomize that sign.
    q = np.linalg.eigvalsh(T)[-2]**64
    G = np.kron(T, np.array([[.999999, .000001],[.000001,.999999]]))
    swap = np.arange(len(G)) ^ 1
    B = powm(G, 31)
    C = G @ G
    K = B @ C @ B
    psi = np.abs(np.linalg.eigh(G)[1][:,-1])
    W = rng.random((3, len(G), len(G)))
    W /= W.sum(0)
    W = (W+W.transpose(0,2,1))/2
    W = (W+W[:,swap][:,:,swap])/2
    H = [B @ (C*w) @ B for w in W]
    near(sum(H), K)
    n = 4
    Z = tr(powm(K, n))
    p = np.zeros(8)
    for word in product(range(3), repeat=n):
        A, u = np.eye(len(K)), 0
        for ch in word:
            A = A @ H[ch]
            u |= 1 << ch
        p[u] += tr(A)/Z
    near(p.sum(), 1)
    full = 7
    disjoint = sum(p[i]*p[j] for i,j in product(range(8),repeat=2) if i&j==0)
    union = 0
    for mask in range(8):
        A = sum((H[i] for i in range(3) if (mask >> i) & 1), np.zeros_like(K))
        D = K-A
        r = max(abs(np.linalg.eigvalsh(A)))
        s = max(abs(np.linalg.eigvalsh(D)))
        assert r <= q**(31/32)+(1-q**(31/32))*(psi @ A @ psi)+1e-9
        assert r*s <= ((1+q**(31/32))/2)**2+1e-9
        a, b = tr(powm(A, n))/Z, tr(powm(D, n))/Z
        near(a, sum(p[i] for i in range(8) if (i & (full^mask)) == 0))
        assert a*b <= disjoint+1e-10
        union += a*b
        cnt["complementary_bands"] += 1
    assert disjoint <= union+1e-10
    cnt["two_ring_laws"] += 1


def overlap_decoder(rng, cnt):
    # One-dimensional periodic analogue. Inputs have two bits per site.
    # Last-step noisy Y_i is sampled by a shared proposal index.
    # Recovery uses old Y and a neighboring site, decoded locally.
    for trial in range(80):
        step = 100
        ncenters = 8*(2+trial%4)
        N = ncenters*step
        old = rng.integers(0,2,size=(N,2))
        decoded = np.full_like(old,-1)
        for color in range(8):
            known = decoded[:,0] >= 0
            keep = known & np.roll(known,1) & np.roll(known,-1)
            new = old.copy()
            rec = np.full_like(old,-1)
            rec[keep] = decoded[keep]
            for j in range(color,ncenters,8):
                loc = (j*step+np.arange(-85,86))%N
                inputs = old[loc,0]
                # Independent shared proposals, one bounded index per site.
                proposal = rng.integers(0,2,size=(171,4))
                accept = (proposal==inputs[:,None]) | (rng.random((171,4))<.25)
                sent = np.argmax(accept,axis=1)
                sent[~accept.any(1)] = 4
                # On failure use the first proposal.
                y = proposal[np.arange(171),sent%4]
                fresh = rng.integers(0,2,size=(171,2))
                def advance(x):
                    # A triangular local map of uniforms, with one-site inverse.
                    u = x[loc] ^ y[:,None]
                    u[:,1] ^= np.roll(u[:,0],1)
                    u[10:161] = fresh[10:161]
                    v = u.copy()
                    v[:,1] ^= np.roll(u[:,0],1)
                    return v ^ y[:,None]
                write = loc[5:166]
                new[write] = advance(old)[5:166]
                allowed = keep[write] | (abs(np.arange(-80,81))<=65)
                rec[write[allowed]] = advance(decoded)[5:166][allowed]
                cnt["decoded_patches"] += 1
            mask = rec[:,0]>=0
            assert np.array_equal(rec[mask],new[mask])
            old,decoded = new,rec
            cnt["overlap_stages"] += 1
        assert np.array_equal(old,decoded)
        cnt["decoded_circles"] += 1


def arithmetic(cnt):
    # Exact rounding and gaps of anchor classes at the two extreme regimes.
    for r,Dn in product((64,80,128,192),(16,31,256)):
        H = r*Dn
        lengths = {H//4,H-1,H,H+1,2*H-1,2*H,23*H+12}
        for L in lengths:
            short = L<H
            n = 16 if short else 6*(L//H)
            cls = 16 if short else 6
            a = [(2*i*L+n)//(2*n) for i in range(n)]
            if not short:
                for i in range(n):
                    j = i+cls
                    assert (a[j%n]+(j//n)*L)-a[i] >= H
                    cnt["separated_anchor_pairs"] += 1
            gap = max(np.diff(a+[L]).tolist())
            margin = F(r,16 if short else 4)-F(gap,2*Dn)-F(1,2)
            assert margin > F(14,10)
            cnt["anchor_circles"] += 1
    assert F(1,2)+32768*F(1,10**6)<F(60,100)
    assert F(51,100)+7*F(1,100)<F(65,100)
    assert 2*F(1,4)-F(11,32)==F(5,32)
    assert exp(-31/136)<.797
    assert 2**.005*exp(1/256)*.8985**(255/256)<.91
    assert exp(-1/256)*sqrt(.85)>.915
    assert .93**(256/255)*exp(-1/255)>.925
    assert ((15/16)*exp(-1/256)/.93)**256>2
    assert F(3)*F(7,6)-4 == -F(1,2)
    cnt["margins_and_exponents"] += 9
    for j in range(64):
        for k in range(4):
            V = 2**(3*j+k)
            # Sixth powers of the cost divided by volume.
            assert V*2**(3*j) <= 8*2**(6*j)
            assert F(V**7,(V*2**j)**6) <= F(8,2**(3*j))
            cnt["dyadic_pressure_steps"] += 1



def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng = np.random.default_rng(281216)
    arithmetic(cnt)
    overlap_decoder(rng,cnt)
    for T in kernels(rng):
        circles(T,rng,cnt)
        tilted(T,cnt)
        bands(T,rng,cnt)
    s=json.dumps({"counts":cnt, "scope":"finite matrices, one-dimensional overlapping message examples and arithmetic only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

