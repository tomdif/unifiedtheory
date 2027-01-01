#!/usr/bin/env python3
"""DOES THE 2+1 CDT PATH INTEGRAL PRODUCE EINSTEIN GRAVITY'S REDUCED
ACTION?  (test, not a derivation)

Input to the Monte Carlo: only the Regge form of the Einstein-Hilbert
action, summed over causal triangulations.  Nothing about a background.
Claim under test (Ambjorn-Jurkiewicz-Loll 2001 for 2+1): the spatial
volume V(t) of the dominant geometries behaves as if governed by the
minisuperspace action obtained from Einstein gravity with a round-S^2
ansatz, ds^2 = dt^2 + a(t)^2 dOmega_2, V = 4 pi a^2:

    S_eff[V] = c1 * sum_t (V_{t+1} - V_t)^2 / (V_{t+1} + V_t) + lambda * sum_t V_t

Two consequences, checked separately:
  A. MEAN SHAPE (classical solution at fixed total volume): the round
     three-sphere, V(t) ~ cos^2(t/B).  Competing shapes fitted with the
     same number of parameters: cos (round S^2 x ... i.e. a 2-sphere
     profile), cos^3 (the 3+1 de Sitter form), gaussian, semicircle.
  B. FLUCTUATIONS (kinetic term): the variance of the slice-to-slice
     difference d_t = V_{t+1} - V_t should scale LINEARLY with the local
     volume, var(d_t) ~ (V_t + V_{t+1}) / (2 c1).  Log-log slope 1 is
     the Einstein kinetic term; slope 0 would be a volume-independent
     stiffness, slope 2 a scale-free (multiplicative) one.

REGISTERED READINGS (before looking at the chain)
  (i)   cos^2 is the best of the five shapes AND the variance slope is
        1 within error: the reduced Einstein action is recovered.
  (ii)  one of the two fails: partial - report which.
  (iii) neither: the ensemble is not in a semiclassical phase, or the
        chain is too short / not stationary.

usage: cdt_minisuperspace_3d.py log.txt [burn=500] [dimension=3] [core=0]
(works on the public-code logs and on cdt_mc/cdt logs; in 3+1 the
Einstein prediction is cos^3 and the same linear variance law)
"""
import math, sys
import numpy as np

path = sys.argv[1]; burn = int(sys.argv[2]) if len(sys.argv) > 2 else 500
DIM = int(sys.argv[3]) if len(sys.argv) > 3 else 3   # 3: Einstein predicts cos^2; 4: cos^3
CORE = float(sys.argv[4]) if len(sys.argv) > 4 else 0.0  # fit only slices with <V> > CORE * peak (0: whole blob)
rows = [np.array(l.split()[1:], dtype=np.int64) for l in open(path) if l.startswith("PROFILE")]
P = np.array(rows)[burn:]
M, T = P.shape
print(f"dimension {DIM}: Einstein prediction for the mean shape is {'cos^2' if DIM == 3 else 'cos^3'}")
print(f"{M} sweeps after burn-in {burn}; T={T}; <spatial volume>={P.sum(1).mean():.0f} +- {P.sum(1).std():.0f}")

# ---- align every configuration on its centre of volume (time is periodic)
ang = 2 * math.pi * np.arange(T) / T
c = np.arctan2((P * np.sin(ang)).sum(1), (P * np.cos(ang)).sum(1)) / (2 * math.pi) * T
shift = np.round(c).astype(int) % T
offs = np.arange(-(T // 2), T - T // 2)
A = np.array([P[i, (shift[i] + offs) % T] for i in range(M)]).astype(float)

# ---- stationarity and autocorrelation (blob width = rms time extent)
width = np.sqrt((A * offs ** 2).sum(1) / A.sum(1))
def tau_int(x):
    x = x - x.mean(); n = len(x); v = float(x @ x) / n
    if v == 0: return 0.5
    t = 0.5
    for k in range(1, n // 4):
        r = float(x[:-k] @ x[k:]) / ((n - k) * v)
        if r < 0.05: break
        t += r
    return t
tw = tau_int(width)
q = M // 4
print(f"blob rms width: quarters = " + ", ".join(f"{width[i*q:(i+1)*q].mean():.3f}" for i in range(4)) +
      f"   (integrated autocorrelation time ~{tw:.0f} sweeps -> ~{M/(2*tw):.0f} independent samples)")
print(f"centre drift over the chain: {np.ptp(np.unwrap(c * 2 * math.pi / T) * T / (2 * math.pi)):.1f} slices")

# ---- A. mean shape
mean = A.mean(0)
nblock = max(4, min(20, int(M / (2 * tw)))) if tw > 0 else 20
blocks = np.array([b.mean(0) for b in np.array_split(A, nblock)])
err = blocks.std(0, ddof=1) / math.sqrt(nblock)
stalk = float(np.median(np.sort(mean)[:T // 4]))
blob = mean > max(5 * stalk, CORE * mean.max())
print(f"\nA. MEAN SHAPE  (stalk {stalk:.1f} per slice; blob = {int(blob.sum())} slices; {nblock} blocks for errors)")
print("   offset: " + " ".join(f"{o:5d}" for o in offs[blob]))
print("   <V>   : " + " ".join(f"{v:5.0f}" for v in mean[blob]))
print("   +-    : " + " ".join(f"{e:5.0f}" for e in err[blob]))
x = offs[blob].astype(float); y = mean[blob] - stalk; e = np.maximum(err[blob], 1.0)
shapes = {
    "cos^2  (S^3; Einstein in 2+1)": lambda u: np.where(np.abs(u) < math.pi / 2, np.cos(u) ** 2, 0.0),
    "cos    ": lambda u: np.where(np.abs(u) < math.pi / 2, np.cos(u), 0.0),
    "cos^3  (S^4; Einstein in 3+1)": lambda u: np.where(np.abs(u) < math.pi / 2, np.cos(u) ** 3, 0.0),
    "gaussian": lambda u: np.exp(-u ** 2),
    "semicircle": lambda u: np.sqrt(np.clip(1 - u ** 2, 0, None)),
}
print("   shape                          B (slices)   t0     chi^2/dof    R^2")
res = {}
for name, fn in shapes.items():
    best = None
    for B in np.linspace(2.0, 3 * len(x), 600):
        for t0 in np.linspace(-1.5, 1.5, 31):
            p = fn((x - t0) / B)
            if (p * p).sum() == 0: continue
            a = (y * p / e ** 2).sum() / (p * p / e ** 2).sum()
            chi = (((y - a * p) / e) ** 2).sum()
            if best is None or chi < best[0]: best = (chi, B, t0, a, p)
    chi, B, t0, a, p = best
    r2 = 1 - ((y - a * p) ** 2).sum() / ((y - y.mean()) ** 2).sum()
    res[name] = chi / (len(x) - 3)
    print(f"   {name:30s} {B:7.2f}   {t0:5.2f}   {chi/(len(x)-3):9.2f}   {r2:.4f}")
order = sorted(res, key=res.get)
print(f"   ranking by chi^2/dof: " + " < ".join(n.split()[0] for n in order))

# ---- B. fluctuations: var(V_{t+1} - V_t) against local volume
print("\nB. FLUCTUATIONS OF THE SLICE-TO-SLICE DIFFERENCE")
D = A[:, 1:] - A[:, :-1]
S = A[:, 1:] + A[:, :-1]
ok = (mean[1:] > 5 * stalk) & (mean[:-1] > 5 * stalk)
varD = D.var(0)[ok]; mS = S.mean(0)[ok]
# block errors on the variance
vb = np.array([b.var(0) for b in np.array_split(D, nblock)])[:, ok]
verr = vb.std(0, ddof=1) / math.sqrt(nblock)
print("   <V_t+V_t+1>   var(d)     +-      var/(sum)")
for s_, v_, e_ in sorted(zip(mS, varD, verr)):
    print(f"   {s_:9.0f}   {v_:8.0f}  {e_:6.0f}    {v_/s_:.3f}")
lx = np.log(mS); ly = np.log(varD); w = (varD / np.maximum(verr, 1e-9)) ** 2
W = w.sum(); mx = (w * lx).sum() / W; my = (w * ly).sum() / W
slope = (w * (lx - mx) * (ly - my)).sum() / (w * (lx - mx) ** 2).sum()
# slope error by block jackknife
sl = []
for j in range(nblock):
    vj = np.concatenate([b for i, b in enumerate(np.array_split(D, nblock)) if i != j]).var(0)[ok]
    lyj = np.log(vj); myj = (w * lyj).sum() / W
    sl.append((w * (lx - mx) * (lyj - myj)).sum() / (w * (lx - mx) ** 2).sum())
sl = np.array(sl); serr = math.sqrt((nblock - 1) / nblock * ((sl - sl.mean()) ** 2).sum())
ratio = varD / mS
print(f"   log-log slope of var(d) against local volume: {slope:.3f} +- {serr:.3f}"
      f"   (Einstein kinetic term: 1;  range of volumes x{mS.max()/mS.min():.1f})")
print(f"   var(d)/(V_t+V_t+1): mean {ratio.mean():.3f}, spread {ratio.std():.3f}"
      f"  ->  c1 ~ {1/(2*ratio.mean()):.3f} (if the kinetic term alone set the variance)")
