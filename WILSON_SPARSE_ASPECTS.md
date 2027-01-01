# Sparse samples on tubes whose lengths grow by powers

24 December 2026 AST · Conditional proof for review · [Carrying momenta](WILSON_FOLDED_MOMENTA.md) · [Isolation sector](WILSON_VACUUM_TAIL.md) · [Invariant grid](WILSON_INVARIANT_TUBES.md)

## 1. Logarithmically many zero-momentum tests

In the [folded-momenta criterion](WILSON_FOLDED_MOMENTA.md#1-a-criterion-involving-only-zero-momentum-energies), retain the same notation, meshes, numbers $S_j,B,a,A$, and
$$
       Q\ge Q_*,\qquad P\le c_* Q^4/(1+\log Q)^5.
$$
One can use the following shorter list for the **same** neutral gap conclusion. Each test asks for a gap at least $Q$ relative to the ordinary Perron value, in the neutral sector with all three spatial momentum components zero. Increase $Q_*$ and decrease $c_*$ by absolute amounts if necessary.

* At $S_0,\ldots,S_J$ include every parity.
* At $2a,2A$ impose the three site reflections, with both signs of the short-axis exchange.
* At $B/8,B/4,B/2,B,2B,4B,8B$ and on the usual invariant grid **only through $44S_0$**, impose the three site reflections and the short-axis exchange.

In particular, the gap is now tested at **$O(1+\log Q)$ lengths** with the pressure crossing available, or $O(1+P/Q+\log Q)$ in the version with no prior pressure data. The largest length is still exponential in a power of $Q$. There is no required uniform growth bound at short physical lengths. As before, under the fixed reference bound one may take $Q=K\sqrt r(1+\log r)^{5/4}$ with $K$ sufficiently large. The test gaps in physical units can tend to zero.

The improvement concerns the large interval between $S_0$ and $B$. The first and last points satisfy
$$
        Q^{40}\le S_0\le256 Q^{40},\qquad \log_2 B\ge Q^{11}.
$$
A uniform real gap on that whole interval would require at least order $\log B$ applications of the previous fixed-ratio comparison. Instead we use the gap that is still available there, which may decrease as $s^{-1/2}$. The coefficient $Q$ of the final exponential estimate survives this loss. The result remains conditional on the Wilson tests and continuum hypotheses.

## 2. Midpoints and the gap between samples

Let $h(s)=s[p_3(1,1,s)-p_2(1,1)]$, in units of $r$. We have $0\le h(s)\le P/(4s)$ for $s\ge1/8$. For the rest of this proof the [ordered comparison](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) is applied to one projection with the full symmetries of the third test and a common finite translation modulus. Use every tested point in choosing the modulus, and [determinant factorization](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator) to keep the ordinary reciprocal-zero bound for all positive real parts. The notation $G(s)$ below denotes this projected gap. For the midpoint argument only, one can use a second projection omitting reflections and exchange, at the same modulus.

For successive $S=S_j$ and $L=S_{j+1}$ choose the left endpoint $S/2$. At $s=(S+L)/2$ the ratio $(s-S/2)/(L-S/2)$ is at least $1/2$. Thus the **unrestricted parity** zero-momentum gap there is at least $Q/2-P/(2S)>Q/3$. The estimates of [§4 of the folded comparison](WILSON_FOLDED_MOMENTA.md#4-passing-a-list-of-labels-to-a-shorter-tube) still apply with a smaller absolute constant in the discarded exponential. In fact $D(s,t/2)/(Qt)=o(1)$ in (7) there. Only the vacuum in the zero coefficient at the midpoint is required. Uniqueness in a nonzero label is used just at the endpoints. Thus the first two tests and the seven specified dyadic points suffice for
$$
                  B h(s)\le e^{-QB/64}\qquad(s\ge B),              \tag{1}
$$
by [§§5–6 there](WILSON_FOLDED_MOMENTA.md#5-the-weak-moving-gap-follows), stopping before the use of the invariant grid.

For $S\le s\le L$, use $L\le256 S^{3/2}$ to obtain
$$
    G(s)\ge Q\frac{s-S/2}{L-S/2}-\frac{P}{2S}
         \ge \frac{Q}{512\sqrt S}-\frac{P}{2S}
         \ge \frac{Q}{1024\sqrt s}.
$$
The test at $8B$ with left endpoint $B/2$ more than suffices to continue this estimate. Hence
$$
                 G(s)\ge\frac{Q}{1024\sqrt s}
                                \qquad(S_0\le s\le8B).              \tag{2}
$$

## 3. The analytic extension with a variable real gap

At a complex length $z$ with $|z|\le 2B$, $\Re z\ge2S_0$, put $R=|z|$, $v=\Re z/2$, and $g_R=Q/(4096\sqrt R)$. The interval $[v,v+8R/3]$ is contained in $[S_0,8B]$ and its right endpoint is at most $4R$. By (2) its gap is at least $g_R$. The normalized top value satisfies
$$
            b=\frac{h(v)}{g_R}\le\frac{2048 P\sqrt R}{Q\Re z}.      \tag{3}
$$
We may assume $h$ is positive on the real interval in (2). If $h$ has a zero there, it vanishes on the remaining ray by monotonicity and then on that interval by real analyticity from the gap, giving the desired conclusion at $4S_0$.

The [isolation sector](WILSON_VACUUM_TAIL.md#2-a-sector-that-widens-as-the-exponent-decreases) applies with energy unit $g_R$, origin $v$ and parameter $T=g_R R/3$. It needs only the gap on the indicated interval, $b\le e^{-100}$, and for this point
$$
          |z-v|<4R/3,\qquad \Re z-v>100\sqrt b\,|z-v|.
$$
Since $|z-v|\le R$, it suffices to have
$$
        \Re z\ge C_0(P/Q)^{1/3} R^{5/6},
                \qquad b\le e^{-100}                               \tag{4}
$$
for a sufficiently large absolute $C_0$, by cubing the second requirement. The bound on the holomorphic top is $2g_R\sqrt b\le1$. Even though the energy unit changes, these analytic continuations agree on overlaps. Each sector is a truncated cone symmetric about the real axis. On an overlap the vertical segment to the real axis stays in both sectors. The real germs agree with the same leading exponent there. Thus the identity theorem glues them. No root labeling in a complex collision away from these sectors is used.

## 4. A curved image of a half-disc

Put $L=S_0$. In the right half-disc $\Re w>0,\ |w|<1.8B$ set
$$
                z(w)=2L+w+L^{1/6} w^{5/6},                        \tag{5}
$$
using the principal power. For all sufficiently large $Q$, $|z(w)|<2B$ since $L/B\to0$. Also
$$
    \Re z(w)\ge 2L+\tfrac14 L^{1/6}|w|^{5/6},
           \qquad R=|z(w)|\le4\max(L,|w|).
$$
Indeed $\cos(5\pi/12)>1/4$. These imply
$$
       \Re z(w)\ge L^{1/6}R^{5/6}/16,\qquad
       b\le C(P/Q)L^{-1/6}R^{-1/3}\le C Q^3 L^{-1/2}.
$$
As $L\ge Q^{40}$, (4) holds with ample slack. Consequently $f(w)=h(z(w))$ is holomorphic with modulus at most 1 on the whole half-disc.

For real $1.2B\le w\le1.4B$ we have $z(w)\ge B$. Thus $|f|\le e^{-QB/64}$ there by (1). Slit the half-disc along this interval. At real $0<x\le B$ its harmonic measure is at least $c_0 x/B$. This is the same fixed half-disc as in [the real tail bound](WILSON_VACUUM_TAIL.md#3-choosing-the-length-from-the-real-decay-itself). After division by $B$ the harmonic measure is positive inside, vanishes along the straight boundary and has positive inward derivative at its midpoint by the boundary point lemma. Apply the maximum principle to $\log|f|$ to get
$$
                     |h(z(x))|\le e^{-c_0 Q x/64}.
$$
At $x=L$ the image in (5) is exactly $4L$. Therefore for an absolute $c_1>0$
$$
                h(s)\le e^{-c_1 Q S_0}\qquad(s\ge4S_0).             \tag{6}
$$
The coefficient depends on the harmonic measure in one fixed domain. Repeating the continuation with a fixed angular loss at each step could give a coefficient that vanishes as the aspect grows.

## 5. End of the return

Use the [invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with the new terminal aspect $B'=4S_0$, so the largest grid point is $11B'=44S_0$. Take $g=\beta Q$ with $\beta$ sufficiently small relative to $c_1$. Equation (6) gives the tail $e^{-gB'/4}$ in units of $g$. The crossing contradiction and the vacuum-tail argument with $T=gB'$ apply just as before. They give $p_3(1,1,1/2)\le e^{-cQ}$. Return the actual zero-momentum gap from $S_0$ to the unit cube as in [§6 of the folded argument](WILSON_FOLDED_MOMENTA.md#6-using-very-long-aspects-only-to-obtain-the-vacuum-estimate). The [product comparison](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) then completes the proof. The grid count now follows from $\log S_0=O(\log Q)$ and the number of steps to $\log_2 B\ge Q^{11}$.


## 6. Scope of the checks

The [twelve scalar lemmas](UnifiedTheory/Audit/WilsonSparseAspects.lean) check the ratio estimates, the real interval budget, the cubing argument and several inequalities for the image of the half-disc. The [axiom audit](scripts/CheckWilsonSparseAspects.lean) is separate from the analytic proof. It does not certify harmonic measure, the earlier projection and folding arguments, or the required Wilson estimates.

