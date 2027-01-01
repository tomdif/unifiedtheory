# Selecting a nontrivial scalar limit by the size of a Wilson correlation

29 December 2026 · Proof for review · [Fixed scales](WILSON_POINT_MASS_PROFILE.md) · [Scalar rigidity](WILSON_SCALAR_CLOCK_RIGIDITY.md) · [Radial formula](WILSON_SCALAR_MASS_INVERSION.md)

## 1. Selection and conclusion

Keep the infinite-lattice symmetric plaquette sum $A_b$ and $S=\lfloor b^{1/3}\rfloor$ of [the fixed-scale application](WILSON_POINT_MASS_PROFILE.md#1-a-nontrivial-point-limit). For integers $n\ge4$ put
$$
        C_b(n)=\mathbb E[A_b\,\tau_{ne_0} A_b]-36 a_b .
$$
Here $a_b$ is the single-price invariant covariance in [the infinite-lattice estimate](WILSON_BULK_NEUTRAL_DECAY.md#1-result). This is the positive-energy autocorrelation with the full translation-invariant part subtracted. The subtraction is available even without an ergodicity assumption.

Fix $8<p<10$, $0<q<2$, and **any** target scale $N=N_b\ge S$. Let $D=D_b$ be any maximizer over the indicated integers of
$$
             \boxed{\displaystyle W_b(n)=
                 \frac{n^p C_b(n)}{1+(n/N)^{p-q}}.}                \tag{1}
$$
Then the following claims hold as $b\to\infty$:
$$
    \liminf D/S>0,\qquad
    \limsup D/N\le ((p-2)/(2-q))^{1/(p-q)} .                        \tag{2}
$$
Use $D$ steps per unit and scale the invariant-subtracted mark by $C_b(D)^{-1/2}$. There are subsequential two-point limits at all separated points. They are scalar, rotation invariant, have no energy-zero atom and have a nonzero positive mass measure in the sense of a **nonzero measure on $[0,\infty)$** in [the normalization (2)](WILSON_SCALAR_CLOCK_RIGIDITY.md#1-result). In particular the measure is allowed to charge only zero mass. Along any extraction with $k=\lim(D/N)^{p-q}$ the radial correlation obeys
$$
      C(1)=1,\qquad 0<C(t)\le
          \frac{t^{-p}+k t^{-q}}{1+k},\qquad
            -C'(1)=\frac{p+kq}{1+k}.                             \tag{3}
$$
Equality at the upper bound in (2) along a subsequence forces the mass measure there to be concentrated at zero. If $D/N\to0$, then instead
$$
         \zeta([0,M])\le \frac{M^{p-2}}{4\pi\, k_0(1)},\qquad
         k_0(s)=\int_0^\infty e^{-u-s^2/(4u)}du,                   \tag{4}
$$
so there is no massless pole. This estimate still permits a continuum of masses approaching zero. The scale $D$ and amplitude are chosen by (1). A physical renormalization prescription would require a further comparison.

## 2. Compactness and the limit

By the time transfer and the infinite-lattice estimates, $C_b(n)\ge0$ and
$$
          C_b(n)\le C(n^{-8}+S^{-6}n^{-2}).
$$
For fixed $b$ this gives $W_b(n)\to0$ as $n\to\infty$. On the other hand there is a fixed small $\epsilon>0$ for which $C_b(\lfloor\epsilon S\rfloor)\ge c(\epsilon S)^{-8}$ uniformly for sufficiently large $b$. Indeed the error relative to the leading scalar in [the pair comparison](WILSON_NEUTRAL_PAIR_WINDOW.md#1-what-is-obtained) is bounded by $C\epsilon^{3/2}+o(1)$ and subtracting the invariant term costs $O(\epsilon^8)$ in these units. Thus the maximum exists, is positive and is at least $c' S^{p-8}$. On $n\le S$ the objective is at most $C n^{p-8}$. This proves the first part of (2).

Set $k_b=(D/N)^{p-q}$. The maximizing property gives for every $n\ge4$
$$
            0\le\frac{C_b(n)}{C_b(D)}
                 \le\frac{(n/D)^{-p}+k_b(n/D)^{-q}}{1+k_b}.        \tag{5}
$$
Thus the normalized positive-energy measures have all the needed positive-time bounds. To be precise about the invariant subtraction, start in each reflected space with $A_b$ shifted into its positive side and subtract its projected invariant vector there. [The identification of all such projections](WILSON_CROSS_CLOCK_SPECTRUM.md#4-removing-the-invariant-sector) and the mixed moment identities on the complements show that all clock calculations in the scalar proof apply to these projected marks. The only change to their correlation is the subtracted constant, the same for all spatial and temporal offsets. The permutation and reflection relations are unchanged. This argument does not require uniform bounds on the normalized invariant component that was removed.

Extract with $k_b\to k\in[0,\infty]$. The compactness argument of [the scalar slices](WILSON_SCALAR_CLOCK_SLICES.md#1-a-point-limit-with-lattice-symmetries) applies by (5), giving the corresponding upper bound in (3), with $t^{-q}$ for $k=\infty$. At $n=D$ there is equality, and hence the limit is one at time one. The bound at infinite time tends to zero, so no energy-zero atom is created by a collapse of spectral weight. At short times (5) gives the strict bound $o(t^{-10})$ since $p<10$. The scalar rigidity theorem proves that the limit has representation (2) there and is strictly positive at every separated radial argument. Both sides of the inequality in (3) are differentiable and touch at one, giving the derivative identity.

## 3. The slope constraint

By [the radial kernel](WILSON_SCALAR_MASS_INVERSION.md#2-extracting-a-zero-mass-pole-and-the-lower-edge-from-position-space),
$$
         t^2 C(t)=4\pi\int k_0(tm)\,d\zeta(m).
$$
The right side is decreasing and has strictly negative derivative at every $t>0$ unless $\zeta$ is supported on $\{0\}$. This follows directly by differentiation on any compact positive mass interval and monotonicity on its complement. In particular $-C'(1)\ge2$. The value $k=\infty$ would give $-C'(1)=q<2$, an impossibility. For finite $k$ it follows that $k\le(p-2)/(2-q)$, with the claimed equality case. This proves all of (2)–(3). When $k=0$, use $t=1/M$ in the radial kernel and the upper bound in (3) to get (4).

For a quantitative illustration take $p=9,q=1$. Here $\limsup D/N\le7^{1/8}$. If a target $N\gg S$ gives $D/N\to0$, the upper bound on the mass measure near zero is $O(M^7)$, in the resulting units. The scalar law $\zeta(dm)=c\,m^6dm$ with $c$ chosen so $C(1)=1$ gives $C(t)=t^{-9}$ and illustrates why this does not imply a strictly positive support gap.

## 4. What can be read from a prescribed target scale

If $0<\liminf D/N$, one can use $N$ itself as the observation scale. Pass to a further subsequence $D/N\to d>0$. For $n/N\to t>0$ the normalized ratio in (5) tends to $C(t/d)$ by the positive-time convergence, in particular $C_b(\lfloor N\rfloor)/C_b(D)\to C(1/d)>0$. Consequently normalization at the prescribed scale produces a nontrivial scalar limit $C(t/d)/C(1/d)$. Its mass set is the former set divided by $d$. This formulation uses the ratios of actual infinite-lattice correlations and places no finite-volume transfer assumption at that scale.

The selection does not guarantee a lower bound on $D/N$ when the target has exponential size. Nor is finiteness of a few ratios enough to conclude a gap. The example in §3 has a nonzero response on every positive-energy interval.

