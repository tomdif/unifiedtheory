# Thermal tests with all time translations averaged out

29 December 2026 · Conditional application · [Orbit variance](WILSON_STATIC_ORBIT_VARIANCE.md) · [Dynamics](WILSON_STATIC_GRADIENT_RATES.md) · [Short clocks](WILSON_CURVATURE_BARRIER.md)

## 1. Ordinary Wilson boxes

Use all the reference, rectangular convergence, pressure, field and reconstruction hypotheses of [the short-clock comparison](WILSON_CURVATURE_BARRIER.md#1-a-sufficient-condition), including the common bare coefficient on the auxiliary boxes. This note changes **only** the new test in that result. In particular the construction of an interacting theory has not been established here.

Use spatial cubes of physical side $P_j=2^jP_0$ and ordinary rings of physical period $v$ with
$$
                         P_j/(256j)\le v\le P_j .
$$
Take $m$ ticks around the time circle, $16\mid m$. At each mesh let $B_m$ be the supremum of $B_f$ from [the finite comparison](WILSON_STATIC_ORBIT_VARIANCE.md#1-a-finite-statement) over the real symmetric gauge-invariant readings $|f|\le1$ of two cuts. In particular **the statistic observed on the full field is invariant under translation by one tick**. It is also time-reflection even and invariant under the electric time flip. Only the first 256 nonzero Fourier harmonics and the mean of the translated readings can enter it.

A sufficient open bound for a positive selected physical mass is that for every sufficiently large $j$,
$$
                  \boxed{\displaystyle
               \liminf_{\rm mesh} B_m < 2^{-256}.}                  \tag{1}
$$
Test at the exact cube and on a dense subset of the specified times. One can impose simultaneous spatial symmetries on $f$ away from the cube as allowed in the short-clock comparison. The suprema precede the mesh limit. There is no assumption that the bounded readings are fixed from mesh to mesh.

Indeed along a subsequence realizing (1), the contrapositive of the finite comparison gives $D_f<10^{-20}$ for every such $f$ at sufficiently fine meshes. Thus the mesh lower limit of the supremum $D_m$ is at most $10^{-20}$. This is the hypothesis (2) of the short-clock comparison. Its argument uses [curvature of the thermal trace](WILSON_CLOCK_VARIANCE.md) and a pressure induction, finally choosing one fixed successful size before returning to the physical sequence. If using a separate sign test on the cube, (1) is needed only at the non-cube geometries in §1 of that proof.

The statistic does not compare two independent runs at unrelated couplings. The same variance could be computed by measuring the squared difference on two independent copies of the same periodic box and dividing by two.

## 2. The readings needed inside the supremum

In fact (1) can be tested on the following three types only. Take $p$ as in the orbit estimate and let $\mu=\mathbb E f_0$. All constants specifying a reading are chosen before its expectation is taken.

* Test the mean of $p$ and the norm $\|p-\mu\|_2$.
* For $\sigma=\sqrt{\operatorname{Var}p(0)}\ge 2^{-34}$, test $2^{-71}H_y$, with the two signs, a level $3/8\le u\le5/8$ and an offset $13/32\le y/m\le19/32$ as in [the crossing argument](WILSON_STATIC_ORBIT_VARIANCE.md#4-an-event-that-must-occur-but-misses-some-offsets). There is no subtraction of the empirical mean inside the crossing argument.

Both entries on the first line are 1-Lipschitz and were used with their actual scaling in §3 there. The bound on the second line uses exactly the scaling in §5. Real levels can be replaced by a dense subset by continuity after taking the supremum at each mesh. For the full-field observable, the invariances still hold for the nonlinear readings. In particular any modes transforming nontrivially under the one-step translation have identically zero projection against that observable.

The [resolvent argument](WILSON_STATIC_GRADIENT_RATES.md) gives an alternative sufficient bound in terms of slow scalar spectral weight on these same observables alone. The very small constants in either form are costs of a sufficient criterion. Their values are not estimates of measurable Wilson variances.
