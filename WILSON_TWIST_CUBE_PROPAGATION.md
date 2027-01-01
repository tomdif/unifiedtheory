# Propagating the twist-pair bound from one spatial cube

28 December 2026 (New York) · [Side eighteen](WILSON_SHIFTED_NEUTRAL_TRACE.md) · Analytic implication for review · [The target](WILSON_TWIST_PAIR_DEFICIT.md#4-a-fixed-numerical-threshold-on-the-family-of-physical-rectangles) · [Pair estimates](WILSON_SECTOR_PAIR_UPPER.md) · [Arithmetic](scripts/wilson_twist_cube_checks.py) · [Scalar Lean deductions](UnifiedTheory/Audit/WilsonTwistCubeBounds.lean)

## 1. The input and the output

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson law. Keep the bare coefficient $\beta\ge0$ **identical** on every lattice in each comparison. Put
$$
      R(t;\mathbf M)=\frac{\sum_a Z_a(t;\mathbf M)^2}
                                 {8Z(2t;\mathbf M)}-1 .
$$
The eight signs are the temporal center twists. Here are two versions of a sufficient **single measurement**:
$$
                \boxed{ R(j;L,L,L)\le 1/12 .}                      \tag{1}
$$
* Take $L=290j$, $L\ge2^{1024}$ for the explicit variant.
* Take $L=96j$ with $j$ sufficiently large, uniformly in $\beta$, for the [shorter variant](WILSON_ASPECT_NINETY_SIX.md). That argument uses compactness.

Under the finite transfer and amplification results linked below, either input implies
$$
 \begin{aligned}
    \gamma^0(M,M,M)&\ge 0.86/L &&(M\ge L),\\
    R(s;\mathbf M)&\le16(103/200)^8<1/12
       &&\left(\begin{array}{l}
        t=\lfloor s/4\rfloor\ge L,\quad M_i\ge 2t,\\
        M_1 M_2 M_3\le t^3\exp(0.86t/L)/40 .
        \end{array}\right)                                        \tag{2}
 \end{aligned}
$$
The first inequality refers to the first **electric-neutral** logarithmic gap in ticks. The second one bounds the requested ratio for the *ordinary* Wilson integrals, with all sectors in the denominator. The criterion (1) is unproved on the continuum trajectory. Its required aspect ratio is fixed. The [ordinary cut criterion](WILSON_QUOTIENT_OVERLAP.md) supplies a separate input for (2) and has a [converse at enlarged sizes](WILSON_TRANSVERSE_OVERLAP.md).

## 2. Explicit case

Write $u(t)=z_0(t)-1$ for the excited neutral trace in ordinary Perron units on the input cube. The [neutral tail bound](WILSON_SECTOR_PAIR_UPPER.md#3-a-dimension-free-bound-at-a-longer-clock) gives $u(j)<17/50$. Thus $u(L/2)\le (17/50)^{145}$ by powering a nonnegative sum. With $N$ the unnormalized neutral trace,
$$
       1-\frac{N(L)}{N(L/2)^2}
            \le 1-\frac{1}{(1+u(L/2))^2}
            \le2(17/50)^{145}<2^{-224}.                            \tag{3}
$$
Apply the [integer neutral disc result](WILSON_INTEGER_DISC.md#1-statement) and [its propagation step](WILSON_NEUTRAL_DISC.md#8-propagating-the-gap). We use a detail of that proof. On the original cube one symmetric partition $D$, either the ordinary partition or the sum over magnetic backgrounds at zero electric character, has excited trace below $0.000006$ at time $L$. The **same choice** has
$$
       z^D(t;M,M,M)-1\le e^{-0.86t/L}
         \qquad (M\ge 2\lceil0.91L\rceil,\ t\ge M/2) .              \tag{4}
$$
The positive trace $D$ contains the ordinary neutral subspace, has ordinary Perron value, and has unit spectral multiplicities in all four directions. This follows from [the center identities](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes). For the alternate proof at $L=96j$ the same conclusion follows from [the shorter comparison](WILSON_ASPECT_NINETY_SIX.md). The older proof of (3) via the large power is used only at $L=290j$.

## 3. Recovering the entire family

For clarity, fix one spatial direction at length $v>t$, leaving the other two spectators implicit. For $w\ge v$ one has
$$
           \log z^D(t;w)\le\frac{w}{v-t}\log z^D(t;v).
$$
In fact $(v/t)\log D(t;w)-\log D(v;w)$ is at least $(v/t-1)\log z^D(t;w)$ by monotonicity in time in Perron units. By symmetry, unit multiplicities and raising powers in the spatial reading, it is at most $(w/t)\log z^D(t;v)-\log z^D(w;v)$. This is the [spatial comparison](WILSON_NEUTRAL_PURITY.md#4-amplification-and-continuity-from-zero-coupling).

Start (4) with side $2t$ and enlarge the three spatial lengths in succession, always with old length $2t$. This gives
$$
       \log z_0(t;\mathbf M)
              \le\log z^D(t;\mathbf M)
              \le (M_1 M_2 M_3/t^3)e^{-0.86t/L}\le1/40.
$$
In particular $z_0(t)\le e^{1/40}<103/100$. Now [the merger bound](WILSON_SECTOR_PAIR_UPPER.md#3-a-dimension-free-bound-at-a-longer-clock) gives (2). This last step is necessary when the successful symmetric trace was magnetic. It does not require the seven ordinary charged sectors to have small total weight.

## 4. Uniformity in the physical parameters

Suppose the refining family has $d\to\infty$ ticks per unit, with a choice of $j=j(d)$ satisfying the size condition of one variant and $L/d\le C$ for one fixed finite $C$ on all sufficiently fine meshes. The single missing assumption is (1) at their actual coefficients. There is no requirement to know (1) at earlier coefficients. Then the rate in (2) on large cubes is at least $0.86/C$ in physical units.

To see explicitly why (2) includes the [tube family](WILSON_TWIST_PAIR_DEFICIT.md#4-a-fixed-numerical-threshold-on-the-family-of-physical-rectangles), let $Q=K\sqrt r(1+\log r)^{5/4}$, $s=\lfloor rd/Q\rfloor$ and $\mathbf M/d$ approximate $(r,r,ur)$, $1/4\le u\le K r^{3/2}(1+\log r)^{-1/4}$. For sufficiently large fixed $r$ and all sufficiently fine meshes, with uniform unit rounding, $t\ge rd/(5Q)$ and $M_i\ge2t$. Moreover
$$
          M_1 M_2 M_3/t^3\le 1000 u Q^3,\qquad
          0.86t/L\ge 0.172\,r/(CQ).
$$
Since $\log(40000 u Q^3)=O_K(\log r)$ uniformly while $r/Q$ grows faster than $\log r$, one sufficiently large fixed $r$ meets the volume condition for the entire interval. More generally any fixed aspect with $s/d$ growing faster than the logarithm of the spatial volume in physical units and with $M_i\ge 2t$ obeys the same comparison once the stated constants fit.

The previously required family of bounds can therefore be replaced by one check per mesh at bounded physical size. This is a sufficient reduction. The estimate (1) still has to be obtained for the interacting weak-coupling Wilson integrals. A mass-gap theorem would additionally require the existence, nontriviality and identification of the reconstructed continuum theory.

