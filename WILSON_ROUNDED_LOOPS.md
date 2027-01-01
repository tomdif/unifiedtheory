# A continuum criterion using rounded local Wilson loops only

27 December 2026 (New York) · Partial Wilson estimate and conditional gap proof for review · [Center-blind criterion](WILSON_QUOTIENT_GAP.md) · [Sign recovery](WILSON_CENTER_RECOVERY.md) · [Stable local frames](WILSON_LOCAL_LOOP_FRAMES.md)

## 1. The actual open estimate

On each ordinary four-dimensional $SU(2)$ Wilson cube at the original selected coefficient let $s$ denote the side in ticks and $P$ the physical side. Use the assumptions of [the quotient criterion](WILSON_QUOTIENT_GAP.md#1-statement). Assume at each fixed tested size that, on sufficiently fine meshes,
$$
                     c\log s\le b\le C\log s,\qquad c>0 ,
$$
with a common lower constant. Choose a fixed $k\ge\max(3,14/c)$ integral. For each of the four times
$$
          0,\quad l,\quad s/2,\quad s/2+l,\qquad
              7s/32\le l\le s/4,\qquad l\ {\rm even},
$$
use the closed slab of half-width $8k$ ticks. Keep the local trace list of [the frame construction §1](WILSON_LOCAL_LOOP_FRAMES.md#1-which-loops) in each slab. Every number is the squared normalized fundamental trace of a contractible walk of at most ten links, or equivalently a shifted normalized **adjoint** trace. Round it down to the nearest multiple of $s^{-64}$. Call each array $J_t$.

Define
$$
   \alpha_s=\max_l\sup_{E,F}
    \left|\Pr(E\cap F)-\Pr(E)\Pr(F)\right|
$$
where $E$ is any event in $(J_0,J_l)$ and $F$ any event in $(J_{s/2},J_{s/2+l})$. The measurements are local and have finite alphabets. The decision functions on the arrays may be completely nonlocal. In particular taking a maximum over individual traces is insufficient.

On the physical sizes in the quotient criterion a sufficient **open input** for a positive selected gap is
$$
          \boxed{\displaystyle
       \liminf_{\rm mesh}\alpha_s
                 =o\big(((\log P)\log\log P)^{-2}\big).}           \tag{1}
$$
Here (1) is demanded at the same common-coefficient extraction, with a uniform little-oh on the dense tail. No unrounded measurement, winding bit or charged loop is used. The thickness in ticks and loop length stay fixed through the continuum limit. The output contains $O_k(s^3\log s)$ bits per slab. This estimate on events remains unresolved.

## 2. No continuity assumption on the measured decision

Let $R_t$ be the *unrounded* adjoint-link array of the slab. We first simulate the joint law of all four $R_t$ from the four $J_t$ by separate randomized kernels. This compares laws without claiming pointwise recovery of a measurable decision at a rounded input.

Put $\zeta=s^{-12}$, $\delta=s^{-64}$ and $a=s^{-8}$. By the frame estimate (3) and a union bound over $O_k(s^3)$ sites, the probability of any exceptional frame is at most
$$
                C_k(1+b)^{3/2}s^{-3}.                             \tag{2}
$$
On the complementary event all reconstructed rotations have angular error at most $C\delta\zeta^{-4}=Cs^{-16}$ relative to a simultaneous vertex gauge on each slab. Apply independent Haar vertex rotations to the reconstruction, reusing each rotation on all incident observed links. Then multiply each link independently on the left by uniform noise in an angular ball of radius $a$ about the identity of $SO(3)$.

To check the simulation, first do the same on the exact framed arrays, using the same vertex rotations. The error on each link prior to adding noise is unchanged by these isometries. Two angular balls of radius $a$ with centers at distance $v\le a/2$ give laws of TV distance at most $C v/a$: their difference lies in the annulus of radii $a-v,a+v$, with mass $O(a^2 v)$ against ball mass comparable to $a^3$. These volume estimates follow from the double cover by unit quaternions. The product error, conditional on the true arrays and chosen vertex rotations, is at most $C_k s^3 s^{-16}/a=C_k s^{-5}$. Use the trivial error one on the exceptional event. All costs are uniform in the separation.

The exact framed arrays after the independent vertex rotations, **before** adding noise, have the true joint adjoint law. Indeed condition on the original configurations. Each change of frame is absorbed into Haar rotations at the vertices. These rotations lift to gauge transformations on the full lattice, using the identity elsewhere. The slabs have disjoint vertex sets and the Wilson law is gauge invariant. This step concerns only the joint law of the records.

For each fixed array of noise increments lift them to quaternions within $C a$ of the identity and apply them by left multiplication on the corresponding links of the original configuration. The reference Haar law is unchanged. The change of the log Wilson weight is bounded deterministically by $C_k b s^3 a$, since a link affects six plaquettes and replacing a factor in a unit quaternion product changes its scalar part by at most the chord. Thus the changed full law has TV distance at most $\exp(C_k b s^3 a)-1=O_k(b s^{-5})$ from the original. Marginalization, passing to adjoints and averaging the noise preserve the upper bound. We have proved the four-kernel simulation with total error
$$
                       O_k((1+b)^{3/2}s^{-3}).                    \tag{3}
$$
The added noise is only a proof device. The events in (1) use the literal rounded arrays.

## 3. From local traces to the quotient test

Append to each of the four kernels the exact conditional kernel of the central quotient cut given the adjoints of its slab. TV contracts. By [the sign comparison (3)](WILSON_CENTER_RECOVERY.md#4-four-separate-kernels) the resulting law of four quotient cuts has error at most
$$
              e_s=C_k[(1+b)^{3/2}s^{-3}+s^3e^{-bk/2}]=o(1).       \tag{4}
$$
This holds before taking the supremum over readings. On the simulated law, two bounded pair tests have covariance equal to that of their conditional means on the two corresponding pairs of arrays, since the private randomizations are independent. Each mean lies in $[-1,1]$. Integrating the two threshold events over this interval costs at most $4\alpha_s$ in absolute covariance. Moving back to the true law costs $6e_s$. In particular
$$
           \max_l D_l\le4\alpha_s+6e_s.                            \tag{5}
$$
This proves the implication via [the neutral-sector argument](WILSON_QUOTIENT_GAP.md#3-one-neutral-seed-and-the-full-low-energy-rank).

The finite comparison controls the loss incurred in restricting *all* pair decisions to gauge-invariant, locally measured data of bounded path length. Nothing here replaces an event of many loop values by a linear statistic of those values. The Wilson-specific missing estimate is precisely the suppression of the correlations of those collective decisions, or another estimate sufficient for the same thermal seed.
