# A local response on 25 regions at fixed physical sizes

29 December 2026 · Quantitative reduction for review · [Geometry and operator](WILSON_CELL_RESAMPLING.md) · [Physical implication](WILSON_CELL_PROPAGATION.md) · [Controls](WILSON_CELL_CALIBRATION.md)

These tests use whole-region updates. They involve no mesh factor in a stochastic time. The local inequalities for the Wilson trajectory through refinement are **open**.

## 1. Exit times

Use the lattice and projections of [the cover](WILSON_CELL_RESAMPLING.md#1-a-cover). Let $D=\{i\in\Lambda:|i|^2\le2n\}$ for a fixed integer $n\ge1$, and let $p$ be the expected number of steps until exit from $D$ of the walk with uniform increments on the 24 roots. Use zero outside $D$, and let $W$ denote one step. Then $(1-W)p=1$ on $D$. Set
$$
         S=\sum_i p(i),\qquad M=\sum_i p(i)^2,\qquad C_*=M-S>0.
$$
The autocorrelation has value $C_*$ on every root by symmetry and multiplication of the equation by $p$. The length-two values agree by [the additional symmetry](WILSON_CELL_RESAMPLING.md#4-profile-symmetry). All exit means are finite by a uniform positive chance to leave in a fixed number of steps from this finite ball.

To see that no other nonzero displacement has larger autocorrelation, reflect across $x\cdot r=k$, with a root $r$ and an integer $k\ge0$. The reflection $\sigma x=x+(k-x\cdot r)r$ preserves $\Lambda$. We have $p(x)\ge p(\sigma x)$ on $x\cdot r\le k$. Indeed this order is preserved for nonnegative functions by multiplication by $\mathbf1_D$ and by the lazy walk $(1+W)/2$. In the latter assertion pair each site with its reflection. For two points in the near half the transition probability to the other point is at least that to its image, since the kernel is nonincreasing in distance and the shortest nonzero length is $\sqrt2$. Iterating with killing gives the order for the lazy exit time $2p$. Killing may be included at each endpoint of each step.

If $v$ is nonzero and longer than a root, choose a root $r$ with $v\cdot r\ge2$ using the two largest absolute coordinates. Set $k=v\cdot r-1$. This reflection exchanges $v$ and $v-r$. Pair points across the plane in the correlation of $p$ with its translate. Both $0$ and $v-r$ are on the near side and the translated profile has the same order there since the plane in its own coordinates has level one. Hence $C(v)\le C(v-r)$. Iterate with strictly decreasing length until reaching a root. Thus [the squared-action inequality](WILSON_CELL_RESAMPLING.md#3-the-sum-of-squared-local-actions) applies with $a_0=S$.

For $n=1$ the two weights at zero and a root solve $p_0=1+p_1$, $24p_1=24+p_0+8p_1$. This gives
$$
          (p_0,p_1)=(8/3,5/3),\qquad
          S=128/3,\quad M=664/9,\quad C_*=280/9.                    \tag{1}
$$
More generally $S$ is the optimal $ (\sum f)^2/\langle f,(1-W)f\rangle$ among profiles supported in $D$, by Cauchy–Schwarz with the Dirichlet form. At large $R=\sqrt{2n}$ we have $S\sim\pi^2 R^6/24$. Indeed $|X_t|^2-2t$ is a martingale, and exit occurs between radii $R$ and $R+\sqrt2$. Thus $p(x)=(R^2-|x|^2)/2+O(R+1)$ inside. Integrate with site density $1/2$.

## 2. A fixed test and two alternatives

Let $\mathcal B_D$ be the balls neighboring any $i\in D$. Take $U$ to comprise the links in those balls and the $A_i$ for $i\in D$, and $Z$ the other links in plaquettes meeting $U$. No further ball meets $U$ or $Z$. Permit all real $|h|\le1$ of $U,Z$ **ignoring the balls**. Integrate out the ball variables when evaluating $T_i$, as in the [finite definition](WILSON_CELL_RESAMPLING.md#2-an-operator-on-the-remaining-variables). Define
$$
 \begin{aligned}
  A&=\sum_{i\in D}p(i) T_i,\qquad E_i=\|Q_i h\|^2,\\
  V&=\mathbb E\operatorname{Var}(h\mid Z),\\
  J&=\langle h,A(1+A)^{-1}h\rangle,\\
  L&=2\langle h,Ah\rangle-\|Ah\|^2 .
 \end{aligned}
$$
These are local quantities in ordinary equilibrium with the actual pins. For $J$, run independent clocks of rates $p(i)$ and stop at an independent mean-one exponential time. At $i$ draw the balls conditional on the remaining field, update the original region $A_i$ given its exterior, then keep just the variables off the balls. Half the mean squared change is $J$. We have $J\le V$ and $L\le V$ by spectral calculus since $A$ annihilates functions of $Z$. The last quantity can be signed.

Take finite public mixtures of tests. A bar averages the computed costs, holding the public choice fixed in each experiment. At each fixed sufficiently large physical period and through refinement require **one** row below with a common $K>0$ and
$$
       \sup_{\rm mixtures}\{\overline{Y}-K\max_{i\in D}\bar E_i\}
                                                   \longrightarrow0. \tag{2}
$$
The precise geometry including allowed offsets is given in §3. Each alternative yields the indicated positive stochastic coefficient $c$.

| $Y$ | Strict bound on $K$ | $c$ |
|---|---:|---:|
| $V$ | $S$ | $(S^2/K-S)/C_*$ |
| $J$ | $S/2$ | $(2S-4K)/C_*$ |
| $L$ | $S$ | $(S-K)/C_*$ |

In particular, for the 25 regions, $J$ has threshold $64/3$. An ordinary localized inequality $\|Ah\|^2\ge (1+\delta)\langle h,Ah\rangle-o(1)$ for $0<\delta<1$ suffices by the last row with $K=(1-\delta)S$. None of these tests is verified by checking only a prescribed family of smooth readings.

## 3. Fixed sizes and passage to translated inequalities

Use the original fine periodic Wilson cubes with $d$ ticks per physical unit and growing physical side $P$, refining first at each fixed $P$. For definiteness the unit of §1 in physical lengths is
$$
        a_P=P/(2\lfloor P/(2a)\rfloor),\qquad a=64
$$
or any larger fixed $a$. Thus the center grid fits the torus. This choice need not be an integer in lattice ticks. Use one reference cube of physical side $r>8a(\sqrt{2n}+4)$ divisible by 16, at the ambient bare coupling. The patch and its collar fit inside a block of side $r/2$ for large $P$ and fine meshes. Allow offsets modulo one fine step in all coordinates **inside the public mixtures** of (2), always using the same relative labels $i$. At each mesh there are only finitely many induced choices of link sets.

Use inputs 1–3 of [the reference argument](WILSON_REFERENCE_PATCH_GAP.md#1-one-choice-of-parameters) on this same family. Only the bounded block comparison of input 1 is needed here, while passage to the physical field will also use the other inputs. By finite minimax, (2) gives numbers $w_i\ge0,\ \sum w_i\le K$ common across offsets and tests, satisfying
$$
                      Y\le\sum_{i\in D}w_i E_i+o(1).                \tag{3}
$$
Indeed minimize the affine deficit over that simplex after any finite mixture. The minimum is the expression inside (2). For a finite list of readings duality gives a common choice with the stated allowance, and compactness handles the entire list.

The conditional deficit given $Z$ has positive part at most one. Multiplying the reading by the indicator of positive conditional deficit is allowed, since $Z$ misses the balls and all local operators commute with its indicators. This shows the expectation of the positive part is $o(1)$. For $V$ this uses the usual conditional variance, for $J$ the fiberwise resolvent, and for $L$ the corresponding conditional quadratic form. The Gibbs kernel given $Z$ is identical in the reference and ambient settings. By the [block comparison](WILSON_REFERENCE_PATCH_GAP.md#2-moving-a-signed-inequality-without-changing-its-coefficient) the positive part still has expectation $o(1)$ in the ambient cube, with at most a bounded factor times the sixteenth root of the original allowance. Other exterior variables can be drawn given $Z$ using an independent seed. Freeze the seed during the experiment. An ambient reading in $\mathcal H$ can be chosen independent of all the balls as a function of its arguments. For $V$ in the ambient inequality omit the patch $U$ given the **entire** exterior. For the other costs the local operators on the ambient reading at fixed exterior give precisely the formulas of §2 by (2) in [the cover proof](WILSON_CELL_RESAMPLING.md#2-an-operator-on-the-remaining-variables). This proves (3) for all translated patches, with common weights on their translated labels.

Alternatively impose (3) directly on the ambient laws. This avoids the reference transfer at this step.

## 4. Global stochastic spectrum

Write $E=\langle h,Hh\rangle$ for any $h\in\mathcal H$ bounded by one. With $A_z^p$ as in the cover proof, set $X=\sum_z\|A_z^p h\|^2$. Summing (3) and using translation of the labels gives
$$
      \sum_z Y_z\le K E+o(1),\qquad \sum_z\langle h,A_z^p h\rangle= S E,
      \qquad X\le C_* \|Hh\|^2+S E .                              \tag{4}
$$
The number of translates is fixed at fixed $P$ throughout refinement. For $V$, the range of each local action is orthogonal to the conditional predictor given the exterior of its patch. In fact it suffices that $h$ and the predictor ignore all balls, which follows from independence of nonneighboring balls given the remaining variables and the collar. Equivalently the predictor is a function only of the **remaining** exterior variables. Completing the square gives $X\ge 2b S E-b^2\sum_z V_z$ with $b=S/K$. For $J$ use
$$
                 x^2-3x+4x/(1+x)=x(x-1)^2/(1+x)\ge0
$$
on each local operator, obtaining $X\ge3S E-4\sum_z J_z$. For $L$ use its definition. Thus all three rows give
$$
           \boxed{\displaystyle \|Hh\|^2\ \ge\ c E-o(1).}           \tag{5}
$$
The expectation, operator and reading in (5) may all vary with the mesh. A direct ambient version with error zero would give a spectral gap on the remaining variables by scaling and density. Indeed zero energy makes a reading independent of each $A_i$ and of the balls, hence constant by the cover and equivalence to product Haar at fixed mesh.

With an additive error, a separate zero-mode argument is essential. The [physical implication](WILSON_CELL_PROPAGATION.md) supplies it under additional assumptions.

[Checks](scripts/wilson_cell_response_checks.py) · [Record](data/wilson_cell_response_checks.json) · [Lean](UnifiedTheory/Audit/WilsonCellResponseBounds.lean) · [Axiom queries](scripts/CheckWilsonCellResponseBounds.lean)

