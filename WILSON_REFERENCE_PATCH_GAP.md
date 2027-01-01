# A dissipation test with the marginal taken on the reference cube itself

28 December 2026 · Conditional mass criterion for review · [Pressure and shell estimate](WILSON_DISCLOSURE_PRESSURE.md) · [Previous ambient test](WILSON_LOCAL_CUBE_CRITERION.md) · [Proof status](WILSON_MASS_GAP_PROGRESS.md)

**The dynamical inequality below is open for the refining Wilson laws.** The point is that the same fixed geometry suffices for the local analytic operations and for the quantitative test. In particular an additive allowance tending to zero on that reference geometry does not need to be multiplied by the volume of the large system. It is important to test the patch with its actual random boundary.

## 1. One choice of parameters

Use the actual periodic $SU(2)$ Wilson cube of physical side $r=272$ or any larger multiple of 16, at the same bare coefficient used on the ambient cubes at each depth. Make the following assumptions.

1. Use the [one-cube posterior inputs](WILSON_DISCLOSURE_PRESSURE.md#1-hypotheses-and-conclusion). Alternatively take the uniform block comparison [there](WILSON_LOCAL_RECTANGLE_COPIES.md#1-the-inequality) with $F(H^4)$ bounded and the area estimate (2) of the pressure note as direct hypotheses.
2. On this reference cube assume the [local repair](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs) for **one copy, one center** at a time. Arbitrary fixed marginal log bounds and an independent passive record are needed. The constants need only be finite uniformly through refinement for each fixed request. The strength of the theorem for a growing list of centers is not used.
3. On the ordinary growing cubes use the ordered limits, divisibility, analytic cell estimate and trimming inputs of [the sign proof](WILSON_INTERIOR_SIGNS.md#1-a-prediction-cost), and the transfer, selected field and reconstruction hypotheses of [the open-box passage](WILSON_THREE_PROBABILITIES.md#1-statement). These hypotheses apply on that same family. A pressure estimate at lengths at least $r$ is supplied by the first option in item 1. Retain any further analytic hypotheses used in the cited results.

For the pressure and removal of the residual, the history estimates in items 1 and 2 are confined to the reference cube. Item 3 retains its own separate history and field assumptions for the passage to selected observables. There is no use of a physical mass in the local arguments.

Take $L=4$, $V=\{0,\ldots,31\}^4$, $B_i$ of maximum radius $3L/4=3$ at $Li$. Locate the window so it is well inside a block of side $r/2$. Let $U$ be the sites in the union of the boxes, with their outgoing links. Adjoin a collar $Z$ carrying the other links in all plaquettes meeting those links. The side needed is at most $32.5L+4/D_N<r/2$ for fine meshes. Let $P_i$ be conditional expectation omitting $B_i$ and $K=\sum_{i\in V}(1-P_i)$. These are ordinary Wilson conditional expectations including the boundary links in their conditioning.

On the **reference cube** with probability $\sigma$, put
$$
 \epsilon_N=\sup_{\substack{|h|\le1\\ h=h(U,Z)}}
       \left\{\tfrac1{16}\langle h,Kh\rangle_\sigma
                                      -\|Kh\|_\sigma^2\right\}.
$$
One sufficient dynamical test and its implication are
$$
 \boxed{\displaystyle
      \epsilon_N\longrightarrow0\quad\Longrightarrow\quad
      m_{\rm selected}\ \ge\ \tfrac14\log(1001/1000)>0.}            \tag{1}
$$
Require the same limit along the common family if the coefficient labels depend on the large volume. The numerical factor $1/16$ is a dissipation coefficient, not the fraction of the variance of every function removed by one update. The test retains arbitrary real bounded functions of the fine patch and its pins. It is not enough to test a finite list of smooth readings.

## 2. Moving a signed inequality without changing its coefficient

Let $\rho$ denote the corresponding restriction on an even ambient cube with side at least $H=rD_N$ in ticks. On both tori the conditional field in $U$ given $Z$ has the same Gibbs kernel by plaquette locality. Likewise the single-box projections use the same kernels. For a given test let
$$
     d_h(Z)=\mathbb E\left[\tfrac1{16}hKh-(Kh)^2\mid Z\right].
$$
This is the same function for the two geometries. Every $P_i$ commutes with multiplication by a function of $Z$. Apply the defining reference inequality to $h\mathbf1_{\{d_h>0\}}$ to get $\mathbb E_\sigma(d_h)_+\le\epsilon_N$. This truncation takes place **after conditional integration**. A one-sided likelihood estimate applied directly to a signed expectation would be invalid.

Since $|Kh|\le2|V|$, use $0\le(d_h)_+\le C_V=2|V|/16$. With the [local block comparison](WILSON_LOCAL_RECTANGLE_COPIES.md#1-the-inequality),
$$
        \mathbb E_\rho d_h\le C_V e^{64 F(H^4)}
                                (\epsilon_N/C_V)^{1/16}.            \tag{2}
$$
Here $F(H^4)$ denotes the log partition above bulk of the four-cube. The constant is uniform in the ambient size. Further exterior variables are permitted by generating them given $Z$ with an independent seed, applying (2) at fixed seed, and integrating. Thus the same coefficient works in the [ambient patch criterion](WILSON_LOCAL_CUBE_CRITERION.md#2-boundary-readings-and-two-updates). In particular the exponent $1/16$ on the error from four spatial and temporal splittings has a different origin from the coefficient $1/16$ in (1).

## 3. From a missing unit cube to any fixed missing cube

Here is the replacement for the [ambient history argument](WILSON_SMALL_BOX_TAIL.md). Let $|G|\le1$ be a reading of the entire fine torus. Suppose the maximum mean square error when omitting any one physical cube of radius $.92$ tends to zero in the ordered limits. For each **fixed** $R$ we claim
$$
                \mathbb E\operatorname{Var}(G\mid U_{Q_R^c})\to0 . \tag{3}
$$
In (3) and below $U_S$ denotes all outgoing links based in $S$.

Otherwise take two fields conditionally independent given the common exterior of $Q_R$. Their squared reading difference has expectation twice the conditional variance averaged over the exterior. Along a violating sequence condition on an absolute difference at least a fixed $c>0$, with probability bounded below. Each individual marginal is dominated by a fixed multiple of the true law.

Use integer physical centers within maximum radius $R+2$ of the origin, with a rounding of the origin by at most one fine step. Process the sixteen parity classes successively, **one center at a time** even within a class. At each center apply just the single-center version of [the collar lift and return](WILSON_LOCAL_PREDICTION_FLOOR.md#2-matching-the-local-data-at-spatial-volume-cost), with block side $r/2$ on all axes. For clarity, if the current marginal bound is $e^m$, discard both tails of the block log likelihood outside $[-b,b]$ on each branch. The cost per branch is at most $e^m(e^{-b}+e^{64F(H^4)-b/16})$. Choose $b$ so the total is below $1/4$. Lift to the reference cube with the exterior uniform as a passive variable. Use the one-center repair with loss below $1/4$, then restore the same exterior via the unchanged collar. The new marginal log bounds are finite uniformly in the limits for fixed $m$, after normalizing the retained mass. Carry the entire past along by disintegration. Each older marginal bound can increase by at most a factor two per later retention. There are only finitely many centers at fixed $R$.

The two fields now agree in the radius-$.60$ core of that center. The operation changes nothing outside its radius-$.92$ cube. Old agreement is inherited inside that cube wherever a $.0005$ neighborhood agreed previously, since the neighborhoods fit in the common embedding. In each class the changed cubes are at distance at least $.16$ apart. Thus at the end of the class old agreement has lost at most $.0005$ in width and every new core agrees. At the end any disagreement must be inside $Q_{R+16(.0005)}$ and outside every core eroded by $16(.0005)$. The nearest center is within $.50$ there. This is impossible.

On each branch, two consecutive fields in this finite path have the same exterior of the affected cube. Subtract the same version of the exterior predictor of $G$ at both ends. The mean squared change is at most four times the maximum current domination factor times the original omission error. These changes all tend to zero even on the final retained law. Summing in $L^2$ contradicts the original separation $c$, since the final fields agree. This proves (3). The constants obtained this way are unsuitable for taking $R$ to infinity jointly with refinement.

## 4. Testing the residual against the physical field

For a fixed local $|f|\le1$ and an even integer $v>0$, put $B=(f-\tau_v f)/2$. The [private signs bound](WILSON_INTERIOR_SIGNS.md#1-a-prediction-cost) gives, for large fixed integer spacing parameter $d$ and $R\ge100d$,
$$
     \overline{\lim}\ \|\mathbb E[B\mid U_{Q_R^c}]\|_2^2
                       \le C(d^{-2}+d^4/R).                       \tag{4}
$$
Indeed take $M\ge c(R/d)^4$ signs with the translated conditional means within $Q_{R/4}$. The common observer outside $Q_{3R/4}$ contains each translated radius-$R$ exterior, and has information about the signs at most $C_r(1+R)^3$ by (2) of [the shell argument](WILSON_DISCLOSURE_PRESSURE.md#1-hypotheses-and-conclusion) and data processing. Apply (2) of the private signs bound. This uses only the fine exterior. First apply (3) to $G$, then (4), sending $R$ to infinity at fixed $d$ and finally $d$ to infinity. It follows that $\overline{\lim}\,|\mathbb E GB|=0$. Stationary weight is allowed. More quantitatively $d$ of order $R^{1/6}$ gives $O(R^{-1/3})$ in (4), and [the weighted estimate](WILSON_INTERIOR_PRESSURE.md#4-a-prediction-bound-without-a-spacing-loss) gives $O(R^{-1})$ for difference order at least five under its stated hypotheses.

Apply [the multiplier calculation](WILSON_BOX_MULTIPLIERS.md#2-application-to-a-local-dissipation-inequality) to (2). Its [rational check](scripts/wilson_cube_threshold_checks.py) has $\Gamma_{32}(\log(1001/1000))<.062463<1/16$. Thus [the first two steps of propagation](WILSON_BOX_PROPAGATION.md#1-the-evolution-on-the-original-field) bound the contribution lost by the local heat evolution to the difference $C_f(kL)-C_f((k+2)L)$ by $C(1001/1000)^{-k}$ in the ordered limit. The remaining bounded reading has summed squared update errors tending to zero. Every $.92$ cube meeting its support lies within a tested box in the last grid layer or earlier, since rounding costs at most $L/2$ and $L/2+.92<3L/4$. More explicitly, the support extends at most $3L/4$ plus one plaquette beyond the active centers, so a center of such a cube rounds to at most one grid step beyond them. Cubes missing the support have zero omission error. Thus (3) and (4) apply to this reading with $v=2L$ at each fixed $k$. The remaining term vanishes.

Use the [positive reflected measure argument](WILSON_ONE_ANGLE.md#3-passing-to-the-mass) with these local correlations in a small open positive-time box to conclude (1). This step keeps the reconstruction assumptions, including bounded approximation and density. The same removal argument works in [the four-cut proof](WILSON_TWO_RESAMPLINGS.md) at spacing at least two, since a $.92$ cube meets at most one cut.

## 5. What is still missing

A lower bound at each fixed volume which deteriorates with that volume does not imply (1). Neither does finite information per patch. What the argument transfers is a **strict numerical inequality for the conditional update dynamics**. An estimate restricted to a mean over favorable pin values, or to preselected low-order loops without a uniform approximation argument, would leave the supremum uncontrolled. No such bound on the stated Wilson family, verification of the reference assumptions, or construction of a nontrivial continuum theory is claimed here.

[Finite controls](scripts/wilson_disclosure_checks.py) · [Record](data/wilson_disclosure_checks.json) · [Selected deductions in Lean](UnifiedTheory/Audit/WilsonDisclosureEstimates.lean) · [Axiom list](scripts/CheckWilsonDisclosureEstimates.lean)

