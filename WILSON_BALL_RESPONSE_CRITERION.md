# A ball inside the reference cube and a one-time response test

28 December 2026 · Conditional implication for review · [Bare Wilson calibration](WILSON_BARE_BALL_RESPONSE.md) · [Earlier cube test](WILSON_LINK_INFLUENCE_BUDGET.md) · [Status](WILSON_MASS_GAP_PROGRESS.md)

**The strict inequality on the physical sequence is open.** This test changes the observable used to measure conditional relaxation. Its sufficient threshold coincides with the optimal small-box cost derived under the earlier conditional Wilson estimates. In the older cube test those two numbers differed by more than 12 percent. The units and the two tests differ, so one should compare each cost only with its own threshold.

## 1. Experiment and statement

Use assumptions 1–3 of [the reference proof](WILSON_REFERENCE_PATCH_GAP.md#1-one-choice-of-parameters), with reference physical side $r\ge64$ divisible by 16 as in [the link version](WILSON_REFERENCE_LINK_GAP.md#1-the-local-test). Keep the actual coefficient at each depth, also when it depends on the ambient period. Fix an integer $2\le a\le r/4-1$, let $d$ be ticks per physical unit and $R=ad$. The interior vertices are $\{1,\ldots,2R-1\}^4$. Let $F$ be all links touching them and $Z$ the remaining links in their incident plaquettes. The patch and collar fit within a block of physical side $r/2$.

On the reference cube, $P$ is expectation given the exterior of $F$, $Q_i$ is identity minus conditional expectation omitting link $i$, $V(h)=\|(1-P)h\|^2$ and $E_i(h)=\|Q_i h\|^2$. For a vertex $x$ put
$$
    p(x)=(1-|x|^2)_+,\qquad p_R(x)=p((x-R\mathbf1)/R).
$$
Write $p_i$ for the average of $p_R$ at the two endpoints. Define
$$
  A=R^2\sum_{i\in F}p_i Q_i,\qquad T=R^2\sum_{i\in F} Q_i,\qquad
  C=A+\eta T,\qquad
  D_\eta(h)=\langle h,C(1+C)^{-1}h\rangle,\qquad \eta>0 .
$$
Starting in conditional equilibrium, refresh each link at rate $R^2(p_i+\eta)$ given the others and stop after an independent exponential time of mean one. The pins stay fixed. Then $D_\eta(h)$ is half the expected squared change of $h$. Equivalently it is the minimum over $u$ of
$\|h-u\|^2+\langle u,Cu\rangle$.
In particular $D_0\le D_\eta\le V$. The floor supplies a small amount of ordinary updating over the surrounding cube.

For a finite probability mixture of real $|h(F,Z)|\le1$, take bars after evaluating each quantity separately, keeping the mixture index fixed over a resampling experiment. The following is sufficient for a positive selected mass under the other hypotheses. Use **some fixed** $\eta>0$ and $0<K<\pi^2/3$ with
$$
     \boxed{\displaystyle
       \sup_{\rm mixtures}
        \big\{\bar D_\eta+\eta\bar V-K R^6\max_{i\in F}\bar E_i\big\}
                  \ \longrightarrow\ 0 .}                          \tag{1}
$$
The mesh limit is at each sufficiently large fixed ambient period. For a common fractional margin $\delta=1-3K/\pi^2>0$, the conclusion is
$$
                      m_{\rm selected}\ \ge\ \frac1a
                                          \sqrt{\frac{8\delta}{3}}. \tag{2}
$$
The two appearances of $\eta$ in (1) serve different purposes. The added variance permits removal of a zero-rate atom. The rate floor makes the calibration on a cube possible without assuming convergence of a conditional projection for a curved boundary. Both can be made arbitrarily small **before** taking the mesh limit.

For $\beta=o(R^2)$, with $\beta$ the coefficient of the half trace, the supremum may be restricted to interior-gauge-invariant tests. Indeed on positive deficits $R^6\max_i\bar E_i\le(1+\eta)/K$. The squared cost of gauge averaging in mean is at most $(1+16\beta)|F|\max_i\bar E_i=o(1)$ by [the star estimate](WILSON_LINK_RESOLVENT_COMPARISON.md#5-removing-gauge-charges-from-the-physical-test). The projection commutes with all the operators in (1), and every $E_i$ decreases.

## 2. Moving the test to all translates

By [finite minimax and compactness](WILSON_LINK_INFLUENCE_BUDGET.md#2-exact-duality-and-the-total-budget), (1) is equivalent to common deterministic weights $w_i\ge0$ on $F$ with
$$
     D_\eta(h)+\eta V(h)\le R^2\sum_i w_i E_i(h)+o(1),
                      \qquad \sum_i w_i\le K R^4 .                 \tag{3}
$$
Only linearity under public mixtures is used. Average the weights under signed coordinate permutations of the centered cube. The total per axis is at most $KR^4/4$.

All the operators in (3) are fiberwise given $Z$ on tests of $F,Z$. This includes the resolvent by the exponential-time representation. The positive part of the conditional deficit is at most $1+\eta$, and its expectation is $o(1)$ by applying (3) to the same reading times the indicator of positive deficit. Thus [one-block transport](WILSON_REFERENCE_PATCH_GAP.md#2-moving-a-signed-inequality-without-changing-its-coefficient) gives the same inequality for every translated patch in a larger torus, with one uniform error $\epsilon=o(1)$ at each fixed physical period. Remote exterior dependence is allowed by sampling it given $Z$ with a passive seed. Given the collar, the patch law is identical on both geometries.

## 3. Summing the translated operators

Let $n$ be the ambient site count and $B=R^2\sum_i Q_i$ on the whole lattice. Use $z$ to denote a translate. For $x\ge0$,
$$
        x^2-3x+\frac{4x}{1+x}=\frac{x(x-1)^2}{1+x}\ge0 .
$$
The equality at one is important. Apply the inequality to $A_z$, then use $D_0\le D_\eta$ and (3). As $\sum_z A_z=S B$ for $S=\sum_x p_R(x)$, summation gives
$$
 \sum_z\|A_z h\|^2\ \ge\
       (3S-KR^4)\langle h,Bh\rangle
                    +4\eta\sum_z V_z(h)-4n\epsilon .               \tag{4}
$$
For the reverse estimate the [overlap proof](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms) gives
$$
 \sum_z\|A_z h\|^2
       \le R^4\big[(M+o(1))\|Bh\|^2+
                        (J/8+o(1))\langle h,Bh\rangle\big],         \tag{5}
$$
with $S/R^4\to I$, $I=\int p=\pi^2/6$, $M=\int p^2=\pi^2/12$ and $J=\int|\nabla p|^2=8I$. These integrals are over the unit ball, by radial integration in dimension four.

For clarity, the normalization in (5) uses the **radius** in ticks. The first-difference estimate for $1\le|u|=o(R)$ is
$$
 \frac12\sum_x[p_R(x+u)-p_R(x)]^2
                  =(J/8+o(1))R^2|u|^2.
$$
Inside the sphere use the quadratic formula and symmetry. At the sphere the Lipschitz estimate and the $O(R^3(|u|+1))$ points in its crossing layer give a relative $o(1)$ contribution. For shifts of order $R$ the strict translation loss follows from compact support. This verifies the only profile-dependent regularity needed in the overlap proof. Its algebraic matching of adjacent and opposite sides uses the same endpoint averages. Periods exceed $4R+4$.

For every $c<(2I-K)/M=4\delta$ with $c>0$ and sufficiently fine mesh, (4)–(5) imply
$$
       \|Bh\|^2\ \ge\ c\langle h,Bh\rangle+
           \frac{2\eta}{M R^4}\sum_z V_z(h)-O((n/R^4)\epsilon).     \tag{6}
$$
The error vanishes at each fixed ambient physical period. It is essential to refine before taking large volume.

## 4. Removing the stationary contribution

Apply (6) to $e^{-tB}h$ for fixed $t>0$, dropping the variance sum. The [bounded spectral argument](WILSON_REFERENCE_LINK_GAP.md#3-removing-an-atom-without-assuming-stochastic-memory-loss) excludes limiting stochastic mass in $(0,c)$. To handle zero take $G_t=(1+tB)^{-1}(f-\tau_2 f)/2$ for the bounded positive-time probes used there. Then $\|BG_t\|\le1/t$. By (6),
$$
           R^{-4}\sum_z V_z(G_t)
                   \le (M/(2\eta))(t^{-2}+o(1)).
$$
Each physical cube of radius $.92$ has its outgoing links inside at least $c_a R^4$ patches with $c_a>0$ since $a\ge2$. The omission error for that cube is at most the average of the corresponding $V_z$. It tends to zero uniformly over centers in the ordered limits ending with $t\to\infty$. Apply [the one-center repair and sign argument](WILSON_REFERENCE_PATCH_GAP.md#3-from-a-missing-unit-cube-to-any-fixed-missing-cube) and [the wave and physical transfer argument](WILSON_REFERENCE_LINK_GAP.md#4-physical-decay) with $R=ad$ to get $\sqrt{2c/3}/a$. Let $c\uparrow4\delta$.

The [bare result](WILSON_BARE_BALL_RESPONSE.md) gives the critical infimum $\pi^2/3$ for a different range of box sizes. A strict saving at one physical radius would suffice here. No such saving is shown, and a zero margin gives no positive mass.

## 5. A version with no update floor

The strict quantitative test can instead use only $\bar D_0$ on the left of (1), if the following separate qualitative test is available. For each fixed $\zeta>0$ allow an arbitrary finite $C_\zeta$, common across the required large periods, and ask on the reference cube for
$$
       V(h)\le C_\zeta\langle h,Th\rangle+\zeta+o(1)
                                   \qquad (|h|\le1).                \tag{7}
$$
There is no prescribed dependence on $\zeta$. This variant separates the price of excluding arbitrarily slow modes from the strict gain needed for the open interval. It is another conditional implication, with (7) also unproved at physical length.

Indeed repeat §§2–3 with $\eta=0$, so the open interval estimate still holds with the same $c$. For (7), condition on the collar and restrict to the positive deficit as in §2. It is bounded by one with reference mean at most $\zeta+o(1)$. The [block likelihood comparison](WILSON_LOCAL_RECTANGLE_COPIES.md#1-the-inequality) thus gives an ambient error at most $C(\zeta+o(1))^{1/16}$, with $C$ independent of $C_\zeta$. At every translate $T_z\preceq B$, so for the resolvent reading $G_t$ of §4 the bound on the omission error is now
$$
      C_\zeta/(4t)+C(\zeta+o(1))^{1/16},
$$
by $x/(1+tx)^2\le1/(4t)$. Send $t$ to infinity after the ordered limits, then let $\zeta$ decrease to zero. The same repair and transfer argument proves (2). On the [nested bare cubes](WILSON_BARE_BALL_PAIRS.md#4-consequences-for-local-tests) the zero-floor single-ball statistic itself still requires at least $\pi^2/3$.
