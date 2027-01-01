# Realizing the response correlation on nested bare Wilson cubes

28 December 2026 · Proof for review · [Pair condition](WILSON_BALL_PAIR_RIGIDITY.md) · [One-ball result](WILSON_BARE_BALL_RESPONSE.md) · [Form limit](WILSON_WEIGHTED_MODE_LIMIT.md)

## 1. A family of slow readings

The negative correlation in the [rigidity calculation](WILSON_BALL_PAIR_RIGIDITY.md#1-the-shape-of-the-obstruction) occurs on the growing bare Wilson cubes, assuming the preceding conditional estimates. This statement uses exact single-link updates with the quadratic ball profile and no positive update floor. It does not assume convergence of conditional expectations off a ball.

Take an integer $N$ large, fixed during the mesh limit. Use an outer cube with $2NR-1$ interior sites on each axis and $F$ its touching links, and test cubes with $2R-1$ interior sites per side. Require
$$
  b=\sqrt\beta\le 2R-1,\qquad 2NR-1\le b^{1+1/2000},\qquad
                         \min\text{ period}>400(2NR-1).
$$
These ranges are nonempty eventually for each fixed $N$. We first take $b\to\infty$ and then $N\to\infty$. In particular the conclusion about necessary costs applies on inner size sequences with growing room above them in the bare window, and to estimates asserted uniformly over that window.

Write $T=(NR)^2\sum_{i\in F} Q_i$. Choose one fixed normalized lowest conditional mode $f_b$ on the outer cube and take the actual real bounded reading
$$
                  h=e^{-T}\tanh(f_b),\qquad |h|\le1 .
$$
The heat and the mode are for the outer free links with the actual exterior held fixed. The reading is invariant at the outer interior vertices. In particular ordinary interior gauge invariance holds for it on every contained test cube.

For the moment truncate all operators to the outer free links, using $Q_i=0$ for links outside $F$. Take $B=R^2\sum_{i\in F}Q_i=T/N^2$ and the translated $A_z,Z_z,D_z$ of the pair proof with these truncated sums. Let $W=S\langle h,Bh\rangle$ as there. Write $\sum^{\rm in}$ for centers with the test cube contained in the outer cube, or such that **both** are contained for the pair sum. Then
$$
 \boxed{\begin{aligned}
  W^{-1}\sum_z^{\rm in} D_z(h)&\longrightarrow\tfrac12,\\
  W^{-1}\mathbb E_u\sum_z^{\rm in}
                 \langle Z_z h,Z_{z+u} h\rangle&\longrightarrow r(t).
 \end{aligned}}                                                    \tag{1}
$$
Here $t\ne0$ is any fixed displacement in radius units and $u$ the rounded, signed-permuted displacement in ticks. Convergence means the mesh upper limits of the absolute errors tend to zero with $N$. On the displayed centers no operator has actually been truncated.

## 2. The boundary energy is small

Let $g=\tanh(G_1)$ for the corresponding unit Gaussian mode and $L$ the unweighted Gaussian generator on the side-two cube with Hermite rates $r_\alpha/6$. Then $h$ is approximable in squared norm by finite Hermite realizations of $f=e^{-L}g$. Moreover,
$$
       \langle h,Th\rangle\longrightarrow c_1=\mathcal Q_1(f)>0,
           \qquad \|Th\|^2\longrightarrow c_2=\|Lf\|^2<\infty .
$$
For detail apply [the continuous multiplier comparison (1)](WILSON_LINK_RATE_SCALING.md#1-what-can-be-compared-through-refinement) on the outer cube, with the deterministic rescaling $(NR/(2NR-1))^2\to1/4$. For the two scalar limits use the bounded continuous multipliers $x e^{-2x}$ and $x^2 e^{-2x}$, and for the reading use $e^{-x}$. These comparisons on bounded inputs permit replacement of the resampling generator by one sixth of the scaled diffusion. For the diffusion first approximate $\tanh$ in Gaussian $L^2$ by a finite Hermite sum, using conditional convergence and fixed-order moments to transfer the approximation. Each realized Hermite concentrates at its prescribed diffusion rate by [the spectral projection proof](WILSON_CONDITIONAL_RATE_QUANTIZATION.md#3-returning-the-projections). The limits follow by boundedness of the multipliers. Positivity follows already from the nonzero linear Hermite coefficient. Both constants are independent of $N$.

For $0\le w\le1$ fixed Lipschitz in the outer coordinates, [the weighted lower bound](WILSON_WEIGHTED_MODE_LIMIT.md#1-statement) applies to both $w$ and $1-w$. Since the total energy converges, the two energies converge to $\mathcal Q_w(f)$ and $\mathcal Q_{1-w}(f)$ respectively. The limiting reading depends only on the first Gaussian coordinate, so the spatial energy density is a finite constant times $|\Phi_1|^2$, bounded on the whole cube. Take $w$ equal to one within distance $C_t/N$ of the boundary and zero beyond $2C_t/N$, interpolating linearly. The result is
$$
      \limsup_{b\to\infty}
        \frac{\sum_{i\text{ in boundary strip}}E_i(h)}
                       {\sum_{i\in F} E_i(h)}=O_t(1/N)
$$
for any fixed strip width in units of $R$. Increase $C_t$ to include endpoints.

## 3. Saturation and the signed correlation

The localization upper estimates are unchanged by setting the exterior $Q_i$ to zero. Indeed they use the squared projection identity, positivity on commuting pairs, the geometric overlaps and a sum of directional squares. Every one of these steps remains valid. In particular $q=\|Bh\|^2/\langle h,Bh\rangle$ tends to $c_2/(c_1N^2)$ at fixed $N$. The inequality $X\ge3W-4D$ of the pair argument together with $X/W\le1+q/2+o(1)$ gives
$$
                         D/W\ge\tfrac12-q/8-o(1).
$$

For an upper bound on the interior sum use [the estimate (3)](WILSON_BARE_BALL_RESPONSE.md#2-upper-bound-for-the-infimum). Decreasing the update floor to zero and dropping the added variance only decreases its left side. For any fixed $\epsilon>0$ the result on summing is
$$
     \sum_z^{\rm in}D_z(h)
        \le W/2+\epsilon(2R)(2R-1)^3\langle h,Bh\rangle
                            +O_N(R^4)o_\epsilon(1).
$$
Indeed each link meets at most $(2R)(2R-1)^3$ translated cubes, and arbitrary exterior dependence is allowed. At fixed $N$, $W/R^4\to I c_1/N^2>0$. Thus the last error disappears on dividing by $W$ before taking the large-$N$ limit. The middle term costs at most $(16/I+o(1))\epsilon$.

Every noncontained center contributing to $D$ uses only outer links in a boundary strip of width $O(R)$. Since $D_z\le\langle h,A_z h\rangle$ and each link has summed weight $S$, all such contributions together cost at most $O(1/N)$ relative to $W$ in the mesh upper limit. Likewise for pairs with a noncontained member use width $O_t(R)$ for **both** centers, bound $\|Z_z h\|^2$ by $\langle h,A_z h\rangle$, and use Cauchy–Schwarz. After taking the mesh limit, then decreasing $\epsilon$ and increasing $N$, we have $D/W\to1/2$. Now apply [the rigidity estimate (1)](WILSON_BALL_PAIR_RIGIDITY.md#1-the-shape-of-the-obstruction) to get (1) here. Equivalently apply that estimate along any diagonal sequence approximating the iterated upper errors. Its scalar inequalities have no error depending on the volume.

## 4. Consequences for local tests

Consider the [pair test (4)](WILSON_BALL_PAIR_RIGIDITY.md#3-a-two-ball-sufficient-condition-at-physical-length) in this bare window with a proposed coefficient $K$ in place of $K_*$. If valid uniformly, finite minimax gives common weights of total at most $K R^6$ in front of the single-link energies. This inference uses only finite mixtures and permits restricting to interior-invariant tests. Use the actual law at the outer volume. Arbitrary further exterior information in the reading is allowed by conditioning on the collar and introducing a public seed, as in [the collar argument](WILSON_BARE_BALL_RESPONSE.md#3-a-witness-for-the-reverse-inequality). Average over the orbit of the pair and sum the translated inequalities **only for contained pairs**. The sum of their coefficients at any one link is at most $K R^6/4$ by nonnegativity and symmetry, and the summed errors are negligible relative to $W$ for each fixed $N$.

Discard the nonnegative variance and use (1). The omitted single-ball terms in the two-center average have vanishing relative size by the same strip estimate. Thus necessarily
$$
          \frac K{4I}\ \ge\ \frac12-\frac{\tau}4 r(t),
        \qquad
          K\ \ge\ \frac{\pi^2}3\left(1-\frac{\tau}2 r(t)\right).
$$
For $\tau=3/200$ and $t=(1,1,0,0)$ the multiplier exceeds $1.000228$, strictly above the proposed $1.0001$. Hence the paired physical test also requires a change beyond the bare regime. With $\tau=0$ the argument proves a single-ball lower bound $K\ge\pi^2/3$ even without the variance term and with precisely zero floor. This latter version had no compactness from a positive floor.

All these limits are taken with the Wilson coefficient tending to infinity but the cube sizes within the specified polynomial window. They do not describe the spatial response at a fixed nonzero physical radius.
