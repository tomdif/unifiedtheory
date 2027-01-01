# A sharp residual for the two Wilson seams and a logarithmic depth construction

24 December 2026 AST · Proof for review · [Earlier shifted test](WILSON_SEAM_POISSON.md) · [Necessary depth for full updates](WILSON_GROWING_SLAB.md) · [One-box implication](WILSON_ONE_BOX_LEAN.md)

## 1. Exact residual

Use the ordinary $SU(2)$ Wilson box with spatial side $4L$, $V=(4L)^3$, temporal period $2L$ and odd $L\ge5$. The Wilson coefficient multiplying the half trace is $b>0$, except on the plaquettes crossing into times $0,L$ where it is $sb$, $0\le s\le1$. Let $H_0,H_1$ be the respective sums of the $3V$ readings including $b$ and omitting $s$. Write $F,G$ for their centered versions, $Y=H_0+H_1$, $X=F+G$ and $C_s=\langle F,G\rangle_s$. All norms, conditional means and heat baths use this same finite law at $s$.

Cut at the spatial slices $h=(L-1)/2$ and $h+L$. Keep both slices of spatial links as common data $\mathcal C$. The two interiors, each containing one seam and all temporal links on its arc, are independent given $\mathcal C$. Reflection $t\mapsto 2h-t$ fixes both cuts pointwise on spatial links and exchanges the arcs, reversing the necessary temporal links. The equality of Wilson weights follows from invariance of the real trace under reversal. Consequently
$$
             \mathbb E[F\mid\mathcal C]=\mathbb E[G\mid\mathcal C]=m,
                     \qquad C_s=\|m\|^2 .
$$
Allow a trial $R_0$ measurable on the first arc including both cuts, with $\mathbb E[R_0\mid\mathcal C]=0$, and similarly $R_1$ on the other arc. Then
$$
 \boxed{\ \|X-R_0-R_1\|^2
       =4 C_s+\|(F-R_0)-(G-R_1)\|^2 .\ }                            \tag{1}
$$
Indeed the cross inner product of the two corrected readings is still $C_s$. The minimum is exactly $4 C_s$, attained at $R_0=F-m,\ R_1=G-m$. This removes a shift in the [Poisson estimate](WILSON_SEAM_POISSON.md#2-proof-and-exact-variational-identity) for a class of trials with a support restriction. It also applies to any symmetric reflection pair of real readings on the two arcs.

For each link write $Q_i=1-E_i$, where $E_i$ integrates just that link conditionally on the others. Any sum $R_0=\sum_{i\ {\rm inside}\ 0} Q_i f_i$ with $f_i$ measurable on its arc including the cuts is admissible, and similarly for $R_1$. Indeed the link conditional uses no other arc, and conditioning again on the cuts kills each term. A single common potential per arc suffices for the exact minimum. The sum of the interior $Q_i$ has kernel the functions of the cuts on that arc and a bounded inverse on their orthogonal complement, by product variance comparison with Haar given the cuts. The positive density ratios are bounded above and below for each fixed finite model uniformly in the cuts and $s$. This gives a measurable choice, also obtainable by integrating the conditional heat semigroup. The comparison constant need not be useful quantitatively.

There is a significant distinction between updating the interior and updating **all** links. In a full update $H=\sum_i Q_i$, a potential depending on the cuts can give additional terms there. For a sum of potentials on the separate interiors **omitting the cuts**, the full $H$ gives admissible trials. A potential depending jointly on both interiors need not give such trials.

## 2. Two finite-volume tolerances

With admissible trials varying measurably in $s$, set $R=R_0+R_1$ and
$$
   I=\mathbb E_1Y-\int_0^1\big(2\langle Y,R\rangle_s-\|R\|_s^2\big)\,ds
       =\int_0^1\|X-R\|_s^2\,ds .                                    \tag{2}
$$
Use square-integrable trials. The equality follows since $\mathbb E_0Y=0$ by Haar, $\partial_s\mathbb E_s Y=\|X\|_s^2$ and $\mathbb E_sR=0$. For sums of $Q_i f_i$ the first pairing uses $\langle Q_i Y,Q_i f_i\rangle_s$. In the quadratic term a pair vanishes if either residual omits the link updated by the other. Thus (2) still has a local implementation for local choices.

Write $\mathcal P_{2L}=Z(4L)/Z(2L)^2$ for the homogeneous model on this spatial torus. By the [transfer angle formula](WILSON_SEAM_POISSON.md#2-proof-and-exact-variational-identity),
$$
 \arccos\big(z_{4L}(2L)^{-1/2}\big)
   \le\int_0^1\sqrt{C_s}\,ds\le\tfrac12\sqrt I,\qquad
       \mathcal P_{2L}\ge\cos^4(\sqrt I/2)\quad(\sqrt I\le\pi).        \tag{3}
$$
Here $z$ is the trace normalized by the top eigenvalue to the same power. There are two useful choices, with gaps in lattice units for all cube sides $M\ge4L$.

| Trial condition | Size | Sufficient purity | Gap at least |
|---|---|---|---|
| $I\le49/400$ | $L\ge1750$ | $0.94$ | $3/(160L)$ |
| $I\le1/15625$ | $L\ge500$ | $(1+e^{-22})/(1+e^{-11})^2$ | $7.99/(2L)$ |

The first row uses the [finite entropy theorem](WILSON_FINITE_ENTROPY.md). In the second, $\cos(1/250)\ge 1-1/125000$ and $e^{11}<60000$ suffice. Use the [formalized one-box implication](WILSON_ONE_BOX_LEAN.md) with $x=11$ and $\beta=b/2$. Arbitrarily large finite trials or an absolute variance bound at fixed $b$ do not give either test on a sequence with $2La$ bounded in physical units.

## 3. Explicit trials with growing support

Assign every link a distance $r$ to the nearest seam. Both incident spatial slices and the crossing temporal links have distance zero. Along the two intervals of $D=L-1$ remaining steps measure distance from the nearer end, using half-integer temporal midpoints. The maximum is $h$. Take $1\le k\le h$ integral, $B=\{i:r_i<k\}$, $O=B^c$, $H_B=\sum_{i\in B} Q_i$, $H_O=H-H_B$. Define
$$
           f_t=\int_0^t e^{-uH_B}Y\,du,\qquad
                A_s(T)=\langle X,e^{-T H} X\rangle_s .
$$
This is a sum of two potentials each using only its seam slab up to and including distance $k$. In fact, updating the interior reads at most the bounding spatial slices. The two interiors are separated even when the bounding slices coincide. Constants are killed by each generator. Thus $H_B f_t$ gives admissible trials, with
$$
    4 C_s\ \le\ \|X-H_B f_t\|^2
              =\langle X,e^{-2tH_B}X\rangle_s .                       \tag{4}
$$
At $k=h$ the right side decreases to $4C_s$ as $t\to\infty$. At smaller $k$ its limit is the squared norm of the conditional mean of $X$ given all links outside $B$. For $k<h$, the **full** update $H f_t$ also gives admissible trials since the two potentials omit the midpoint cuts.

For $d\ge0,\ T>0$, put
$$
 \begin{split}
  q(d,T)&=\exp\big(-d\,\operatorname{arsinh}(d/(3T))
                             +\sqrt{9T^2+d^2}-3T\big),\\
  W&=84 b^2 V,\qquad A(T)=\int_0^1 A_s(T)\,ds .
 \end{split}
$$
The following bounds apply without any scalar gap assumption. Here $I_B,I_H$ use (2) with $H_B f_t,H f_t$, respectively.
$$
 \begin{split}
  \sqrt{I_B}&\le\sqrt{A(2t)+12t^2 q(2k-1,2t) W},\\
  \sqrt{I_H}&\le\sqrt{A(2t)+12t^2 q(2k-1,2t) W}
                     +3t^2 q(k-1,t)\sqrt{12 V W}\qquad(k<h).          \tag{5}
 \end{split}
$$
In particular no gap of an interior with a fixed exterior is required. Only the autocorrelation for the ordinary full updates enters (5).

## 4. Boundary error

For $J=B$ or the full set use $d_J u=(Q_i u)_{i\in J}$ valued in the direct sum of the ranges. Let $P_{ij}$ be the projection onto the intersection of ranges and $(D_J v)_{ij}=P_{ij}(v_i-v_j)$ on unordered pairs with one chosen orientation. As in the [conditional update calculation](WILSON_LOCALIZED_POISSON.md#5-the-same-bound-for-conditional-updates),
$$
 A_J^{(1)}=d_Jd_J^*+D_J^*D_J\ge0,\quad
 A_J^{(1)}d_J=d_J H_J,\qquad
      M_{ij}=(Q_i-P_{ij})|_{\operatorname{ran}Q_j}\quad(i\ne j)
$$
are the operator, its intertwining identity and its off-diagonal blocks. Those blocks have norm at most one and vanish unless $i,j$ share a plaquette. This follows from conditional independence, which gives $Q_i Q_j=P_{ij}$ on the omitted pairs.

For $U_i=e^{\mu r_i}$, $\mu\ge0$, the Hermitian part of $U A_J^{(1)}U^{-1}$ is at least $-\kappa$ with $\kappa=3(\cosh\mu-1)$. Indeed the off-diagonal change has multiplier $\cosh(\mu(r_i-r_j))-1\le(r_i-r_j)^2(\cosh\mu-1)$ by the series and $|r_i-r_j|\le1$. The squared changes sum to at most three per row. A temporal link has twelve changes at most $1/2$, a spatial one at most four changes of $1/2$ and two of one. All other incidences have zero change. Use the symmetric row sum bound. Differentiating the squared norm of the weighted evolution now gives
$$
       \|\mathbf1_{r\ge d} d_J e^{-uH_J} X\|
                        \le e^{-\mu d+\kappa u}\sqrt W .             \tag{6}
$$
The initial vector lives at distance zero. Its squared norm is at most $W$ because $2V$ temporal links each enter six readings and $12V$ spatial links enter one each. A sum of $j$ readings involving a link has conditional variance at most $(jb)^2$.

We must also estimate the **omitted** derivatives $v_i=Q_i e^{-uH_B}X$, $i\in O$. With $v_j$ defined by the same formula in $B$, they satisfy
$$
       v_i'=-\sum_{j\in B}P_{ij} v_i-\sum_{j\in B} M_{ij} v_j,
                           \qquad v_i(0)=0 .
$$
Here $P_{ij}v_j=P_{ij}v_i$ since $P_{ij}Q_i=P_{ij}Q_j=P_{ij}$. The first operator after the minus sign is nonnegative, even on remote pairs. The second acts only from $r\ge k-1$ to the spatial cuts at $r=k$. Each such spatial link has at most three neighbors on each inward side. In the reverse direction a temporal link has at most six cut neighbors, a spatial link at most two. The rectangular block norm is at most six by row and column bounds. Thus (6) and variation of constants give
$$
           \|d_O e^{-uH_B}X\|\le
                   6u e^{-\mu(k-1)+\kappa u}\sqrt W .                \tag{7}
$$
In particular taking $d_O$ does not require differentiating a different Gibbs law.

Differentiate $\langle e^{-uH_B}X,e^{-(T-u)H}X\rangle$ and integrate to obtain
$$
 \langle X,e^{-T H_B}X\rangle-A_s(T)
      =\int_0^T\langle d_O e^{-u H_B}X,d_O e^{-(T-u)H}X\rangle\,du .
$$
Use (7) and (6) with $d=k$. The absolute value is at most $3T^2 e^{-\mu(2k-1)+\kappa T} W$. Optimizing the exponential over $\mu\ge0$ gives $q(2k-1,T)$. This proves the first bound at $T=2t$. For the second, $Q_i f_t$ vanishes on $O$ except for at most $12V$ spatial links. Integrate (7), use $\kappa\ge0$, optimize again and apply Cauchy to the sum over these links. This gives $\|H_O f_t\|\le3t^2 q(k-1,t)\sqrt{12VW}$. The triangle inequality in the joint $s$ and field norm gives (5).

## 5. Consequences for thickness

Suppose the full rate-one heat bath has gap $\gamma>0$ uniformly in $s$ and box size at the chosen $b$. Then $A(2t)\le6bV e^{-2\gamma t}$. In particular choosing
$$
           t=c\log V,\qquad k=1+\lceil K\log V\rceil
$$
makes both squared residuals decay faster than any prescribed inverse power $V^{-a}$ by choosing $c,K$ in order. First take $2\gamma c>1+a$. In both occurrences of $q$ use $\mu=1$ in the unoptimized bound, and take $K>3(\cosh 1-1)c+1+a/2$. The strict inequalities absorb all powers of $\log V$ and eventually $k<h$. This proves **logarithmic depth suffices** at $0<b\le3/4$ by the [unequal-coefficient heat-bath bound](WILSON_UNEQUAL_LINKS.md#1-result). For full updates the [growing-slab obstruction](WILSON_GROWING_SLAB.md) applies to the same potentials, so the allowed depth cannot remain bounded. A separate estimate on $A$ suffices in place of the full gap.

The construction uses all spatial links in its time window. Its depth is a statement about time support. There is no volume-independent numerical cost claim for evaluating these potentials. The uniform full-gap hypothesis is available only in a fixed range here. Proving it uniformly along a continuum trajectory would have very different consequences. Even for the weaker autocorrelation input, success needs a quantitative estimate at the required physical size.

## 6. Finite checks

At $b=3/4$, $L=1751$, $k=865$ and $t=2100$, (5) with $\gamma=0.012$ gives $\sqrt{I_H}<0.00001635$, including an upper bound $0.000002211$ on the omitted-update norm. Thus the second row of §2 is attained by this construction in a range where the independent transfer result is stronger. At $b=2.30$, $L=8193$, $k=4095$, $t=30000$, it would suffice to prove $A(60000)\le0.00006399$. This is a **target** for the Wilson dynamics. A small propagation error alone supplies no such estimate.

The [replay](scripts/wilson_midpoint_trials.py) checks 1,274 choices of slab width and all link incidences up to spatial translation for the listed geometries. It enumerates 94,722 states on eight binary or ternary rings, verifying the midpoint optimizer, separate arc updates and the extra term on the cuts using exact rationals. The [record](data/wilson_midpoint_trials.json) agrees at 192 and 320 bits. The [Lean file](UnifiedTheory/Audit/WilsonMidpoint.lean) and [axiom checks](scripts/CheckWilsonMidpoint.lean) cover 26 algebraic statements here and in the [matching lower bound](WILSON_LOG_DEPTH.md). The measure and semigroup arguments are written proofs for review.

