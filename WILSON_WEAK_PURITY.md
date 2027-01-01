# The weak seam has asymptotically unit purity in growing boxes

25 December 2026 AST · Proof for review · [Conditional gap](WILSON_SEAM_PAIRS.md) · [Boundary Ward estimate](WILSON_BOUNDARY_WARD.md) · [Original box test](WILSON_FINITE_ENTROPY.md#1-statement)

**Update.** The [corrected comparison](WILSON_SWAP_CORRECTION.md) gives an enlarged range by changing variables before Jensen. [Sections 7–8](#7-improvement-from-the-second-ward-estimate) describe the intermediate results. Sections 1–6 give the shorter proof with the original powers.

## 1. Which quantity approaches one

Use four-dimensional $SU(2)$ Wilson theory with the coefficient multiplying the real part of each unit-quaternion plaquette. The spatial periods are $N=4L$, $V=N^3$, the time period is $2L$, $L\ge2$. Weaken the two opposite temporal steps immediately before slices $0,L$ to coefficient $g$, with the rest of the plaquettes at $b\ge1$. Let $T$ be the ordinary positive projected transfer, $T_g$ the transfer on a weakened step with the same spatial half weights. Use probability Haar. Define
$$
       A_g=T^{(L-1)/2}T_g T^{(L-1)/2},\qquad
       P_g=\frac{\operatorname{Tr} A_g^4}{(\operatorname{Tr} A_g^2)^2}.
$$
Thus $P_g$ compares a single period $4L$ containing **four** equally spaced weakened steps with two independent periods $2L$ with two each. $P_0=1$, and $P_b$ is the [one-box quantity](WILSON_FINITE_ENTROPY.md#1-statement) at $n=2L$.

For $0\le g\le g_*=0.7453$ the following estimates hold with absolute positive constants,
$$
 \boxed{\begin{split}
   0\le-\log P_g
     &\le C g^4 V\left[b^{-2}L^{-6}
                         +b^{-3}\log^2(2b)+e^{-cL}\right],\\[2mm]
   \|F_g\|_2
     &\le C g^3\left[\sqrt V+ V b^{-1/2}\log(2b)+bV e^{-cL}\right].
 \end{split}}                                                       \tag{1}
$$
Here $F_g$ is the conditional mean of the centered seam energy including the original factor $b$, given everything off the two families of temporal seam links, in the actual law at $g$. The second bound improves [the earlier volume estimate](WILSON_SEAM_WINDINGS.md#1-corrected-bounds) and keeps the winding error.

In particular $P_g\to1$ uniformly on the entire indicated interval as $L,b\to\infty$ with
$$
                   L=o\big(b/(\log(2b))^{2/3}\big).                  \tag{2}
$$
For $\log b=o(L)$ and $V\le b/\log^2(2b)$ the energy bound is $O(g^3\sqrt V)$. The condition on $\log b$ makes the winding term negligible. It cannot be omitted indiscriminately in view of [the winding lower bound](WILSON_SEAM_WINDINGS.md#4-an-exact-coefficient-and-a-lower-bound-at-arbitrary-b).

The conclusion on purity stops at **fixed weakened strength**. At $b\to\infty$ the original coupling $g=b$ is outside this range. Section 6 gives the remaining sufficient test for the Wilson gap. No claim of a continuum gap follows from (1).

## 2. A local decomposition, including derivatives

On one seam let $U,V'$ denote the two spatial link arrays incident to the step. In this section use $X,Y$ for such arrays. Write
$$
    W_g(X,Y)=\log\int\exp\left(g\sum_{e=(u,v)}
        h_e\right)\prod_u d\sigma(x_u),\qquad
    h_e=x_u\cdot(X_e x_v Y_e^{-1})
$$
with probability area on $S^3$. The static weights do not enter $W_g$. Both $W_g$ and the expectation of each $h_e$ are separately gauge invariant in the two layers by the change of variables in the spins. These facts hold for every subgraph.

For one edge $e$ let $\psi_m(g)$ be its expectation on the graph induced by the spatial cube of radius $m$ about its initial vertex with free outer boundary, $1\le m\le m_0=\lfloor L/2\rfloor$. Let $\psi_0=0$. The full expectation telescopes in increments $\psi_m-\psi_{m-1}$ plus a last difference between the torus and $\psi_{m_0}$. For $0\le g\le g_*$ the increments have absolute value at most $Ce^{-cm}$, and the last difference at most $Ce^{-cL}$.

Here is a proof uniform in **both** background fields. All graphs obtained by edge deletion have a uniform rate-one heat-bath gap by [the two-ball argument](WILSON_SEAM_PAIRS.md#1-the-result), taking zero fields throughout. Thus the covariance of two bounded two-site readings on edges separated by distance $d$ is bounded by $C e^{-cd}$ times the product of their sup norms. Use [the commutator proof](WILSON_ISLAND_SURFACE.md#3-integrating-a-surrounding-region) with initial weighted residual sum at most twice the first norm, distance from its two sites, and second residuals on two sites. The growth rate is unchanged. The graph can be disconnected, and spatial distance lower bounds the graph distance. To detach a cube delete its outgoing edges successively. The effect on the central reading of adding one edge back is the covariance with $e^{g h_f}$ divided by its mean in the smaller graph. The denominator is at least $e^{-g_*}$. Only polynomially many edges at distance at least $m-O(1)$ intervene, giving the asserted exponential bound. The argument needs no assertion about the spin gap at fractional edge strength.

For **any fixed finite derivative order**, the same estimates hold with different constants and possibly smaller exponent, using link directions and ordinary $g$ derivatives. To see this, apply any fixed list of small rotations by independent real parameters at specified links, allowing repetitions. Derivatives of the individual normalized expectations are bounded by a fixed polynomial in the number of links, by repeated differentiation of the finite integral. Normalized moments of products of the differentiated readings or differentiated exponents are bounded by their sup norms, and only sums of bounded edge terms occur. The same crude bound holds for one derivative more. For the difference, approximate a mixed derivative of order $j$ by the $j$-fold rectangular difference quotient at mesh $\eta$. Its absolute value is at most $2^j C e^{-cm}\eta^{-j}$ plus $C(1+m)^A\eta$ by iterated integration of derivatives and the next derivative bound. Use $\eta$ exponentially small with exponent less than $c/(j+1)$. For $g$ choose one-sided differences into the interval, shrinking the mesh by a fixed factor if needed. In the last difference the graph size is polynomial in $L$. This proves the assertion. The same proof applies to the parameters in geodesic coordinates on the closed ball of radius $\pi$ since the exponential map extends smoothly beyond it.

Terms of order less than four in the Taylor expansion of the spin **log integral** at $g=0$ are independent of the two backgrounds, even with distinct edge couplings. Indeed any monomial with at most three edges counting multiplicity has forest support on these graphs. Gauge away every edge on a forest independently in each background. Equivalently differentiate the log integral also with respect to the marked edge coupling to see that the coefficients of each $\psi_m$ below order three are background independent. Thus after subtracting the identity value in the increments and the last difference one can include the factor $g^3$ in all the bounds for the score and its link derivatives by Taylor's formula, using the just-proved estimates with three extra $g$ derivatives. Integrating from zero gives a factor $g^4$ for the log integral. We have proved a sum over edges and local cubes for each of $W_g-W_g(I,I)$ and $\partial_g W_g-\partial_g W_g(I,I)$, with these factors, exponentially decaying derivatives through every fixed order, and a last remainder bounded by the corresponding factor times $CVe^{-cL}$.

## 3. The mixed term in two independent copies

On one seam use $X,Y$ in a first copy and $\widetilde X,\widetilde Y$ in an independent second copy of the same period $2L$ experiment. Let
$$
   D=W_g(X,Y)+W_g(\widetilde X,\widetilde Y)
                   -W_g(X,\widetilde Y)-W_g(\widetilde X,Y).
$$
With expectation in these two original copies,
$$
              P_g=\mathbb E e^{-D},\qquad
                   0\le-\log P_g\le\mathbb E D .                     \tag{3}
$$
Indeed the exponential swaps the two connections on this one step. All static half weights cancel in the ratio. The swapped trace is $\operatorname{Tr} A_g^4$ by joining the two periods, as in [the two-wiring calculation](WILSON_TWO_WIRINGS.md#2-positive-marginal-and-exact-covariance). The upper bound is Jensen's inequality, and $P_g\le1$ follows from the spectrum of $A_g$. In particular no exponential moment upper bound is needed.

Consider one term $f$ on a cube of radius $m$ in §2 for the log integral. Gauge each layer separately on a coordinate tree and let $x,y$ be the shortest imaginary logarithms of its remaining links. These links are the corresponding based loops. For fixed finite $k$ each log has $L^k$ norm at most $C_k(1+m)^A/\sqrt b$ by [the spatial plaquette bound](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor) and a polynomial filling, since shortest length is at most $\pi/2$ times the chord. This is a marginal moment bound in the actual law, so it applies to every pairing of copies. We use the unintegrated law whenever applying the Ward identity.

Global conjugation of **each** layer independently at the root rotates all its imaginary coordinates simultaneously. Therefore $f$ has zero linear derivative in $x$ at $x=0$ for every $y$, since no nonzero vector in the three-dimensional representation is fixed by all rotations. The same holds exchanging the layers. In the Taylor polynomial through degree five all terms with only one layer cancel in $D$, and the only remaining bidegrees are
$$
                          (2,2),\quad(3,2),\quad(2,3).                \tag{4}
$$
The coefficient of each monomial is bounded by $C g^4 e^{-cm}$, and there are polynomially many at fixed order. The sixth-order remainder in the four terms has first absolute moment at most $C g^4 e^{-cm} b^{-3}$, absorbing a polynomial in $m$ in the decay exponent. This follows by Taylor along the radial segment, the uniform derivatives of §2 and Hölder. This argument uses no restriction to a regular event and allows a shortest log chosen arbitrarily at the antipode.

For every monomial $A(X)B(Y)$ its expected contribution to $D$ before the coefficient is
$$
                            2\operatorname{Cov}(A(X),B(Y)).           \tag{5}
$$
This cancellation of the single-sheet contributions is the reason for using the log of the swap ratio.

## 4. Applying the Ward estimate

For $L$ sufficiently large retain only terms with $m\le L/20$ and put $R$ equal to the largest dyadic integer at most $\min(L/100,b^{1/6})$. The omitted part is bounded by $C g^4 V e^{-c L}$. On either sheet the patches required by [the boundary argument](WILSON_BOUNDARY_WARD.md#1-conclusion) then fit inside the respective ordinary slabs, and $\varepsilon_R\le C (L^{-3}+b^{-1/2}\log(2b))$. The cases of bounded $L$ are covered by the exponential term with a larger constant.

In (5) with degrees $(2,2)$ multiply each coordinate by $\sqrt b$. Each scaled quadratic is of the form covered by [the local-loop extension of the Ward estimate](WILSON_BOUNDARY_WARD.md#6-local-loops-and-checks). The two-sided estimate there gives
$$
              |\operatorname{Cov}(A,B)|
                        \le C(1+m)^A b^{-2}\varepsilon_R^2.
$$
Here the exponent on $1+m$ denotes an absolute power and is unrelated to the monomial. For degrees $(3,2)$ and $(2,3)$ apply the divergence decomposition only on the quadratic side. The opposite cubic uses none of its differentiation variables, and its scaled second moment is bounded by a polynomial in $m$. Thus
$$
              |\operatorname{Cov}(A,B)|
                        \le C(1+m)^A b^{-5/2}\varepsilon_R .
$$
This explains why a fourth-order expansion with an absolute fifth-order error would be insufficient. Since $b^{-1/2}\le C\varepsilon_R$, summing the bounds and the sixth-order error proves the first inequality in (1) by (3).

## 5. Fluctuations of the exterior mean energy

Here the single-sheet terms do matter. In the score of one seam use the same local decomposition and write each term identically as a constant, the terms $f(x,0)-f(0,0)$ and $f(0,y)-f(0,0)$, and the remaining mixed difference. The latter has $L^2$ norm at most $C g^3 e^{-cm} b^{-2}$ since it is at least quadratic in each layer by the conjugation argument. For example integrate two derivatives in each radial variable, with factors $|x|^2|y|^2$, and use the eighth moments. Multiplication by $b$ and summation cost at most $C g^3 V/b$ for these mixed terms.

For a single-sheet term $J=b[f(x,0)-f(0,0)]$ use the quadratic Taylor polynomial about zero. Its monomials after scaling are exactly those treated in (2) of [the boundary estimate](WILSON_BOUNDARY_WARD.md#1-conclusion). The third-order remainder after multiplication by $b$ costs $C g^3 e^{-cm}/\sqrt b$ in every fixed $L^k$ and uses only links of this sheet. Consequently $J$ has norm at most $C g^3 e^{-cm}$ and, for each permissible $R$, has the same decomposition as the quadratic with a remainder bound $C g^3 e^{-cm}\varepsilon_R$. Polynomial costs in $m$ have again been absorbed. Its dependence outside the inward patch in that remainder is still exactly [the weak-face term](WILSON_BOUNDARY_WARD.md#5-two-sides-of-the-weak-step).

Consider the sum on one sheet. For terms of radii $m,m'$ with centers at spatial sup distance $d\ge 1000(1+m+m')$ take the largest dyadic $R\le\min(d/100,b^{1/6})$. The patches and their weak faces are spatially disjoint and fit in the period since $d\le 2L$. Each divergence integrates to zero against the other term and also against its remainder. Cauchy–Schwarz on the two remainders then gives
$$
        |\operatorname{Cov}(J,J')|
          \le C g^6 e^{-c(m+m')}
                   \big((1+d)^{-6}+b^{-1}\log^2(2b)\big).            \tag{6}
$$
For smaller $d$ use just the two norms. There are polynomially many such centers in $m+m'$, and $(1+d)^{-6}$ is summable in three dimensions. Thus the variance of the single-sheet sum is bounded by $C g^6(V+V^2 b^{-1}\log^2(2b))$. The four sheets can be combined by the triangle inequality. The mixed terms and the last remainders from §2 now give the second bound of (1) after centering. In the notation of [the winding calculation](WILSON_SEAM_WINDINGS.md#1-corrected-bounds), the quantity is precisely $F_g=b(S-\mathbb E S)$.

There is also a bound independent of the square of the volume after integrating the variance. In that notation,
$$
   \int_0^{g_*}\operatorname{Var}_{\nu_g} S\,dg
         \le C V\left[b^{-1}L^{-3}+b^{-3/2}\log(2b)+e^{-cL}\right]. \tag{7}
$$
Indeed $\frac{d}{dg}\mathbb E_{\nu_g}S=\mathbb E_{\nu_g}\partial_g S+\operatorname{Var}_{\nu_g} S$ for the integrated exterior law. In $\mathbb E S$ replace the local terms by their identity values plus $1/b$ times the Maxwell constants of their scaled quadratic Taylor polynomials, ignoring the last winding difference after its identity value is included. Denote the deterministic expression by $M(g)$. By (2) of the Ward estimate, the third-order Taylor error and the choice of $R$ in §4, the resulting absolute error is bounded by the right side of (7). The identical replacement in $\mathbb E\partial_g S$ gives $M'(g)$ with the same error estimate, using one more $g$ derivative in §2. The constants of the projection and the linear fillings in that replacement are independent of $g$. Integrating cancels $M$ exactly. In the variable $s=g/b$ the corresponding integrated squared norm of $F_g$ is $b$ times the left side of (7).

## 6. What the purity estimate removes from the original gap test

Set $e_g=A_g/\|A_g\|_{\rm HS}$ and $\theta_g=\arccos\|e_g\|_{\rm op}$. This angle is the spherical distance of the normalized operator to the set of unit rank-one orthogonal projections, by taking the top eigenvector. It is Lipschitz with constant one for spherical distance. In particular $\theta_g\le\arccos\sqrt{P_g}$ by summing fourth powers of the singular values. Let $H_i$ be the sum of the $3V$ readings on seam $i$ **without** the coefficient. Differentiating the log of the two-parameter trace as in [the angle calculation](WILSON_SEAM_POISSON.md#2-proof-and-exact-variational-identity) gives
$$
           \|e'_g\|_{\rm HS}^2=\operatorname{Cov}_g(H_0,H_1).
$$
Therefore for $0\le g_0\le g_*$ one has
$$
 \boxed{\displaystyle
      \theta_b\le \arcsin\sqrt{1-P_{g_0}}
                +\int_{g_0}^b
                     \sqrt{\operatorname{Cov}_g(H_0,H_1)}\,dg.}       \tag{8}
$$
The first term tends to zero under (2). This uses distance to **any** rank-one projector and does not require the intervening path from zero to have short length. If the bound in (8) is at most $0.175$ and $L\ge1750$, then $P_b\ge\cos^4(0.175)>0.94$. The [one-box implication](WILSON_FINITE_ENTROPY.md#1-statement) gives $\gamma_b(M)\ge3/(160L)$ for every spatial cube $M\ge4L$ and the corresponding normalized trace estimate.

There is no bound here making the remaining integral small. In particular (2) is a range of boxes for the **weakened** experiment. Ordinary large-$b$ lattice theory can have important long wavelengths even on those boxes. The estimate does not establish the one-box input at $g=b$ or a scaling limit.

## 7. Improvement from the second Ward estimate

A [second integration by parts](WILSON_SECOND_WARD.md) improves the powers in (1). With the same hypotheses, the strengthened version for review is
$$
 \boxed{\begin{split}
   -\log P_g
     &\le C g^4 V\left[b^{-2}L^{-6}\log^2(2L)
                         + b^{-7/2}\log^2(2b)+e^{-cL}\right],\\[1mm]
   \|F_g\|_2
     &\le C g^3\left[\sqrt V+ V b^{-3/4}\log(2b)+bV e^{-cL}\right],\\[1mm]
   \int_0^{g_*}\operatorname{Var}_{\nu_g} S\,dg
     &\le C V\left[b^{-1}L^{-3}\log(2L)
                         + b^{-7/4}\log(2b)+e^{-cL}\right].
 \end{split}}                                                       \tag{9}
$$
Thus the initial angle in (8) now tends to zero for
$$
               L=o\big(b^{7/6}/(\log(2b))^{2/3}\big),\qquad L\to\infty.
$$
The centered exterior mean energy has norm $O(g^3\sqrt V)$ for $V\le b^{3/2}/\log^2(2b)$ and $\log b=o(L)$. This latter range reaches spatial sides of order $\sqrt b/\log^{2/3}(2b)$. It gives a version of the fluctuation estimate sought in [Gemini's Wave 49](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE49_GIBBS_IBP_AND_WEYL_ECOVER.md) for $SU(2)$, with explicit protection against winding. The second estimate in (9) applies without those two size conditions as well.

Here is the deduction. Let $B=\sqrt b$ and take $R$ the largest dyadic integer at most $\min(L/1000,\sqrt B)$. Assume first $L\ge1000$ and truncate the cubes in §2 at radius $R$ for the use of the local identities. The cost $e^{-cR}$ is bounded by $C_M B^{-M}+Ce^{-c'L}$ for each fixed $M$, so it is absorbed in the displayed estimates. Keep the full identity values for the mean estimate. For smaller $L$ use the winding term after enlarging the constants. Put $\eta_R=R^{-3}\log(2R)$.

For the swap, expand through degree **six**. In the following table the middle column is the order from the two scaled monomials and their covariance, using [the second Ward bounds](WILSON_SECOND_WARD.md#1-improved-bounds). The last column bounds that cost using $R^2\le B$. Polynomial losses in the local radius are absorbed by the exponential coefficients as in §4.

| Bidegrees | Cost | Upper order |
|---|---:|---:|
| $(2,2)$ | $B^{-4}\eta_R^2$ | $B^{-4}\eta_R^2$ |
| $(2,3),(3,2)$ | $B^{-5}\eta_R/R$ | $B^{-4}R^{-6}\log(2R)$ |
| $(3,3)$ | $B^{-6}/R^2$ | $B^{-4}R^{-6}$ |
| $(2,4),(4,2)$ | $B^{-6}\eta_R$ | $B^{-4}R^{-7}\log(2R)$ |
| Remainder | $B^{-7}$ | $B^{-4}R^{-6}$ |

For the fourth row apply only the quadratic estimate, against the bounded-moment scaled fourth-degree monomial. This proves the first line of (9) by (3).

For the energy and integrated variance, expand the single-sheet terms through degree three. After multiplication by $b$, the cubic comes with $1/B$ and therefore its divergence-field sum is $O(R/B)$ and its residual $O(1/(BR))=O(R^{-3})$. The next remainder costs $O(B^{-2})$ and uses the same local sheet. The means, after scaling, are thus given by the Maxwell constants up to $O(\eta_R)$ times the polynomial and exponential factors. The argument with $M'(g)$ in §5 gives the third line of (9).

For two local terms at spatial distance $d$ use instead the largest dyadic $R\le\min(d/1000,\sqrt B)$, with $d\ge4000(1+m+m')$. If either radius is too large for this $R$, the exponential coefficient at that radius already pays any required power of $1/B$. Otherwise the covariance argument of [§7 of the second estimate](WILSON_SECOND_WARD.md#7-the-effective-weak-force) applies to the two decompositions just obtained, since they have bounded vector-field norm sums and errors of order $\eta_R$. This replaces the bracket in (6) by
$$
      C\left((1+d)^{-6}\log^2(2+d)+b^{-3/2}\log^2(2b)\right).
$$
The first term is still summable. For smaller distances the previous direct norm estimate suffices. The mixed terms already cost only $C g^3 V/b$ in the energy norm. Summing proves the middle line. The status of the remaining integral in (8) is unchanged.

## 8. A further gain from summing layers

[The four-direction estimate](WILSON_CURVATURE_AVERAGES.md) and [the re-rooted Ward proof](WILSON_LONG_WARD.md) give the uniform limit $P_g\to1$ for $L\to\infty$ with $L=o(b^{4/3}/\log^{4/3}(2b))$, for the ordinary, neutral and matching traces over the entire interval $0\le g\le0.7453$. The unestimated part of (8) still starts at $g=0.7453$.

