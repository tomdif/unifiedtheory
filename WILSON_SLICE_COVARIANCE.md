# How much of a weak Wilson step cancels at fixed slice marginals?

31 December 2026 (New York) · Conditional proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Slice mixtures](WILSON_SLICE_MIXTURES.md) · [Thresholds](WILSON_JOINT_SHIFT_MOMENTS.md) · [Balanced weak step](WILSON_BALANCED_WEAK_STEP.md) · [Checks](scripts/check_wilson_slice_covariance.py) · [Record](data/wilson_slice_covariance.json) · [Lean](UnifiedTheory/Audit/WilsonSliceCovariance.lean)

## 1. A longer initial interval

Use the [slice mixture experiment](WILSON_SLICE_MIXTURES.md#1-an-exact-test-with-an-entropy-bound-throughout-the-interval) with **all three temporal orientations varied** on every $N/2$-th step. Use the same coefficient $b\asymp\log N$ on the ordinary $SU(2)$ Wilson rings of time lengths $N,kN$ and spatial side $2N$, $S=(2N)^3$. Take fixed $k\ge2$, $32\mid N$ and denote the optimized contrast by $D_k(g)$. All mesh limits are at a fixed reference index. The following are sufficient ranges, uniform over $0\le g\le u_N$,
$$
 \boxed{\displaystyle
  0\le D_k(g)=48N^3\int_0^g(\widetilde M_1-\widetilde M_k)\,ds
                         =o(1).}                                   \tag{1}
$$

| Inputs in addition to the finite Wilson transfer and local estimates | Range of $u_N$ |
|---|---|
| None | $o(b^{1/2}N^{-3/4})$ |
| Signed plaquette sources | $o(b^{1/3}N^{-1/2})$ |
| Loop concentration inputs | $o(b^{3/8}N^{-1/2})$ |
| Both | $o(b^{1/4}N^{-3/8})$ |

The two inputs are the following.

* **Signed plaquette sources.** For all real weights on the spatial plaquettes in one ordinary slice, use $\log\mathbb E\exp(\sum c_f(W_f-w))\le C+C\sum c_f^2$ with a common center $w$, on each ordinary ring. This follows from the [arbitrary source bound and strip comparisons](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size) under their reference curvature and short pressure assumptions. A fixed $k$ is covered by the same strip comparison. The estimate passes to any mixture of these two ordinary slice laws.
* **Loop concentration inputs.** Use [hypotheses 1–3 of the spatial loop calculation](WILSON_LOOP_CONCENTRATION.md#1-result-and-inputs) including the marked moment bounds, the short pressure input and the qualitative fixed-period event condition on the reference. They are used for the unit squares and the three simple six-link shapes, with time as an absent axis. Section 5 spells out the line estimate and the use of tightness. No quantitative rate on the probability of an exceptional spatial mean is required.

For example with both inputs one can delete the whole interval through $N^{-3/8}$, or through $b^{1/4}N^{-3/8}/\log(2+b)$. Equation (1) controls signed integrals. The laws are the optimizing mixtures, which agree with the ordinary laws at $b$. For these laws no upper cutoff at $b$ is used.

## 2. Splitting at the ordinary edges

Retain the notation of the [pair argument](WILSON_SLICE_MIXTURES.md#3-keeping-the-information-between-two-pairs). Write $A=Q^{N/2-1}$ and $B=B_g$ for the ordinary and marked kernels. In this note $f(P)$ is the expected log weight of the four cuts $B,A,B,A$ minus the relative entropy of their law $P$ to product Haar. Denote by $L_k(g,\nu)$ the optimized log integral per period for $k$ periods with common marginal $\nu$. Let $P$ be a symmetric short law with single marginal $\nu$, and $\sigma,\eta$ its pair laws on $A,B$ respectively. All short laws used below have the symmetries of the two-colored cycle.

Split the four cuts into their two **ordinary** pairs. Write $I$ for the mutual information between these pairs. On the $k$-period ring use a trial product of $2k$ independent ordinary pairs of law $\sigma$. This is admissible, since each endpoint has law $\nu$. Every marked edge now connects independent samples. The ordinary edge weights cancel, and the relative entropy saving per period is exactly $I$. Thus
$$
   f(P)-L_k(g,\nu)\le
            2(\mathbb E_\eta-\mathbb E_{\nu\otimes\nu})\log B-I .    \tag{2}
$$
In particular the only part of $\log B$ that contributes is the interaction between the two slices. For the maximizing short law, $D_k(g)\le f(P)-L_k(g,\nu)$ since we can use its marginal on the long ring. For other short laws (2) will be applied inside a decomposition of that maximizer.

## 3. What the Wilson step contributes

With fixed adjacent spatial fields $X,Y$, integrate the temporal links of one marked step. Up to constants and terms on a single slice, $\log B$ is the logarithm of the spin integral $C_g(X,Y)$ of the [weak-step expansion](WILSON_SEAM_ENDPOINTS.md#3-the-first-field-dependent-term-with-all-three-directions-varied). On the bipartite spatial graph it is even. By the [common disk and connected support proof](WILSON_SEAM_WINDINGS.md#31-a-common-disk), truncating after degree eight costs $O(Sg^{10})$ uniformly at $0\le g\le1/1024$. At each degree $j\le8$ only connected supports with at most $j$ edges occur, with bounded coefficients and boundedly many terms per root.

Here are details on their dependence on the fields.

1. In the formal series with a separate variable on each edge, every contributing multigraph has even degree at each vertex. Changing the sign of a single spin proves this for the integral and its log. Disconnected supports drop out of the log. A forest in the distinct-edge support is field independent by gauging a tree separately on each slice.
2. At degree four the nonconstant part is $64^{-1}\sum_f W_f(X)W_f(Y)$, with one copy of each unit square. At degree six a nonforest has a unique simple cycle of length four or six. Indeed the edges of odd multiplicity form an even subgraph. If empty, at most three distinct edges occur. Otherwise they form a single square or six-cycle, since the girth is four and there are at most six traversals. In the square case at most one doubled edge is left. It cannot add a chord to a square of the cubic lattice. At least one edge of the cycle occurs exactly once. The argument applies on the cover since the spatial period exceeds eight.
3. Gauge every other distinct edge to identity on both slices. The coefficient is linear in the remaining link of each slice separately, since that edge occurred once even in the products forming the logarithm. Independent conjugations on the two slices leave it invariant. On quaternions the only conjugation invariant linear forms are multiples of the real part. Thus each degree-six term is a scalar times $W_C(X)W_C(Y)$ for the indicated cycle $C$.
4. At degree eight multiple cycles are possible. Each coefficient is a fixed finite sum of products $F(X)G(Y)$ of bounded local invariant polynomials. Expand in the two sets of link variables and average each factor separately over vertex frames. For either factor the first derivative in every remaining link at identity vanishes by conjugation after tree gauging. The [short holonomy estimate](WILSON_SEAM_WINDINGS.md#32-terms-below-the-spatial-period) gives $|F-F(\mathbf1)|\le C\sum_{f\ {\rm nearby}}(1-W_f)$, and likewise for $G$.

Let $\nu_0$ be the optimizing short marginal, a mixture of the two ordinary single-slice laws. The [one-tick moment bound](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor) gives $\mathbb E(1-W_f)^2\le C/b^2$ under either law, thus also under any $\nu\le 2\nu_0$ as measures. The same bound holds for the fixed short loops by filling with boundedly many faces. Cauchy–Schwarz now bounds the degree-eight contribution to (2) by $CSg^8/b^2$, for **every** coupling with these marginals. In fact one can subtract the two flat values separately in a covariance.

For a fixed rooted oriented shape $F$ of length four or six define
$$
   K_F(\eta)=\left|\sum_x
       \operatorname{Cov}_\eta(F_x(X),F_x(Y))\right| .
$$
Only finitely many shapes and orientations enter. For either length $K_F\le CS/b^2$ by the same moment argument. Using these bounds in (2) proves
$$
    D_k(g)\le C(Sg^4/b^2+Sg^{10})
$$
without any pressure assumption. This proves the first row of §1.

## 4. Using the plaquette source estimate

Suppose $P$ has marginal $\nu\le2\nu_0$. By data processing, $I(X;Y)\le I$ for the two endpoints of a marked edge. The source bound continues to hold for $\nu$ with an additive $\log 2$. Apply it to the posterior law of $Y$ given $X$ and choose coefficients proportional to the posterior mean shifts. The entropy variational inequality gives
$$
           \sum_f\mathbb E(\mathbb E[W_f(Y)\mid X]-w)^2\le C(1+I).
$$
Since the other factor can be centered at its own mean, Cauchy–Schwarz and the local moments yield for each square orientation
$$
                 K_F(\eta)\le C\sqrt S\,b^{-1}\sqrt{1+I}.           \tag{3}
$$
For the second row of §1 take $P$ to be the original short optimizer and estimate all degree-six terms directly by $CS/b^2$. This gives
$$
     D_k(g)\le Cg^4\sqrt S\,b^{-1}\sqrt{1+I}
                   +C(Sg^6/b^2+Sg^{10})-I .
$$
At $g=o(b^{1/3}N^{-1/2})$ all coefficients outside $\sqrt{1+I}$ and $-I$ tend to zero. Using $\sqrt{1+I}\le1+I$ proves the claim, regardless of the size of $I$.

## 5. Marking typical time averages in an auxiliary field

Assume the loop concentration inputs of §1. For a spatial cut distributed as $\nu_0$, draw an auxiliary ordinary field by disintegrating the same mixture of ordinary $N$ and $kN$ rings given that cut. In the auxiliary field put
$$
  R=\lfloor N/256\rfloor,\qquad
  U_x=R^{-1}\sum_{l=0}^{R-1}F_{x+8l e_t},\qquad H_x=F_x-U_x .
$$
Here $x$ is on the specified cut and $e_t$ is the time direction. For each fixed shape choose its deterministic center $c_F$ from the reference calculation. With probability tending to one, simultaneously for all the required shapes,
$$
          \sum_{x\ {\rm on\ cut}}|U_x-c_F|^2
                     \le T_N=\frac{S b^{1/4}}{N b^2}.              \tag{4}
$$
The probability refers to the ordinary mixture and is uniform in its mixing weight.

Here is the justification for using a line whose length is proportional to $N$. On the auxiliary $N^4$ cube the [line bound (8)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop) with the [marked improvement (3)](WILSON_LOOP_CONCENTRATION.md#2-a-spatial-average-moves-little-in-time) gives $\mathbb E|U_x-M_F|^2\le C/(b^2N)$, where $M_F$ is the full translation mean. In that proof the nonconstant Fourier modes, contact terms and comparisons of residue classes all have the same $b^{-2}$ factor. The [spatial concentration argument and tiling](WILSON_LOOP_CONCENTRATION.md#4-replacing-the-three-random-centers) give $M_F-c_F=O_{\Pr}(1/(bN))$. These arguments apply to a square as well. It has smaller support, a time direction absent from its word, and the necessary centered mark estimate is exactly the face estimate. The increment calculation and the threshold event argument only use those properties and the fixed-period event hypothesis.

Tile the desired slice by the fixed number of boxes of side $N/16$. In one such box apply Markov's inequality to the sum about $M_F$ on the cube, and tightness to the term from $M_F-c_F$. This proves the analogue of (4) on that box with its own number of roots in place of $S$. The event about **$c_F$** has support of width less than $N/2$ in every direction, including the time line of length at most $N/32$. The [strip comparison for events](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) transfers a vanishing failure probability to each rectangle. Take the union over boxes and shapes. This proves (4) without integrating a tail bound for the random full mean.

There is also an exponential estimate on the part removed by time averaging. By the [transverse difference bound](WILSON_TRANSVERSE_FACE_BOUND.md#1-finite-result), including its [extension to six distinct edges](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop),
$$
     \log\mathbb E\exp\left(\sum_x c_x H_x\right)
                      \le C (N/b)\sum_x c_x^2.                     \tag{5}
$$
Indeed telescope in unit time differences. For each spatial root there are at most $8R$ coefficients of magnitude at most $|c_x|$, because the average is over a line from a *single* starting time. The estimate holds on both ordinary laws and therefore their mixture.

### A split that keeps the entropy cost of discarded events

Start with the actual short optimizer $P_0$ on the four cuts. Append an auxiliary field to each cut independently conditional on those cuts. At each cut accept with a continuous probability equal to $1-N^{-10}$ if every sum in (4) is at most $T_N$ and $N^{-10}$ if any sum is at least $2T_N$. Interpolate linearly in the maximum normalized sum. Use independent coins. Call all four acceptances together success, of probability $1-\delta$, and write $P_+,P_-$ for the conditional **cut** laws. By (4), $\delta=o(1)$ uniformly in $g$. These laws preserve the cycle symmetries. Their common marginals satisfy
$$
     (1-\delta)\nu_++\delta\nu_-=\nu_0,\quad
           \nu_+\le2\nu_0,\qquad \delta\nu_-\le\nu_0
$$
eventually. At a fixed mesh the marginal densities are continuous and strictly positive, since the conditional ordinary integrals are continuous with positive denominators and the acceptance function stays strictly between zero and one.

For $h(\delta)=-\delta\log\delta-(1-\delta)\log(1-\delta)$, entropy of mixing and concavity of the long optimum in the marginal give
$$
 \begin{aligned}
 D_k(g)\le h(\delta)
        &+(1-\delta)[f(P_+)-L_k(g,\nu_+)]\\
        &+\delta[f(P_-)-L_k(g,\nu_-)] .                             \tag{6}
 \end{aligned}
$$
Here $L_k(g,\nu)$ is the fixed-marginal value for **any** continuous positive probability density. The two conditional marginals may fall outside the segment. Mixing long competitors restores exactly $\nu_0$, hence is admissible. This is essential for (6).

We bound the last term without paying an extensive cost for a rare field. Write $a=N/2-1$, $E_i=-\log q_i$, and let $\pi_i$ be the mixture of $p_i(N),p_i(kN)$ with the same weights used for $\nu_0$. The joint measure $\pi_i|h_i(x)|^2\,dx$ on eigenfunction indices and cuts has cut marginal $\nu_0$. Tilt it by $r(x)=d\nu_-/d\nu_0\le1/\delta$ and call the new law $J$. Use the [norm formula (6)](WILSON_SLICE_MIXTURES.md#4-a-pair-inequality-and-the-thermal-entropy). In positive operator order the single $i$ term gives
$$
      \log\|V_u Q^a V_u\|\ge -aE_i+\log\int e^{2u}|h_i|^2\,dx .
$$
Bound the log integral below by its variational value at the conditional $J(dx\mid i)$ and average over the new index law. The mean conditional entropy cost is at most the full relative entropy $D(\nu_-\Vert\nu_0)\le\log(1/\delta)$ by the chain rule. Subtracting $2\int u\,d\nu_-$ and taking the infimum yields
$$
       \Phi_A(\nu_-)\ge-a\,\mathbb E_J E_i-\log(1/\delta).
$$
The pressure assumption gives $\sum_i\pi_i(NE_i)^2=O(1)$ by bounding $x^2e^{-x}$ by $C e^{-x/2}$ and using $z(N/2)$. Since $0\le\delta r\le1$ has prior mean $\delta$, Cauchy–Schwarz gives $\delta a\,\mathbb E_J E_i=O(\sqrt\delta)$. Now the [ordinary edge bound (5)](WILSON_SLICE_MIXTURES.md#3-keeping-the-information-between-two-pairs), applied first to the fixed-marginal optimum above $f(P_-)$, gives
$$
       \delta[f(P_-)-L_k(g,\nu_-)]
            \le\delta Y(2a)+O(\sqrt\delta)+2\delta\log(1/\delta)
            =o(1).                                                \tag{7}
$$
This deals with the failure probability even if it goes to zero arbitrarily slowly.

## 6. Estimating the interaction on success

Use (2) on $P_+$, with $I$ the mutual information between its ordinary pairs. On success write $X^*,Y^*$ for the auxiliary fields attached to one marked pair. Given their own cuts these fields still arise from independent local kernels, now reweighted by the separate acceptances. Thus $I(X^*;Y^*)\le I$. Each auxiliary marginal is dominated by twice its original ordinary mixture. For each shape,
$$
    \sum_x\mathbb E_+|U_x-c_F|^2\le C T_N .
$$
This follows directly from the acceptance rule. The part above $2T_N$ costs at most $CSN^{-10}$ before dividing by the success probability.

The domination gives an additive $\log 2$ in (5). Testing with a posterior given the opposite auxiliary field as for (3) yields
$$
    \sum_x\mathbb E_+\big[\mathbb E_+(H_x(X^*)\mid Y^*)^2\big]
                                     \le C(N/b)(1+I).              \tag{8}
$$
There is a symmetric bound in the other direction. In the covariance split **both** factors,
$$
   \operatorname{Cov}(F(X),F(Y))
     =\operatorname{Cov}(H(X^*),F(Y))
      +\operatorname{Cov}(U(X^*),H(Y^*))
      +\operatorname{Cov}(U(X^*),U(Y^*)).
$$
For the first term condition on $Y^*$ and use (8) with the total variance bound $CS/b^2$ for the original readings. For the second, condition on $X^*$ and use $CT_N\le CS/b^2$ for the averaged readings. The last uses $CT_N$ directly by Cauchy–Schwarz. Summing over roots gives
$$
       K_F(\eta_+)\le C\left(
           \sqrt{SN}\,b^{-3/2}\sqrt{1+I}
                         +\frac{S}{N b^{7/4}}\right).               \tag{9}
$$
Estimating just one averaged factor by its small variance would lose part of the power of $N$ here.

Use (9) for both four and six edges to prove row three of §1. In fact $S=8N^3$ and $u_N^4 N^2/b^{3/2}=o(1)$ there. With both inputs use (3) at degree four and (9) at degree six. The upper bound for the successful bracket in (6) becomes
$$
 \begin{aligned}
   &C\left(g^4 N^{3/2}/b + g^6 N^2/b^{3/2}\right)\sqrt{1+I}-I\\
   &\qquad {}+C\left(g^6 N^2/b^{7/4}
                        +g^8 N^3/b^2+N^3g^{10}\right).             \tag{10}
 \end{aligned}
$$
For $u_N=o(b^{1/4}N^{-3/8})$ every displayed coefficient tends to zero. The degree-six coefficient in the first line is $o(N^{-1/4})$ and the degree-eight term is the square of the degree-four coefficient up to constants. The last term tends to zero by $b\asymp\log N$. Absorb the information as in §4. Equations (6)–(7) now prove (1).

## 7. The remaining Wilson inequality

In any row of §1, the endpoint identity gives
$$
     48N^3\int_{u_N}^b(\widetilde M_1-\widetilde M_4)\,dg
                =Y(N)-Y(4N)/4+o(1).
$$
By the [joint time threshold](WILSON_JOINT_SHIFT_MOMENTS.md#5-certified-propagation-and-thresholds) the following one-sided estimate would suffice,
$$
    \boxed{\displaystyle
       \limsup_{\rm mesh}N^3\int_{u_N}^b
            (\widetilde M_1-\widetilde M_4)\,dg\le
                         \frac{3071}{1500000}.}                    \tag{11}
$$
The factor is $48(3071/1500000)=32(.003071)$. This is the three-direction comparison. At one physical size $N/D_{\rm mesh}\to P_*>0$ on the common coefficients at every sufficiently large fixed reference, and under the sector, sampling and reconstruction hypotheses stated there, (11) would give selected mass at least $.02726/P_*$. The smaller allowance $2903/1500000$ gives $.41542/P_*$. The remaining interval contains every fixed positive coupling eventually. Its required bound and the continuum construction are open.

## 8. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_slice_covariance.py | diff -u data/wilson_slice_covariance.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_slice_covariance.py --lean
~~~

The script enumerates 46,680 closed nearest-neighbor walks of lengths four, six and eight rooted at the origin of the cubic lattice. Every connected even multigraph occurs via an Euler circuit after translation. The script checks the low-order classifications and runs 72 floating-point tests of the entropy split and rare-event estimate on positive matrix models. The Lean file checks thirteen finite steps. The gauge expansion, conditional probability estimates and asymptotic argument are written proofs for review.
