# A common observable at the two ends of a Wilson step

31 December 2026 (New York) · Conditional proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Four copies](WILSON_REPLICA_MOMENTS.md) · [Pair stability](WILSON_REPLICA_BALANCE.md) · [Upper endpoint](WILSON_INTERIOR_CONTINUATION.md) · [Checks](scripts/check_wilson_balanced_weak_step.py) · [Record](data/wilson_balanced_weak_step.json) · [Lean](UnifiedTheory/Audit/WilsonBalancedWeakStep.lean)

## 1. A weak step seen by full slices

Use the periodic $SU(2)$ Wilson law, time $N$, spatial sides $2N$, $S=(2N)^3$, $128\mid N$, with **three** varied temporal directions and all electric sectors. Use the [replica inputs](WILSON_REPLICA_MOMENTS.md#1-statement-and-inputs), in particular the signed source estimate with $\gamma=0$, quantitative opposite-slab comparison S1 on the actual reference, and the ordinary and diagonal transfer, strip and short central pressure bounds. Use the fixed-width insertion bounds on the auxiliary $N^4$ cube [as in the line estimate](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop). Hold the physical reference fixed through refinement. The even reference side is $N\le n_0\le C_{\rm ref}N$ and the bare coefficient $b\asymp\log N$ is that of the reference in every comparison. All constants can depend on the reference.

Write $Q$ for the ordinary transfer in Perron units, $z(t)=\operatorname{Tr} Q^t$ and $\mu=\mu_N$ for its time-$N$ slice law with density $\omega(x)=Q^N(x,x)/z(N)$ relative to slice Haar $dx$. In particular $z(N/4)=O(1)$. Let $B_g$ be the single marked step at $g$ and $\pi_g^\nu$ the pair balanced to marginal $\nu$ by separate positive multipliers. Use the bounded test discrepancy
$$
 d_g^\nu=\sup_{|f|,|l|\le1}\left|
    \int f(x)l(y)\,d(\pi_g^\nu-\nu^{\otimes2})(x,y)\right|.
$$
For any exponent $0<\beta<1/20$ for which the replica operator estimate holds through $N^\beta$, set
$$
        u_N=2N^{-3/8+\beta/4}.
$$
For fixed $C$ and all $\nu\le C\mu$ with positive continuous density relative to $\mu$ we obtain
$$
 \boxed{\displaystyle
   \sup_{0\le g\le u_N,\ \nu} d_g^\nu=o(1),\quad
   \sup_{0\le g\le u_N}D_k(g)=o(1),\quad
   \sup_{0\le g\le u_N}F(g)=o(1).}                                 \tag{1}
$$
Here $D_k$ is the [slice mixture contrast](WILSON_SLICE_MIXTURES.md) for $k\ge2$, and $F$ is the [opposite-cut observable](WILSON_INTERIOR_CONTINUATION.md#1-the-pair-and-the-test) with marginal $\mu$. The first two replica rows give $u_N=2N^{-119/320}$ and $2N^{-1481/4000}$. The [extended rows](WILSON_REPLICA_EXTENSION.md) at $\beta=.0285,.032$ give $2N^{-2943/8000}$ and $2N^{-.367}$ respectively. At $.032$ the two powers in the error $hT$ below are $-9/200$ and $-319/500$. Each improves by a power of $N$ on the earlier [weak interval](WILSON_SLICE_COVARIANCE.md), with stronger inputs. Each still shrinks to zero.

## 2. A line estimate for the degree-eight terms

Write $P_x$ for a translate of any one of finitely many fixed real gauge-invariant spatial polynomials in the quaternion coordinates, supported within eight ticks of a spatial root. Repeated link slots are permitted. On the **ordinary** time-$N$ torus extend a single cut to the whole random field, and write
$$
    U_{P,x}=R^{-1}\sum_{j=0}^{R-1}P_{x+jBe_t},\qquad
       B=32,\qquad R=\lfloor N/1024\rfloor .
$$
Here $e_t$ is the time direction, and $x$ runs over the spatial roots at time zero. We need a deterministic center $c_P$ such that
$$
   \Pr\left\{\sum_x |U_{P,x}-c_P|^2>S N^{-7/8}\right\}=o(1).        \tag{2}
$$

First work on the auxiliary cube $N^4$ and one grid coset of spacing $B$, with $n=N/B$ divisible by four. Write $M$ for the random mean on that coset. At each nonzero grid frequency $p$ the unitary transform satisfies
$$
     \mathbb E|\widehat P(p)|^2
               \le C/\max_i|\sin(p_i/2)|^2.                        \tag{3}
$$
Here are the details of the extension of [the nonconstant mode proof](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop). Every mark and its reflection fit with free padding in a width-$32$ row. Its row kernel is bounded in absolute value by a fixed constant times the unmarked kernel. The same single-clock and two-diagonal estimates for the correlation of either reflection parity give an absolute sum $O(1)$ for the sixteenth difference at stride two. In fact at distance $r$ from the half-period grid, eight differences along a clock at distance $\ge r/2$ give $O((1+r)^{-8})$ after allowing for the fixed padding. The central pressure input bounds the strip factors. A stride-$32$ difference is a sum of sixteen translates of the stride-two difference. Restrict the sixteenth difference to the grid. Its absolute sum bounds the spectral density at angle $\pi/2$ or $\pi$ up to a constant. For an axis maximizing the sine, the even row comparison bounds the spectrum by twice its $\pi/2$ value divided by that squared sine. The odd row comparison uses its $\pi$ value. Combining the two parities proves (3). Only bounded support and the reflection parities enter these estimates.

Let $A_j$ average $P$ on a spatial grid box with $\lfloor n/16\rfloor$ sites per side at grid time $j$. The line multiplier has squared sum $n/R=O(1)$. At each temporal frequency the sum of (3) over nonzero spatial triples is $O(n^3)$ by shells, and the spatial zero triple costs $O(n^2)$ over nonzero temporal frequencies. For $A_j$ the spatial multiplier has squared sum $O(1)$, and at fixed spatial frequency the sum of (3) over time, omitting the total zero mode, is $O(n^2)$. The time-zero frequency when present costs at most $O(n^2)$ on its own. Translation invariance and Parseval therefore give
$$
      \mathbb E|U_{P,x}-M|^2=O(N^{-1}),\qquad
      \mathbb E|A_j-M|^2=O(N^{-2}).
$$

In particular the difference of the two box averages at times $0,N/4$ in ticks is $O_{\Pr}(N^{-1})$. By [strip comparison and the median argument](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) this passes to the reference and implies $A_0-c_P=O_{\Pr}(N^{-1})$ there for a median $c_P$. To see why, failure of tightness would give a threshold separating probabilities bounded away from zero, with probability of a threshold mismatch at lag $N/4$ tending to zero by averaging the threshold across a growing interval in scaled units. Concavity of the mismatch bounds its value at $n_0/2$ by $2C_{\rm ref}$ times its value at $N/4$. This contradicts S1 applied at a sufficiently large fixed parameter to the two opposite events. The same median works for all translations by invariance. Transfer the single-box estimate back to the auxiliary cube. Thus $M-c_P=O_{\Pr}(N^{-1})$ on each coset.

For each spatial box of side $N/16$, average $|U_{P,x}-c_P|^2$ over its roots. The part from $U_{P,x}-M$ is $O_{\Pr}(N^{-1})$ by Markov's inequality and the part from the grid means is $O_{\Pr}(N^{-2})$ since there are only finitely many cosets. The event with this average above $N^{-7/8}$ involves only a short box, including the time window. Transfer **that event** to the ordinary test torus by strip comparison, then tile its spatial layer by $32^3$ boxes. This proves (2) simultaneously for our fixed list. The random mean itself was used only on the auxiliary cube.

## 3. A transverse estimate with repeated links

For a polynomial $P$ in $L$ distinct link variables use dimension $D=4L$ and Euclidean Laplacian $\Delta$. Put $r=(b+2)/b$, $\tau=1/(b+2)$ and
$$
 \widehat P(v)=r^{D/2}e^{L/r}e^{-|v|^2}
          \left[e^{-\tau\Delta/2}\{P(r\,\cdot)\}\right]\!(v).
$$
In this section the hat denotes a function of noisy links. The differential series terminates and its coefficients stay bounded for $b\ge1$, so the extension and its first derivatives are bounded uniformly. If $X$ consists of unit slots and $\eta\sim\mathcal N(0,I_D/b)$ then
$$
                \mathbb E_\eta\widehat P(X+\eta)=P(X).
$$
Indeed multiplying the Gaussian density by $e^{-|v|^2}$ gives the Gaussian of mean $X/r$ and variance $\tau I_D$ times $r^{-D/2}e^{-|X|^2/r}$. The prefactor cancels since $|X|^2=L$. Integrating the polynomial applies $e^{\tau\Delta/2}$ at $X/r$, by finite Taylor expansion and Gaussian moments.

The squared Lipschitz constant for a linear combination over translates is at most $C\sum_x d_x^2$ for coefficients $d_x$, by bounded overlap of the supports. Use this extension in the [midpoint argument and cyclic trace bound](WILSON_TRANSVERSE_FACE_BOUND.md#2-an-unbiased-function-of-the-other-cut). The two sign choices use only unbiasedness and the Lipschitz bound. The original readings are gauge invariant as required to compress the transfer. Telescoping the differences from time zero to the times in $U$ uses at most $BR$ consecutive steps, each carrying an array of coefficients of absolute value at most $|d_x|$. We get on the ordinary full field
$$
     \log\mathbb E\exp\sum_x d_x(P_x-U_{P,x})
                         \le C(N/b)\sum_x d_x^2                    \tag{4}
$$
for every real coefficient array.

## 4. Interaction error after balancing

Choose a continuous acceptance $a$ on the ordinary full field between $N^{-10}$ and $1$. Take it to be $1$ when the largest sum in (2) is at most the displayed threshold, $N^{-10}$ above twice the threshold, and interpolate linearly in between. Set $G(X)=\mathbb E[a\mid X]$ for the marked cut. Compactness and the strictly positive continuous finite-field density give continuity, and $\mu(1-G)=o(1)$ by (2).

For any $\rho\le2CG\mu$ as in [pair stability](WILSON_REPLICA_BALANCE.md#1-a-stability-statement-for-prescribed-marginals), extend its cuts by the ordinary conditional field weighted by $a/G$. The lifted law is dominated by $2Ca$ times the ordinary full law. Lift each side of a coupling $\alpha$ independently given the cuts. Its mutual information stays $I=D(\alpha\Vert\rho^{\otimes2})$ by cancellation of the two conditional densities. We can take $I<\infty$.

Use $H_P=P-U_P$ for this paragraph. On the lift,
$$
  \sum_x\mathbb E|U_{P,x}-c_P|^2\le C S N^{-7/8},\qquad
  \sum_x\mathbb E|\mathbb E[H_{P,x}\mid\text{other field}]|^2
                      \le C(N/b)(1+I).
$$
The first bound uses the acceptance rule and boundedness on the exceptional part. For the second, the log moment bound (4) for the lifted marginal costs at most an extra $\log(2C)$. Apply the entropy inequality to the conditional law given the other field, then optimize the linear coefficients and take expectation. The expected conditional entropy is $I$.

For two shapes $P,L$, split the covariance into the three pairs $(H_P,L)$, $(U_P,H_L)$ and $(U_P,U_L)$. In the first two, condition the $H$ on the opposite field and sum by Cauchy–Schwarz, using boundedness of the other factor. In the third, subtract deterministic centers and use the two variance bounds. The original cuts thus satisfy
$$
 \left|\sum_x\operatorname{Cov}_\alpha(P_x(X),L_x(Y))\right|
       \le C\left(\sqrt{SN/b}\sqrt{1+I}+S N^{-7/8}\right)
       \le C N^{17/8}\sqrt{1+I}.                                   \tag{5}
$$

For the Wilson step the [convergent local expansion](WILSON_SLICE_COVARIANCE.md#3-what-the-wilson-step-contributes) through degree eight has uniform error $O(Sg^{10})$ at small $g$. After removing constants and single-cut terms the degree-four contribution is exactly
$$
     t Z_{12},\qquad t=g^4\sqrt S/64,\qquad
     Z_{12}=S^{-1/2}\sum_f(W_f(X)-w)(W_f(Y)-w).
$$
The degree-six and degree-eight terms are fixed finite linear combinations of sums over roots of products $P_x(X)L_x(Y)$. Indeed connected supports have at most eight edges, and independent gauge averaging in each cut preserves the coefficients and gives this polynomial form even for repeated links. Difference of expectations between $\alpha$ and $\rho^{\otimes2}$ gives exactly the covariances in (5).

For $T=N^\beta$ and $g\le u_N$ one has $t\le (\sqrt8/4)T$. Thus $K=e^{tZ_{12}}/\mathbb E e^{tZ_{12}}$ is positive in operator order with $\|K-\Pi\|_{\rm op}=o(1)$ by the replica estimate. Also $\log\int K^2\,d\mu^{\otimes2}\le C T^2$. Condition on the first cut in the numerator, using the source estimate with coefficients bounded by $4t/\sqrt S$, and use Jensen in the denominator since $\mathbb E Z_{12}\ge0$. This does not require a replica estimate at $2t$.

The remainder in the logarithm now satisfies hypothesis (2) of the pair stability proof with
$$
  h=C\left((g^6+g^8)N^{17/8}+Sg^{10}\right),\qquad
  hT=O\left(N^{-1/8+5\beta/2}+N^{-3/4+7\beta/2}\right)=o(1).
$$
This proves the first assertion of (1). The [four-edge comparison](WILSON_REPLICA_BALANCE.md#4-from-a-pair-to-the-wilson-rings) proves the second because $\mu_{kN}\le z(N)\mu$ by the diagonal spectral sum. In particular $48N^3\int_0^g(\widetilde M_1-\widetilde M_k)\,ds=o(1)$ uniformly there, evaluating the two means at $s$.

## 5. Testing the ordinary opposite cuts

Let $m=N/2$, $v=\sqrt{\omega}$ and use the kernels on $L^2(\mu)$
$$
       H(x,y)=\frac{Q^m(x,y)}{\sqrt{z(N)}v(x)v(y)},\qquad
       J(x,y)=\frac{Q^N(x,y)}{z(N)v(x)v(y)} .
$$
Then $J$ is the kernel of the operator square of $H$, and $J(x,x)=1$. Put $p_i=q_i^N/z(N)$ for the positive eigenvalues of $Q$, with $h_i$ corresponding real orthonormal eigenfunctions in Haar measure. Then $\phi_i=h_i/v$ are orthonormal for $\mu$ and
$$
       H=\sum_i\sqrt{p_i}\,\phi_i\otimes\phi_i,\quad
       J=\sum_i p_i\,\phi_i\otimes\phi_i,\quad
       \sum_i p_i|\phi_i(x)|^2=1 .
$$
Write $P_g$ for the Markov operator of $\pi_g^\mu$ and $\Pi$ for projection onto constants. Then $a_i=\langle\phi_i,(P_g-\Pi)\phi_i\rangle$ belongs to $[0,1]$ by positivity and contraction. The final diagonal identity shows that $\sqrt{p_i}\phi_i$ is a bounded test of absolute value at most one, so $p_i a_i\le d_g^\mu$. In particular the unboundedness of individual eigenfunctions in a mesh sequence does not cost a new hypothesis.

For a reading $A$ write $F_A(g)=\int A\,d(\pi_g^\mu-\mu^{\otimes2})$, so $F=F_H$. Termwise integration is justified by $\sum_i\sqrt{p_i}<\infty$ and the prescribed marginals. With $d=d_g^\mu$,
$$
 \begin{aligned}
     0\le F(g)&=\sum_i\sqrt{p_i}\,a_i
                      \le d^{1/4}\sum_i p_i^{1/4}
                      \le d^{1/4}z(N/4),\\
     0\le F_J(g)&=\sum_i p_i a_i\le d^{3/4}z(N/4).                 \tag{6}
 \end{aligned}
$$
For the first line use $\sqrt{p_i}a_i=p_i^{1/4}(p_i a_i)^{1/4}a_i^{3/4}$ and for the second use $p_i a_i=p_i^{1/4}(p_i a_i)^{3/4}a_i^{1/4}$. This finishes (1).

## 6. A version using only signs

Each row $H(x,\cdot)$ is a unit vector and the inner product of two rows is $J(x,y)\in[0,1]$. Consider a centered Gaussian linear observation of the rows with identity covariance on their span, and read just its sign $\sigma(x)$. Equivalently use the series with independent standard real normals and coefficients $\sqrt{p_i}\phi_i(x)$. The sum exists in mean square on the product of the auxiliary probability space and $\mu$, giving a measurable version. At fixed endpoints the sign correlation is
$$
        A(x,y)=\mathbb E_\sigma[\sigma(x)\sigma(y)]
                        =\frac2\pi\arcsin J(x,y).
$$
Indeed, in the plane of the two vectors the probability of unlike signs is their angle divided by $\pi$. This calculation only needs almost every pair, since all the finite-mesh endpoint laws are absolutely continuous. Thus $0\le F_A(g)\le d_g^\mu$, and $0\le A\le J$ by convexity of arcsine. Also $1-A\le\sqrt{1-J}$ by the chord bound for sine between zero and $\pi/4$.

Take $g_+=b-y$ with $0\le y\le c_* b\sqrt{\log N/S}$ under the [stronger upper-end estimate](WILSON_INTERIOR_CONTINUATION.md#7-stronger-endpoint-estimate-by-changing-the-spatial-half-weights). For example take $y=b(\log N)^{1/4}/\sqrt S$. That proof gives $\mathbb E_{\pi_{g_+}^\mu}(1-J)=O(N^{-1/8})$. Hence
$$
    F_A(g_+)\ge 1-O(N^{-1/16})-\int J\,d\mu^{\otimes2}
      \ge \frac{U_N}{1+U_N}-O(N^{-1/16}),\qquad U_N=z(N)-1,         \tag{7}
$$
since the subtracted integral is $\langle v,Q^Nv\rangle/z(N)\le1/z(N)$. At $y=0$ one can instead use the ordinary one-step entropy comparison in §§3–4 of the same note. Equation (7) holds also with $J$ in place of $A$.

By differentiating the balancing equations [as in (11)](WILSON_INTERIOR_CONTINUATION.md#5-the-remaining-signed-change-of-one-balanced-pair), for $L=A,J,H$ one has the exact signed change
$$
 \mathcal I_L=F_L(g_+)-F_L(u_N)
    =\int_{u_N}^{g_+}\mathbb E_{\Pi_g}
      \big[L(X,Y)\{V-u_g(X)-u_g(Y)\}\big]\,dg .                    \tag{8}
$$
Here $\Pi_g$ restores the temporal links of the step at $g$, $V$ sums its centered temporal half-traces and $(I+P_g)u_g=\mathbb E_{\Pi_g}[V\mid X]$. For $A$ this is twice the decrease in the probability that the two signs differ, averaged over the common Gaussian observation.

The following are **open** sufficient upper limits on (8). Any one of the first three columns suffices by itself.

| $\limsup \mathcal I_A$ at most | $\limsup \mathcal I_J$ at most | $\limsup \mathcal I_H$ at most | Eventual $U_N$ at most | Gap at sides $\ge4N$ |
|---|---|---|---|---|
| $.09362$ | $.09362$ | $.30598$ | $.10330$ | $.02726/N$ |
| $.08874$ | $.08874$ | $.29789$ | $.097382$ | $.41542/N$ |

Indeed the first two entries are strictly below $u/(1+u)$ for the indicated trace allowance $u$. For $H$ use the [upper endpoint formula](WILSON_INTERIOR_CONTINUATION.md#1-the-pair-and-the-test) with allowance strictly below $\sqrt{u/(1+u)}$. The last column uses the [two-time finite implications](WILSON_JOINT_SHIFT_MOMENTS.md#1-four-finite-implications) for $N\ge8192$. The [continuum audit](WILSON_CONTINUUM_AUDIT.md) records the further assumptions and order of limits required to turn successful tests into a selected mass. No uniform control of (8) through the middle follows from the two endpoints.

## 7. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_balanced_weak_step.py | diff -u data/wilson_balanced_weak_step.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_balanced_weak_step.py --lean
~~~

The first replay checks exact rational powers and threshold comparisons, 324 coefficients of the Gaussian inversion on monomials and 336 finite positive-matrix settings including 168 with a rare marginal. The larger exponents use the rational replay. The Lean rate comparisons here go through $\beta=.019$. The matrices test (6), the sign formula bounds and the corresponding endpoint inequality with its actual error. They use floating point. The second replay checks 563 named deductions in 39 Lean files, including 13 in the companion file. It checks finite algebra and inequalities only. The estimates on Wilson integrals, uniformity and limits above are mathematical arguments for review.
