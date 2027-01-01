# Fixing the individual slice distributions in the Wilson comparison

31 December 2026 (New York) · Proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Ordinary repeated rings](WILSON_REPEATED_STEPS.md) · [Interior bounds](WILSON_INTERIOR_RING_BOUND.md) · [Checks](scripts/check_wilson_fixed_slice_marginals.py) · [Record](data/wilson_fixed_slice_marginals.json) · [Lean](UnifiedTheory/Audit/WilsonFixedSliceMarginals.lean)

The [slice mixture comparison](WILSON_SLICE_MIXTURES.md) removes the full-strength penalty in §4 and improves the interval bound using both marked pairs. Its [weak-step calculation](WILSON_SLICE_COVARIANCE.md) uses the two ordinary pairs instead.

## 1. A sufficient test at the inverse-volume scale

Use the four-dimensional $SU(2)$ Wilson torus with even time length $N\ge4$, spatial side $2N$, $S=(2N)^3$, $m=N/2$, all electric sectors and coefficient $b$ of a plaquette half-trace. The ordinary spatial transfer in Perron units is $Q$, with $z(t)=\operatorname{Tr}Q^t$, $Y(t)=\log z(t)$. Let $\mu$ be the law of **one complete spatial slice on the ordinary short ring**, with density $Q^N(x,x)/z(N)$ relative to probability Haar.

Use the [repeated experiment](WILSON_REPEATED_STEPS.md#1-two-means-at-the-same-coefficient). On time length $kN$ change the temporal plaquettes in $d=2$ or $3$ directions to coefficient $g$ on every $m$-th step. With $d=2$ keep direction one at $b$ throughout. Make one additional change to this law, including for $k=1$.

* Require **each** of the $4k$ spatial cuts immediately before or after the changed steps to have marginal $\mu$. Their joint distribution remains free.
* Among probabilities satisfying this constraint choose the law of least relative entropy to the corresponding modified Wilson law. Equivalently, multiply that Wilson weight by the product of the same positive one-slice function at the $4k$ cuts, chosen to enforce the marginals. The function can depend on $k,g$.

Write $\widehat M_k(g)$ for the mean half-trace on a varied plaquette in this new law, or equivalently the average over the varied slots. No value of the unknown pressure ratio is required in the definition of $\mu$. Only its ordinary probability law is used. Put $a=m-1$ and
$$
                 C_N=2[Y(a)+Y(N-a)-Y(N)].
$$
We prove for every $0\le r\le s\le b$ and $k\ge2$,
$$
 \boxed{\displaystyle
     \left|\int_r^s(\widehat M_1-\widehat M_k)\,dg\right|
                      \le \frac{C_N}{2d S}.}                        \tag{1}
$$
This is a signed estimate on **every subinterval**, including the intermediate regime. It uses ordinary traces only. In particular, under the ordinary short pressure hypothesis $Y(a)=O(1)$, it is $O(N^{-3})$. That hypothesis follows, for example, from the [central pressure input (2)](WILSON_VACUUM_SIZE.md#1-input-and-conclusions) at a side below $a$, by period monotonicity and the lower bound on the spatial vacuum pressure by the bulk pressure. The constant in the order estimate is unspecified.

At full strength this comparison has the direction needed to **upper bound** the original test. Define
$$
   E_k=Y(N)-Y(kN)/k,\qquad
   p_i=q_i^N/z(N),\qquad H_N=-\sum_i p_i\log p_i ,
$$
where the $q_i$ are the eigenvalues of $Q$, with zero terms omitted. For $d=3$,
$$
 \boxed{\displaystyle E_k\le
       48N^3\int_0^b(\widehat M_1-\widehat M_k)\,dg
             \le (1-1/k) H_N .}                                    \tag{2}
$$
For $d=2$ the middle term becomes $32N^3$ times the corresponding integral **plus** a nonnegative error tending to zero faster than any power of $N$ when $b\asymp\log N$. Section 5 gives this error explicitly. Thus at $d=2$ it suffices to establish
$$
 \boxed{\displaystyle \limsup_{\rm mesh}
      N^3\int_0^b[\widehat M_1(g)-\widehat M_4(g)]\,dg
                     \le .002903 .}                                \tag{3}
$$
The remaining issue for this test is a numerical bound on a quantity which, under the short pressure assumption, stays bounded. The new estimate uses **different laws** in the interior from the ones in the earlier unrestricted comparison.

## 2. Constrained free energy and the common multiplier

Use $T_g$ for the ordinary one-step transfer with the indicated temporal couplings on that step, retaining the spatial half weights, and $\lambda$ for the Perron root at $b$. Use the positive coefficient multiplying the half-trace in the exponent, with no coupling-dependent scalar subtraction. Let $A=Q^a$, $B_g=T_g/\lambda$, so $B_b=Q$. The raw weight of the $4k$ cuts, in cyclic order with respect to product slice Haar, is
$$
        W_k(g)=\prod_{j=0}^{2k-1} B_g(x_{2j},x_{2j+1})
                                      A(x_{2j+1},x_{2j+2})
$$
with cyclic indices. These are continuous strictly positive kernels on the compact cut space. They are also positive in operator order by the transfer factorization. For a real continuous function $u$ let $V_u$ multiply by $e^u$. Define
$$
 \mathcal L_k(g)=\inf_u
       \left\{\frac1k\log\operatorname{Tr}(A V_u B_g V_u)^{2k}
                           -4\int u\,d\mu\right\},\qquad
        \mathcal D_k(g)=\mathcal L_1(g)-\mathcal L_k(g).             \tag{4}
$$
The power here is inside the trace. We verify the variational interpretation, in particular the use of the **same function** at all cuts on one ring.

Write $\omega(x)=d\mu/dx$. Pass to reference $\mu^{\otimes 4k}$ and divide each kernel $K(x,y)$ by $\sqrt{\omega(x)\omega(y)}$, denoting the result by $\bar K$. The resulting product $\bar W_k$ is still bounded above and below by positive constants at every fixed mesh. First allow separate continuous $u_i$ at the cuts. The objective, multiplied by $k$, is the log integral of $\bar W_k e^{\sum u_i}$ minus $\sum_i\mu u_i$. It is bounded below by $\min\log\bar W_k$ by Jensen. For a minimizing sequence perform one sweep of coordinate minimizations. For each coordinate use minus the log integral over all other variables with their current multipliers, and add a constant to center the result under $\mu$. This minimizes that coordinate by Jensen. Each replacement has oscillation and modulus of continuity bounded by those of $\log\bar W_k$ in that coordinate, independently of all others. Earlier centered functions are left unchanged through the rest of the sweep. Compactness by Arzelà–Ascoli and continuity of the objective give a minimizer.

Rotation by two vertices and reversal across a $B_g$ edge act transitively on the vertices and preserve the edge kernels. Convexity of log integral in the potentials permits averaging the minimizing potentials over this finite group. This gives a common function. Variation in each coordinate in the original optimization shows its normalized weighted law has all marginals $\mu$. For any admissible joint density $P$ the relative entropy identity now gives
$$
 k\mathcal L_k(g)=\max_P
       \left[\mathbb E_P\log\bar W_k -
                         D(P\Vert\mu^{\otimes4k})\right].           \tag{5}
$$
Indeed the loss at another admissible law is its relative entropy to the maximizing law. Thus the law is unique. The conditional law of all links off the specified cuts stays the actual Wilson conditional law, since the multiplier depends only on cuts. This proves the prescription on the full field. Uniqueness also preserves rotations exchanging varied axes and the spatial translation symmetries.

For each fixed $u$ the trace in (4) is the sum of the $2k$-th powers of the singular values **squared** of $A^{1/2}V_u B_g^{1/2}$. Consequently its log divided by $k$ decreases with $k$ by power-sum monotonicity. Taking the infimum preserves this order, so $0\le\mathcal D_k(g)$ and $\mathcal L_k(g)\ge\mathcal L_{k l}(g)$ for every integer $l\ge1$.

Finally let $J$ be the sum of the $2kdS$ varied half-traces in the full field, with the half-trace convention in the action. At $g+\epsilon$ use the optimizing law at $g$ in (5), now on full fields, for a lower bound. Use the optimizing multiplier at $g$ in (4) for an upper bound. The change of $k\mathcal L_k$ lies between $\epsilon\mathbb E_g J$ and $\log\mathbb E_g e^{\epsilon J}$ in the constrained law. These have the same first derivative at zero. Thus
$$
       \mathcal D_k'(g)=2dS(\widehat M_1(g)-\widehat M_k(g)).        \tag{6}
$$
The single minimized log partitions $\mathcal L_k$ are convex by the full-field supremum of affine functions. In particular each $\widehat M_k$ is nondecreasing. This argument does not differentiate a minimizing multiplier.

## 3. The interior comparison

For a coupling $\xi$ of $\mu$ with itself and one of the edge kernels $K$, write
$$
            J_K(\xi)=\mathbb E_\xi\log\bar K
                                  -D(\xi\Vert\mu\otimes\mu).
$$
Fix $g$ and let $\eta$ be the joint distribution at a $B_g$ edge of the constrained short ring. Both such edges have this law. Use on the ordinary $A$ edges the following **trial** joint law, taken entirely from the ordinary unmodified short ring,
$$
       \xi(dx\,dy)=Q^a(x,y)Q^{N-a}(x,y)\,dx\,dy/z(N).
$$
Its two marginals are $\mu$, since the kernels are symmetric and their product as operators is $Q^N$.

**Upper bound on the short ring.** Its relative entropy in (5) is at least the sum of the entropies on the two disjoint $B_g$ pairs. The difference is their mutual information. Positive semidefiniteness gives $\bar A(x,y)\le\sqrt{\bar A(x,x)\bar A(y,y)}$. Using just the prescribed individual marginals on the two remaining edges gives
$$
       \mathcal L_1(g)\le 2J_{B_g}(\eta)
                            +2\int\log\bar A(x,x)\,\mu(dx).         \tag{7}
$$

**Lower bound on the long ring.** Take length $klN$, and put $p=kl$. Open the cut cycle at its last $A$ edge. Start with $\mu$ and run a Markov chain on the other $4p-1$ edges using the conditional kernels of $\eta$ for $B_g$ and of $\xi$ for $A$. Every cut has the required marginal. Its joint density relative to $\mu^{\otimes 4p}$ is the product of the pair densities relative to $\mu\otimes\mu$ on the open chain, so its log entropy cost is additive. At the missing edge there is still the original log weight, bounded below by $\min\log\bar A$. From (5),
$$
      p\mathcal L_p(g)\ge
             2p J_{B_g}(\eta)+(2p-1)J_A(\xi)+\min\log\bar A .
$$
Divide by $p$ and send $l\to\infty$ at this **fixed finite mesh**. The minimum is finite and $\mathcal L_k\ge\mathcal L_p$, hence
$$
                \mathcal L_k(g)\ge 2J_{B_g}(\eta)+2J_A(\xi).       \tag{8}
$$
In particular the entire optimized contribution $J_{B_g}(\eta)$ cancels, regardless of the strength of the change at the marked step.

Using the density of $\xi$ explicitly, (7)–(8) give
$$
 \begin{aligned}
 0\le\mathcal D_k(g)&\le 2\Gamma_a,\\
 \Gamma_a&=\int\log\bar A(x,x)\,\mu(dx)-J_A(\xi)\\
 &=\int\log\bar A(x,x)\,\mu(dx)-Y(N)
                   +\mathbb E_\xi\log\overline{Q^{N-a}}(x,y)\\
 &\le Y(a)-Y(N)+Y(N-a).                                            \tag{9}
 \end{aligned}
$$
The last bound uses the diagonal inequality also for $Q^{N-a}$, followed by Jensen on each diagonal integral, since $\int \overline{Q^j}(x,x)\,\mu(dx)=z(j)$. This proves (1) by (6). One may keep the smaller bound $2\Gamma_a$ throughout. In terms of the original ordinary pair it is given by
$$
       \Gamma_a= D(\xi\Vert\mu\otimes\mu)
         +\mathbb E_\xi\log
                 \frac{\sqrt{Q^a(x,x)Q^a(y,y)}}{Q^a(x,y)} .
$$
Each summand is nonnegative. No estimate on the conditional probabilities of a rare modified configuration is needed.

A second consequence uses the [increasing-function estimate (5)](WILSON_INTEGRATED_RING_RESPONSE.md#2-estimating-the-largest-difference). The varied means are zero at $g=0$ by the alternating sign change on the varied axes of a marked step, which preserves the cut multipliers. They lie in $[0,1]$ by monotonicity. Hence
$$
       \int_0^b\sup_{k\ge2}|\widehat M_1(g)-\widehat M_k(g)|^2\,dg
                                    \le 4\,\frac{C_N}{2dS}.         \tag{10}
$$
This is an integrated square estimate of order $N^{-3}$ at bounded short pressure. It does not replace the signed estimate by the same bound on the integral of the absolute value.

## 4. Full strength and the cost of the constraint

At $b$ the short law already has its required marginals. On the long ring the optimization can only lower the unconstrained log integral. More precisely, if $\nu_k$ is the ordinary $kN$ law and $\widehat\nu_k$ its constrained version at $b$,
$$
 \mathcal D_k(b)=Y(N)-Y(kN)/k+
             k^{-1}D(\widehat\nu_k\Vert\nu_k)\ge E_k.              \tag{11}
$$
The direction depends on the particular **short** marginal chosen in §1.

There is an upper bound on this added cost. Use a real eigenbasis $h_i$ of $Q$ on its positive spectrum. At $g=b$ put $X=Q^{a/2}V_u Q^{1/2}$. Then
$$
 \begin{aligned}
  \operatorname{Tr}(Q^a V_u Q V_u)^{2k}
     &=\operatorname{Tr}(XX^*)^{2k}\\
     &\ge \sum_i |\langle h_i,Xh_i\rangle|^{4k}\\
     &\ge \sum_i q_i^{Nk}\exp\left(4k\int u h_i^2\,dx\right).
 \end{aligned}
$$
The first inequality follows by the scalar power inequality in each spectral measure of $XX^*$ and Cauchy–Schwarz. The second uses $\langle h_i,Xh_i\rangle=q_i^{m/2}\int e^u h_i^2\,dx$. The mixture $\sum_i p_i h_i^2\,dx$ equals $\mu$ by the diagonal trace identity. The entropy $H_N$ is finite as $\sum_i\sqrt{p_i}=z(N/2)/\sqrt{z(N)}<\infty$. Apply log-sum Jensen with probabilities $p_i$ to the last sum, divide by $k$ and subtract $4\int u\,d\mu$. The bound is independent of $u$,
$$
    \mathcal L_k(b)\ge
          \sum_i p_i N\log q_i+H_N/k
         =Y(N)-(1-1/k)H_N .
$$
This proves $\mathcal D_k(b)\le(1-1/k)H_N$. Equivalently the penalty in (11) is at most $k^{-1}D(p\Vert p^{[k]})$, where $p_i^{[k]}=q_i^{Nk}/z(kN)$. It need not be zero. In particular, $H_N\le 2Y(N/2)-Y(N)$ by Jensen applied to $\sum_i\sqrt{p_i}$.

## 5. The lower endpoint and the numerical target

At $d=3$ and $g=0$, $B_0$ is rank one. Thus for **every** common multiplier the trace in (4) is a $2k$-th power of one eigenvalue. The objective is independent of $k$ and $\mathcal D_k(0)=0$. Equations (6) and (11) prove (2).

For $d=2$ use the [twisted-chain comparison](WILSON_SEAM_CONTRAST.md#4-leaving-a-complete-direction-at-full-strength) at zero. In the half-trace convention the ratio to a fully deleted step is between $J_b^S(1-\delta)^{n^2}$ and $J_b^S(1+\delta)^{n^2}$, with $n=2N$, $J_b=\int e^{b x\cdot y}dy$ and $\delta=9b^{3/2}e^{-(n-2)/(4000b)}$. This holds pointwise with any multipliers. Each log objective, after division by $k$, acquires the corresponding lower and upper log corrections twice. Taking infima and subtracting gives
$$
     0\le\mathcal D_k(0)\le
                  2 n^2\log\frac{1+\delta}{1-\delta}
                                       \qquad(\delta<1).            \tag{12}
$$
This is the error in §1. For $b\asymp\log N$ it is $o(N^{-j})$ for every fixed $j$. In particular at $d=2$,
$$
              E_k\le 32N^3\int_0^b(\widehat M_1-\widehat M_k)\,dg
                                        +\mathcal D_k(0).
$$
At $k=4$ the [strict rational thresholds](WILSON_REPEATED_STEPS.md#4-why-four-repeats-preserve-the-allowance) show that (3) would give $z(N)-1\le .097382$ eventually, and $.002898$ instead would give $.09720$. For $d=3$ the corresponding allowances are $2903/1500000$ and $2898/1500000$. At one physical length $N/D_{\rm mesh}\to P_*>0$ on the common coefficients at all sufficiently large fixed references, taking the mesh limit first, the [additional sector, sampling and reconstruction assumptions](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test) would give selected mass at least $.02726/P_*$ or $.08376/P_*$ respectively.

**What remains open.** The finite-interval upper bound (1) supplies the desired power under bounded ordinary pressure. It does not show that $C_N$ or the actual constrained integral is small enough. The [two-state example](WILSON_INTEGRATED_RING_RESPONSE.md#4-why-an-inverse-volume-difference-can-still-be-too-large) has a simultaneous exchange of its two states, hence uniform individual marginals at all couplings and all repeat counts. The constraint leaves that example unchanged. It has $Y(a)\le\log 2$ and already exceeds the test on a fixed interior interval. Thus positivity and bounded short pressure alone cannot provide the missing constant. The estimate (3) remains a Wilson-specific question.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_fixed_slice_marginals.py | diff -u data/wilson_fixed_slice_marginals.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_fixed_slice_marginals.py --lean
~~~

The floating-point tests enforce prescribed cut probabilities on twelve positive matrix models. They check 252 contrasts and 96 derivatives by finite differences. In 33 of 36 endpoint comparisons the penalty exceeded $10^{-7}$. These are diagnostics for the formulas. The tests do not measure a Wilson integral. The Lean file checks fourteen finite deductions. The variational, transfer and limiting arguments are separate proofs for review.
