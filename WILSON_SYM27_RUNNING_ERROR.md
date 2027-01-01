# Following the regular error down to a fixed large coupling parameter

23 December 2026 · Research proof for review · [Smooth transport](WILSON_SYM27_SMOOTH_TRANSPORT.md) · [Response](WILSON_SYM27_RESPONSE.md) · [One step](WILSON_SYM27_EXACT_STEP.md) · [First exponential range](WILSON_SYM27_EXPONENTIAL.md)

## 1. The remaining restriction on the regular error

The previous proof of the regular estimate assumed $b_i$ comparable to the starting $B$. Its recurrence has a possible growth factor $\prod_i (1+C_P/b_i)$. At the end of a long run down to a fixed threshold this can grow like a power of $B$. Choosing the order $P$ large relative to $C_P$ without a bound on that dependence would be circular.

We separate the entire response to a constant infinitesimal flux. It has six input components, so we will transport a symmetric six-by-six matrix, without requiring a particular anchored density to be rotation invariant. Only the coefficient of the $1/b_i$ growth on this finite-dimensional space must be estimated independently of $P$. The constants for the other directions may depend arbitrarily on $P$.

**Claim.** Fix finite $\alpha\ge4$. For all sufficiently large fixed integers $P$ there is a finite $b_*=b_*(P,\alpha)$ such that the additional regular densities and constants of [(5) in the local remainder proof](WILSON_SYM27_EXACT_STEP.md#3-matching-and-defining-the-recursion) obey
$$
          J(f_i)+|d_i^{\rm rem}|\le C_P b_i^{1-P}                     \tag{1}
$$
as long as all the indicated $b_i\ge b_*$. The constant for a step is required only if one performs that step. In particular the one-step upper and lower comparisons (1) of that proof remain available on this whole interval. $B=b_0$ is arbitrary above the threshold.

This is a statement about the smooth comparison interaction and the **single-step** bounds. Their error still contains $C M_{i+1}\exp(-c b_i)$ per step. For a family reaching bounded $b_i$ it has not been shown that these errors give a small total, or cancel between shapes. We will state precisely the pressure estimate they do give at the end.

## 2. A parameter with uniform decrease

To avoid assuming monotonicity of early increments use the bounded finite parts $c_j^{\rm det}$ of [(14) of the determinant calculation](WILSON_SYM27_BETA.md#6-universal-singular-part-in-one-set-of-lattice-units). Those constants differ from the extensive constants $c_i(b)$ of the finite-order recursion. Put
$$
  \kappa=\frac{11\log 2}{3\pi^2},\qquad
  x_i=b_i+2c_i^{\rm det}+C_*,\qquad C_*\ge 2\sup_i|c_i^{\rm det}|.
$$
By $2d_i=-\kappa+2c_i^{\rm det}-2c_{i+1}^{\rm det}$ and the fixed-order prescription,
$$
        b_i\le x_i\le b_i+2C_*,
        \qquad x_{i+1}=x_i-\kappa+O_P(b_i^{-1}).                       \tag{2}
$$
After increasing $b_*$ we have $x_i-x_{i+1}\in[\sigma,2\kappa]$, $\sigma=\kappa/2>0$. For any fixed finite number of powers and any fixed grouping length we may assume all corresponding ratios of powers of $x_i,b_i$ at distances within a group are at most 2. The threshold for this can be chosen after $P$ and the group length.

## 3. Transported tests independent of the order

For a symmetric matrix $M$ on the six orientations put
$$
  T_0 M(U)=\tfrac12\sum_{o,p} M_{op}
                 \langle\operatorname{Im} U_{0,o},\operatorname{Im} U_{0,p}\rangle,
           \qquad T_{i+1}M=\mathcal P_i(T_i M).
$$
Here $U_{0,o}$ is an oriented plaquette based at 0, and $\mathcal P_i$ is the single stationary pullback with its sum over 16 offsets. These functions have value zero at identity. By (2) of the [transport proof](WILSON_SYM27_SMOOTH_TRANSPORT.md#1-why-keep-the-quadratic-response-of-a-single-density), $m(T_i M)=M$ for every $i$.

There are fixed positive radii and an exponent $s_0>0$ such that the functions $T_i M$ have the norms of (1) there **through order five**, bounded by $C|M|$ on a common small regular domain, independent of $P,i$. Here is the additional estimate needed to apply that proof. For five direct slots, (9) there at zero displacement gives the product bound from four cell $\ell^4$ norms and one sup norm, bounded by its $\ell^4$ norm. The coefficient for the fifth derivative is at most $C_{s_0} L^{-5}+C_L d$. The terms with fewer slots are bounded by $C_L(N_3+N_4+H)+C_L d N_{\le5}$ by the same rooted comparison. All polynomial factors from fixed paths are paid by taking $L$ large compared with the five weight factors. Add this component with a small weight after $N_4$ in the triangular estimate there. For the deterministic problem the only source in the resulting contraction is $C|M|$. Sum the geometric series, and use the bounded pullback through fewer than a full group for the intermediate phases. The same construction of domains permits a common small full regular set at each level. This calculation is performed once using only the classical data, before choosing $P$. The resulting functions agree on their common domains with the recursive definition above. The later response calculation can use smaller domains and a smaller exponent, in particular $2S<s_0$, to include $T_i$ in its norm $J$ with a uniform bound. For the recursive equality on these smaller domains take them sufficiently small also for the finitely many phases of the first construction. Deterministic evaluation from any such field stays in those first regular domains.

### 3.1 The first fluctuation coefficient on the tests

Write $K_i^0$ for the linear response operator of (3) of the response proof with the chosen order-$P$ reference. For all large enough $b_i$ the following estimates hold:
$$
 \begin{aligned}
    N\big((K_i^0-\mathcal P_i)T_i M\big)&\le C_P b_i^{-1/2}|M|,\\
   |m((K_i^0-\mathcal P_i)T_i M)|&\le
                            (C_1/b_i+C_P b_i^{-3/2}) |M| .             \tag{3}
 \end{aligned}
$$
The important property is that $C_1$ can be fixed **independently** of $P$. For the first line use the last estimate of (4) of the response proof. For direct terms subtract their values at zero noise by integrating one more derivative, available by §3. The uniform moments supply the $b_i^{-1/2}$ factor.

For the second line write $F$ for the classical fluctuation action centered at the stationary interpolation, $H=F''(0)$ and $G=H^{-1}$. Let
$$
       a(X,V)=\sum_{\xi\in B_2}(T_i M)_\xi(U(X,V))
$$
in ordinary exponential coordinates at the stationary point. All following derivatives inside the formula are in $X$ at zero. With $D_{i,0}$ the order-zero action in the finite-order recursion, define
$$
 \mathcal L_i a=
  \tfrac12\sum_{h,l}G_{hl}a_{hl}
    -\sum_{h,l}a_h G_{hl}\left((D_{i,0})_l+
                      \tfrac12\sum_{r,q} F_{lrq}G_{rq}\right).         \tag{4}
$$
Haar has vanishing first derivative at the origin. The dependence on $V$ is retained in (4). There are no cutoff derivatives at zero. This expression is absolutely summable from the output base with exponential tails, including its first two external derivatives. Indeed a derivative of $a$ anchors the sums. Each inverse or differentiated inverse has exponential rows, and each differentiated vertex has a bounded sum at one fixed slot. In particular the full $D_{i,0}$ derivative is summed over incoming bases. These bounds can be taken from the classical, order-zero determinant transport and §3 alone, on common fixed radii, without any higher-order correction. Use the same representatives for order zero when constructing higher orders, as allowed by the triangular recursion. Thus
$$
                           |m(\mathcal L_i a)|\le C_1 |M|             \tag{5}
$$
with an order-independent constant, using the linearly growing test potentials against the weighted two-slot bound. It suffices here to bound the Hessian at identity.

For precision, Taylor expand the observable in $t=b_i^{-1/2}$ through its quadratic term, retaining the exact law. With up to two external derivatives its cubic remainder has anchored bound $C_P t^3 |M|$ in moments. For its first $Y$ derivative use the derivative of the Taylor formula as for (7) of the response proof. This uses at most five derivatives of $T_i M$. The same bound holds on differentiating its expectation through two orders by the reference cumulant estimate. In the quadratic term substitute $\langle Y_h Y_l\rangle=G_{hl}+O_P(t)$ and in the linear term use
$$
 \langle Y_h\rangle
    =-t\sum_l G_{hl}\big((D_{i,0})_l+\tfrac12\sum_{r,q}F_{lrq}G_{rq}\big)
                                                            +O_P(t^2).
$$
These statements in the anchored products, with external derivatives, follow by one application of real integration by parts for the pair, then for the mean using the first Taylor term of $\partial_Y R_t$. More explicitly the pair correction is $-\sum_j G_{hj}\langle Y_l\partial_j R_t\rangle$, and the first derivative term is $t((D_{i,0})_j+\sum_{r,q} F_{jrq}Y_rY_q/2)$. All derivatives of higher correction terms in this expression have an additional positive power of $t$. Summations at free $h,l$ are against the localized coefficients of $a$. The fixed-order reference estimates of §2 of [the local remainder proof](WILSON_SYM27_EXACT_STEP.md#2-keeping-the-error-of-a-single-density) apply to the errors with the anchor of $a$. This proves the expansion through (4) and (3) follows. Higher-order constants multiply $b_i^{-3/2}$, so they do not determine the needed lower bound on $P$.


## 4. Two different recursions

Let $M_i^{\rm flux}=m(f_i)$, $p_i=|M_i^{\rm flux}|$, and split
$$
                 f_i=T_i M_i^{\rm flux}+g_i,\qquad m(g_i)=0 .
$$
Use site counts only in §6 below. Define the centered projection $\Pi_i f=f-f(I)-T_i m(f)$. It is bounded in $N$ by §3. In all the following estimates provisionally assume
$$
                           J(f_j)\le A x_j^{1-P}                      \tag{6}
$$
on the steps whose inputs are used. The letter $A$ now denotes a fixed scalar bound. Take $b_*$ so large that $C_P b_j J(f_j)^{5/4}\le x_j^{-P}$ under (6), possible for $P\ge24$ since $1+5(1-P)/4<-P$. This makes the nonlinear term in (4) of the response proof no larger than a fresh source. Constants in the following inequalities can be chosen independently of $A$ by increasing the threshold at the end.

By (3) and the two-derivative comparison for $g_i$,
$$
 p_{i+1}\ \le\ (1+C_2/x_i)p_i+
                         (C_P/x_i)N(g_i)+C_P x_i^{-P},               \tag{7}
$$
where, for example, $C_2=2(C_1+1)$ is independent of $P$ after increasing the threshold. For $g_i$ there is no zeroth-order transfer to the flux since $m(\mathcal P_i g_i)=0$. For the other variables the linear map on $g_i$ is $\Pi_{i+1}K_i^0$. In a single step on zero-flux centered inputs this differs from the centered linear average by $-T_{i+1}m(K_i^0 g_i)$, of $N$ norm at most $C_P N(g_i)/x_i$. The additional linear term from $T_i M_i^{\rm flux}$ after projection has norm $\le C_P x_i^{-1/2}p_i$ by (3), since $\Pi_{i+1}T_{i+1}=0$.

Take the contraction grouping and equivalent norm $Z$ for this fixed $P$ in the transport proof. For any complete group starting at an aligned $j$, including the first one,
$$
 Z(g_{j+a})\le \tfrac12 Z(g_j)
       +C_P\sum_{l=j}^{j+a-1}(x_l^{-1/2}p_l+x_l^{-P}).                \tag{8}
$$
Each partial group through $j+h$, $0<h<a$, has the same bound with a constant $C_P$ in place of $1/2$ and the sum stopped at $j+h-1$. To verify (8) first propagate just the zero-flux input by the sequence of projected linear maps. In the product of the bounded number of maps, replace each step by the centered $K_i^0$ plus the above projection error evaluated on the actual preceding projected input. The intermediate $N$ bounds are at most $C_P N(g_j)$ for this homogeneous evolution, so the accumulated change in $N$ is $O_P(x_j^{-1}) N(g_j)$. By §7 of the response proof the derivatives of the remaining averaged product differ from the direct group derivatives by $O_P(x_j^{-1/2}) N(g_j)$, and its flat Hessian differs from the stationary one by $O_P(x_j^{-1}) N(g_j)$. The deterministic triangular estimate with zero flux now contracts the homogeneous evolution. Its small-error budget absorbs the projection terms on increasing $b_*$. For the inhomogeneous terms propagate each through the remaining bounded number of projected linear maps. Apply the same argument to a prefix without requiring contraction for that prefix. This proves (8).

## 5. Choice of order and closing the bounds

Choose $P\ge24$ large enough that
$$
                         (P-1)\sigma>C_2+2 .                          \tag{9}
$$
This condition depends only on quantities already defined without $P$. No requirement that $P$ dominate an unknown $C_P$ is made. The later group length, exponents, radii, constants and threshold may all depend on $P$.

Starting from $f_0=0$, in addition to (6) induct on
$$
                         p_i\le K x_i^{1-P}.                          \tag{10}
$$
If (6) holds through index $i-1$ and (10) also holds through that index, (8), its prefix variant and decreasing $x_j$ give
$$
            N(g_i)\le C_3(P)
                     \left(K x_i^{1/2-P}+ x_i^{-P}\right).            \tag{11}
$$
Indeed bound every earlier source by its bound with $x_i$ and sum over the groups with geometric weights. The power $1/2-P$ in the first term gains a factor $x_i^{-1/2}$ relative to (10).

For the step from $i$ to $i+1$, (7), (10) and (11) give
$$
 p_{i+1}\le K x_i^{1-P}
             +\left(C_2 K+C_4(P)K x_i^{-1/2}+C_4(P)\right)x_i^{-P}
$$
for $K\ge1$ and $x_i\ge1$. On the other hand
$$
              x_{i+1}^{1-P}\ge x_i^{1-P}
                               +(P-1)\sigma x_i^{-P}
$$
by the tangent inequality for a negative power. Choose $K\ge C_4(P)+1$ and next $b_*$ sufficiently large that $C_4(P)x_i^{-1/2}<1$. This proves (10) at the new index. Formula (11) applies there by the input hypotheses. Hence $N(f_{i+1})\le C_5(P,K)x_{i+1}^{1-P}$ independently of $A$. For (6) at the new index the strong estimate in (4) of the response proof including the fresh source and centering now costs at most
$$
          \left(C_6(P,K) A^{9/10}+ C_6(P,K)\right)x_{i+1}^{1-P}.
$$
Choose $A$ sufficiently large and finally increase the threshold to cover the smallness used after (6). This closes the simultaneous induction, and the value estimate on the constant follows as in (5) of the local remainder calculation. This proves (1).

## 6. A bound that survives arbitrary initial volumes

One consequence of (1) is a pressure estimate **per initial site**, even if the count of early excursions is large. Use $M_i$ again for site counts. Fix a small terminal regular domain $\mathcal R_\delta$ and use the starred normalization and integral of [the exponential-range proof](WILSON_SYM27_EXPONENTIAL.md#1-result-and-limitations). All the finite-volume comparisons can be performed without any smallness assumption on the accumulated exponent. With all indicated $b_i\ge b_*$ and minimum period $m_k$ sufficiently large,
$$
 \begin{split}
 \frac{|\log Z_0-\log K_k^*-\log Z_k^*|}{M_0}
  \ \le\ C_P\left[
    \sum_{i<k}16^{-(i+1)} e^{-c b_i}
       +16^{-k}\big(e^{-c m_k}+1+\log b_k\big)\right].                \tag{12}
 \end{split}
$$
For the lower bound use (9) there, valid with a large accumulated error. For the upper bound use (8) there and integrate over all final marks and fields with the coercivity bound, costing at most $e^{C M_k}$. The lower cap estimate gives $Z_k^*\ge e^{-C M_k\log b_k}$. The number of steps does not affect the common backward tube radius. Sum the winding terms by their dyadic bound just as in (10) there. This proves (12).

From (2) we have $b_i\ge B-2\kappa i-2C_*$. We may reduce $c$ to have $2\kappa c<\log16$. The first term in (12) is then $O(e^{-c B})$. If the run is stopped just before it would pass below the fixed threshold, $b_k$ stays in a fixed bounded interval and
$$
             k=B/\kappa+O_P(1+\log B)
$$
by summing (2) and the reciprocal bound from the uniform decrease. Compatible initial boxes with $m_k$ sufficiently large may then have the expected exponential order of refinement. The pressure error per initial site is exponentially small. The same estimates hold with any shorter run that respects the period and parameter conditions, with the displayed terminal term retained.

Equation (12) must not be multiplied by the initial volume and read as a small transfer-pressure error. In fact $M_0$ can be exponentially larger than the reciprocal of this precision. The constants in the smooth recursion cancel in the shape comparison. It remains to cancel or localize the **remaining effects of the rough regions and large excursions** in that comparison. Even a successful localization would leave a nonperturbative task at the fixed threshold and a continuum construction.


## 7. Finite checks

[WilsonRunningError.lean](UnifiedTheory/Audit/WilsonRunningError.lean) checks compensation, the tangent estimate and its order gain, the flux and group comparisons, the coupled strong induction for an arbitrary finite run, a source sum and the last scalar bootstrap. In applying the induction take $w_i=x_i^{1-P}$, $u_i=1/x_i$, extend $w$ constantly beyond the run, and use a common small coefficient $J$ for the group bound by increasing $b_*$ in (11). The input estimates of the induction already include the control of each partial or complete group. The [axiom check](scripts/CheckWilsonRunningError.lean) returned only the standard three axioms for each of the eight results. Deriving the input estimates for the gauge integrals and the strong norm remains analytic work.
