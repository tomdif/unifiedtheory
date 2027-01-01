# Evaluating a Wilson polynomial by the supports of its terms

27 December 2026 · Proof for review · [Random rotation](WILSON_RANDOM_TARGET_ROTATION.md) · [Mixed derivatives](WILSON_DISTINCT_LINK_DERIVATIVES.md) · [Gauge-invariant version](WILSON_LOOP_DEGREE_BUDGET.md)

## 1. Support bound

Use the interacting conditional Wilson law $\rho$ on $k$ links $B$ and polynomial $p$ of total real degree $\le d$ from [this setup](WILSON_RANDOM_TARGET_ROTATION.md#1-point-evaluation). Let $\mathcal S$ be a family of subsets of $B$ containing $\varnothing$ and closed under passing to subsets. Suppose each monomial in a representation of $p$ uses links in one such subset. We may take all the subsets of all the monomial supports. Then
$$
   \boxed{\displaystyle
     \sup_z|p(z)|^2\le |\mathcal S|[C(1+b)]^{2d}\int |p|^2\rho\,dy .}     \tag{1}
$$
In particular one may always take
$$
   |\mathcal S|=\sum_{s=0}^{\min(d,k)}\binom{k}{s}
                       \le [e(1+k/d)]^d \qquad(d\ge1).                  \tag{2}
$$
For example bound the sum by $x^{-d}(1+x)^k$ at $x=d/(d+k)$. A sum of $n$ polynomials, each supported in at most $m$ slots and of degree at most $d$, may instead use $1+n\sum_{s=1}^{\min(m,d)}\binom ms$, irrespective of overlap. There is no coefficient bound. The [lower examples](WILSON_SHARP_EVALUATION_EXAMPLES.md) match the powers of $k/d$ and $1+b$ up to numerical constants in the base when $k\ge d$. They concern unrestricted polynomials and point evaluation.

## 2. Mixed differences

At a fixed target $z$ let $T_i$ replace slot $i$ by $z_i$ and $\Delta_I=\prod_{i\in I}(T_i-1)$. In particular $\Delta_\varnothing$ is the identity. The expansion
$$
                   p(z)=\sum_{I\in\mathcal S}\Delta_I p(y)             \tag{3}
$$
follows by expanding $\prod_i T_i$ since any mixed difference containing a link absent from a monomial kills it. Only $|I|\le d$ contribute.

For fixed $I$ of size $1\le s\le d$ we claim
$$
 \|\Delta_I p\|_\rho^2\le C^d(1+b)^{2d-s}\|D_I p\|_\rho^2 .             \tag{4}
$$
Choose the random circles $R_i(t_i)$ of [the rotation construction (2)](WILSON_RANDOM_TARGET_ROTATION.md#2-a-circle-with-controlled-change-of-measure) in $I$ only. For fixed $y,w$ choose $\sigma_i=\pm1$ so $\sigma_i l_i\ge0$ for each log derivative at zero. In (3)'s mixed difference replace each $z_i$, $i\in I$, by $R_i(\sigma_i t)$, keeping each initial point and circle fixed throughout the alternating sum. The result $q(t)$ is a trigonometric polynomial of degree at most $d$ with $q(\pi)=\Delta_I p(y)$.

Set $\delta=(1+b)^{-1/2}$. The mixed fundamental theorem of calculus on $[0,t]^s$ and Cauchy give, for $0\le t\le\delta$,
$$
 |q(t)|^2\le\delta^s\int_{[0,\delta]^s}
        |D_I p(R_{\sigma v})|^2\,dv .                                 \tag{5}
$$
Indeed the differentiated integrand uses one tangent in each distinct slot, of speed at most one, with the other links kept fixed. The frame components are contracted against a tensor of norm at most one. The distinct slots prevent derivatives of the tangent factors.

Apply [interpolation (5)](WILSON_RANDOM_TARGET_ROTATION.md#3-interpolation) on $[0,\delta]$ with (5) above. This costs $(C/\delta)^{4d}$. Multiply by $\rho(y)$. Throughout the cube (4) of the rotation proof gives
$$
                   \rho(y)\le e^{12bs\delta^2}\rho(R_{\sigma v}).
$$
After this substitution, enlarge to the sum over all $2^s$ possible signs. Integrate in $dy$ and the conditional circle choices. For each fixed $v$ and sign list the rotation density bound costs at most $e^{Cs\delta^2}$. The remaining integral over the cube gives a second $\delta^s$. Together the bound is
$$
          (C/\delta)^{4d}\delta^{2s} 2^s e^{C(1+b)s\delta^2}
                                            \|D_I p\|_\rho^2 .
$$
This proves (4). By Cauchy in (3), then (4) including the trivial empty case, and [the mixed derivative bound (1)](WILSON_DISTINCT_LINK_DERIVATIVES.md#1-estimate),
$$
    |p(z)|^2\le|\mathcal S|\sum_I\|\Delta_I p\|_\rho^2
       \le|\mathcal S| C^d(1+b)^{2d}
           \sum_I(1+b)^{-|I|}\|D_I p\|_\rho^2 ,
$$
giving (1). The $d=0$ case is exact with $\mathcal S=\{\varnothing\}$.

## 3. One tick in the original norm

Let $X$ be the current spatial cut and $Y$ the preceding one in the stationary convention of [the gradient proof](WILSON_PREDICTABLE_SLICE_GRADIENTS.md). Use gauge-invariant $f$, with the indicated degree and support restriction in $X_B$ and arbitrary measurable dependence on $X_{B^c}$. Put $L(f)=\|f\|_\pi^2-\|P f\|_\pi^2$. With $\kappa^{-1}=|\mathcal S|[C(1+b)]^{2d}$,
$$
      L(f)\ \ge\ \kappa\,\mathbb E_\pi\operatorname{Var}_\pi(f\mid X_{B^c}).
                                                                         \tag{6}
$$
If $f$ depends only on $X_B$, one has the stronger right side $\kappa\,\operatorname{Var}_\pi f$. Indeed condition on all spacetime links outside $X_B$ and use (1) on $f-Pf(Y)$. The supremum bounds the variance under the slice conditional law given $X_{B^c}$ since it bounds squared distance from that fixed constant averaged over this law. In the second case one can take the full marginal of $X_B$ for the average. Integrate the result. This is the conditioning step of [the November argument](external/yang_mills/TotalAngularDegreeOnAnInteractingWilsonBlock.txt). In either case $\kappa^{-1}$ can be decreased to the minimum with the other two bounds of [the rotation proof](WILSON_RANDOM_TARGET_ROTATION.md#1-point-evaluation).

Consequently for centered $f$ of norm one depending only on $B$, in the notation of [the spectral estimate](WILSON_SLICE_GRADIENT_SPECTRUM.md),
$$
          \|(1-E_{[0,\lambda]})f\|^2\ge
                           (1-e^{2\lambda}(1-\kappa))_+ .              \tag{7}
$$
Use $\|Pf\|^2\ge e^{-2\lambda}\|E_{[0,\lambda]}f\|^2$. For an invariant unit vector $u$ with $\|u-f\|\le\epsilon$, triangle inequality in the seminorm $\sqrt L$ gives $\sqrt{L(u)}\ge(\sqrt\kappa-\epsilon)_+$. Thus one can use $(\sqrt\kappa-\epsilon)_+^2$ instead of $\kappa$ in (7) for $u$.

This controls how much spectral weight must be outside a window. If $\kappa$ tends to zero, the guaranteed outside weight can also tend to zero even when $\lambda/\kappa\to0$. In particular this argument does not exclude weak continuum spectral weight near zero.
