# The critical ball response on growing bare Wilson boxes

28 December 2026 · Proof for review · [Physical criterion](WILSON_BALL_RESPONSE_CRITERION.md) · [Weighted Wilson limit](WILSON_WEIGHTED_MODE_LIMIT.md) · [Maxwell calculation](WILSON_MAXWELL_BALL_RESPONSE.md)

## 1. Coincidence of the two thresholds

Take the four-dimensional homogeneous $SU(2)$ Wilson laws in the range of the [weighted mode argument](WILSON_WEIGHTED_MODE_LIMIT.md#1-statement), so
$$
      b=\sqrt\beta\to\infty,\qquad b\le m=2R-1\le b^{1+1/2000},
                 \qquad \min\text{ period}>400m .
$$
Use $A=A_p$, $T=A_1$, $D_\eta$, $V$ and $E_i$ from [the reference experiment](WILSON_BALL_RESPONSE_CRITERION.md#1-experiment-and-statement) on this bare cube. Thus $T$ is the rate-one single-link heat bath accelerated by $R^2$ and $A$ uses the quadratic profile of the inscribed ball. Allow arbitrary finite probability mixtures of interior-gauge-invariant real readings of absolute value at most one. Define $K_{\rm bare}$ to be the infimum of constants $K$ for which **some fixed** $\eta>0$ permits
$$
      \bar D_\eta+\eta\bar V\le K R^6\max_i\bar E_i+o(1)             \tag{1}
$$
uniformly on those mixtures. Then, using the earlier conditional Wilson estimates,
$$
                    \boxed{\displaystyle K_{\rm bare}=\pi^2/3 .}    \tag{2}
$$
The answer is the same for arbitrary exterior dependence and for dependence on the patch and its plaquette collar only. For $m/b\to\infty$ it holds also without the invariance restriction. The infimum is **not** attained at positive $\eta$.

The [physical sufficient condition](WILSON_BALL_RESPONSE_CRITERION.md) asks for $K<\pi^2/3$ in the same normalization, but on a patch of fixed physical radius under refinement. This removes a fixed mismatch of constants in the earlier cube argument. It proves no strict improvement in Wilson theory at physical length. In particular the bare result cannot be inserted into the physical theorem.

## 2. Upper bound for the infimum

For every fixed $\epsilon>0$ there is $\eta_0>0$ such that, for each fixed $0<\eta\le\eta_0$,
$$
        D_\eta(h)+\eta V(h)
             \le \tfrac12\langle h,A h\rangle
                      +\epsilon\langle h,T h\rangle+o(1) .          \tag{3}
$$
Indeed a violating sequence would have bounded $\langle h,T h\rangle$ since $D_\eta\le V\le1$. Pass to the coefficient representation of [the weighted limit](WILSON_WEIGHTED_MODE_LIMIT.md#1-statement). There the left side converges to $\mathcal R_\eta(f)+\eta\|f\|^2$ for a centered $f$, and the right side without the error has lower limit at least $\mathcal Q_p(f)/2+\epsilon\mathcal Q_1(f)$. This contradicts [the gap and uniform approximation (1), (3)](WILSON_MAXWELL_BALL_RESPONSE.md#3-sharp-response-and-possible-saturation). The quantifiers here allow the threshold in mesh size to depend on $\eta,\epsilon$.

Average (3) over the mixture. The number of free links divided by $R^4$ tends to 64 and the sum of the $p_i$ divided by $R^4$ tends to $4I$ with $I=\pi^2/6$. Thus any $K>2I$ works by taking $64\epsilon<K-2I$. For general readings in the larger-size subrange, [gauge averaging](WILSON_LINK_RESOLVENT_COMPARISON.md#5-removing-gauge-charges-from-the-physical-test) loses at most $(1+\eta)(1+16\beta)\langle h,T h\rangle/R^2$ on the left and decreases the energies on the right. This can be absorbed by using $\epsilon/2$ first.

## 3. A witness for the reverse inequality

Let $e$ be the constant one-form of value one on each of the four directions in a single color. Choose finite transverse sine polynomials $e^{(n)}$ with components of absolute value at most one converging to $e$ in $L^2(D)$, each independent of its own axial coordinate. For example use products of Fejér means of the odd periodized constant on the transverse intervals. Let $f^{(n)}=W(v^{(n)})$ be the finite cube readings with $\delta v^{(n)}=e^{(n)}$, obtained by dividing the modal coefficients by $\sqrt{r_a}$ as in [the sharpness calculation](WILSON_MAXWELL_BALL_RESPONSE.md#3-sharp-response-and-possible-saturation). They converge in the full form norm to $f=W(v)$ with $\delta v=e$.

Use the Wilson realization $Y_{b,n}$ of this finite linear test. For precision, if $a_i=R^{-2}e^{(n)}_j(x_\perp/R)$ on a $j$-link in coordinates based at the center, the same realization up to coefficients converging to the prescribed ones is
$$
              Y_{b,n}=\frac{\chi}{R}\langle a,X-PX\rangle .
$$
Use the scaled logs, section cutoff and exceptional-exterior convention of [the smooth modes](WILSON_CONDITIONAL_SLOW_READINGS.md#1-definition). Indeed discrete unit modes on a side-$2R$ cube have normalization $R^{-2}$ times their side-two continuum versions at the corresponding points. Each one here has zero axial frequency. The list is divergence free, $\|a\|_\infty\le R^{-2}$ and $\|d_1a\|_\infty=O_n(R^{-3})$. The conditional means and frames can use the entire exterior.

Take $h=\tanh(Y_{b,n}/M)$ with fixed $M>0$. Then
$$
           \limsup_{b\to\infty} M^2 R^6\max_i E_i(h)\le1/6.         \tag{4}
$$
In fact $M|D_i h|\le(1+o_n(1))b/R^3$ on the good region by [the per-link gradient estimate](WILSON_UNIFORM_MODE_GRADIENT.md#1-statement). The remaining derivative cost is negligible at every fixed polynomial scale by the cutoff bounds. Use [the tilted-spin estimate](WILSON_LINK_RESOLVENT_COMPARISON.md#2-sharp-tilted-spin-estimate) on staples of strength at least $6\beta(1-b^{-1}/2)$, charging the exceptional probability as in [the earlier form proof](WILSON_LINK_RATE_SCALING.md#3-two-form-bounds-and-continuous-functions). This is uniform over links, including normal links crossing the two axial ends.

At fixed $\eta,n,M$, the bounded-test limit for the left side of (1) is the Gaussian response plus $\eta$ times the variance on $\tanh(f^{(n)}/M)$. This follows from [the weighted response limit](WILSON_WEIGHTED_MODE_LIMIT.md#5-resolvent-response) or polynomial approximation using the moment bounds. Multiply (1) by $M^2$, let the mesh refine first, then send $M$ and finally $n$ to infinity. By $L^2$ convergence and boundedness of the response operators,
$$
       K/6\ \ge\ \mathcal R_\eta(f)+\eta\|f\|^2
                \ \ge\ I/3+\eta\|f\|^2 .                           \tag{5}
$$
Here $\mathcal R_0(f)=I|e|^2/12=I/3$. More explicitly $\|f\|^2=256J_3$ where $J_3$ is the integral of the Dirichlet torsion function of the unit three-cube. Each axis gives the inverse transverse Laplacian on a side-two cube applied to 1. This gives $2^5 J_3$ times axial length 2, and there are four directions. Thus every admissible fixed floor satisfies
$$
                         K\ge \pi^2/3+1536\,\eta J_3 .
$$

If tests are confined to the collar, condition the remaining exterior on that collar and generate it by an independent public seed. The patch law given the collar does not see the extra exterior. The same seed is used on both ends of the experiment, and all recoordinatizations inside a test have their exterior data fixed. The averaged vector of costs $D_\eta,V,(E_i)$ is preserved. At each finite mesh it is approximable in every component to error $o(R^{-6})$ by a finite mixture. Thus the same necessary bound holds. This completes (2).

## 4. What saturates the bound

The limiting inequality has a quantitative stability property. For centered Gaussian $g$ in the full form domain write $H_{>1}(g)$ for the portion of $\mathcal Q_p(g)$ on weighted Hermite rates strictly above 1. For every $\epsilon>0$ and sufficiently small fixed positive $\eta$,
$$
     \mathcal R_\eta(g)+\eta\|g\|^2
       \le \tfrac12\mathcal Q_p(g)-\tfrac1{14}H_{>1}(g)
                                              +\epsilon\mathcal Q_1(g).
$$
This follows by combining the two Gaussian results used in §2. An active contribution at rate 1 can contain only a single excitation from the twelve constant-source modes, possibly multiplied by a function of the inactive modes. The decomposition concerns the **bare limiting Gaussian** problem. Nothing here establishes persistence or loss of those modes at physical radius.

## 5. Reproduction and limits

The [finite checks](scripts/wilson_ball_response_checks.py) and [record](data/wilson_ball_response_checks.json) test the spectral algebra, integrals and finite comparisons. The [Lean deductions](UnifiedTheory/Audit/WilsonBallResponseBounds.lean) and [axiom queries](scripts/CheckWilsonBallResponseBounds.lean) cover selected identities and implications. [Combined replay](scripts/check_wilson_invariant_return.py) runs them with the earlier controls. The analytic estimates, operator limits and mass implication are arguments for mathematical review. They are outside that formal verification.
