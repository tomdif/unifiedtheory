# Averaging a Wilson gauge rotation before applying Cauchy–Schwarz

28 December 2026 · Analytic argument for review · [Selected color problem](WILSON_CRITICAL_MODE_EXCLUSION.md) · [Pointwise obstruction](WILSON_GAUGE_CAPACITY_FLOOR.md) · [Checks](scripts/wilson_rotation_current_checks.py)

## 1. An exact one-link cancellation

Use unit quaternions with orientation $(1,i,j,k)$ in the ambient space and outward orientation on the sphere. At a single positive link $k=(y,z)$, condition on its exterior. Let $m$ be the normalized sum of the six staples from $y$ to $z$ and put $r=\beta|\Sigma|$ using the unnormalized sum. Choose any exterior pole at zero sum. In $q=U_k m^{-1}=(t,x)$ the conditional density relative to round measure is proportional to $\rho=e^{rt}$. Write $x_a=a\cdot x$ for an imaginary quaternion $a$. Consider the tangential field
$$
             R_a(q)=a q-q a=(0,2a\times x).
$$
For a constant $a$ and the spherical volume form $v$ there is the identity
$$
  \boxed{\displaystyle
       \iota_{R_a}(\rho v)=d(2\rho H_r(t)\,d x_a),\qquad
       H_r(t)=\int_{-1}^{t} e^{-r(t-s)}\,ds
                    \le \min(2,1/r).}                                \tag{1}
$$
At $r=0$ ignore the second upper bound. Indeed $\iota_{R_a}v=2dt\wedge dx_a$ by the oriented determinant in four dimensions, and $(\rho H_r)'=\rho$. This primitive is smooth including both poles. No lower bound on $t$ or cut to a preferred hemisphere enters.

Let $f$ be any smooth real color triple on the full configuration, let $e$ be a fixed unit color at the marked root and let $\alpha=\langle[e,f],d_k f\rangle$. Stokes gives, with expectation conditional on the other links,
$$
  \mathbb E_k\,\alpha(R_a)
       =\mathbb E_k\,2H_r\,\frac{d_k\alpha\wedge d x_a}{v},\qquad
  |\mathbb E_k\,\alpha(R_a)|
       \le 4H_r(1)|a|\,\mathbb E_k|D_k f|^2 .                       \tag{2}
$$
In fact $d_k\alpha(s,u)=2\langle[e,D_s f],D_u f\rangle$, bounded on any orthonormal pair by $2|D_k f|^2$. The second derivatives of $f$ cancel. Here and below the quotient by $v$ denotes the coefficient of a top form. At $|\Sigma|\ge c>0$ the cost in (2) is $4|a|/(c\beta)$, even when $f$ puts most of its squared gradient on unlikely links.

For $a=a(U)$ use $\eta=\sum_j a_j\,dx_j$ with $j=1,2,3$ in a fixed basis. Then
$$
  \mathbb E_k\,\alpha(R_a)=
       \mathbb E_k\,2H_r\,\frac{d_k\alpha\wedge\eta-
                                          \alpha\wedge d_k\eta}{v}.   \tag{3}
$$
Equivalently, move the second term into a velocity $Z_k$ defined by
$\iota_{Z_k}v=-2H_r\,d_k\eta$. Thus
$|Z_k|\le 2\sqrt2 H_r |D_k a|$ since the antisymmetrized derivative has form norm at most $\sqrt2$ times the Hilbert–Schmidt norm before antisymmetrization. This term is zero whenever $a$ omits $k$. No derivatives of coefficients in other links occur.

## 2. What is left after one cancellation per link

Root at the tail of link $i$. Use gauge parameters $b_y$ depending arbitrarily and smoothly on the configuration with $b_{\rm root}=e$. Use an adjoint triple $f$ at the root, invariant under the other vertex rotations. For fixed parameters its gauge derivative is $[e,f]$. One may evaluate this linear identity at the field-dependent parameters. In the $q$ coordinate the velocity on $k$ is
$$
        b_y q-q\,\operatorname{Ad}_m b_z
             = R_{b_y}(q)+ q(b_y-\operatorname{Ad}_m b_z).
$$
The coordinate $m$ is frozen for this component of the derivative. We do not differentiate $m$ along the full gauge orbit. Put $w_k=1+\min(|x_k-x_i|^2,R^2)$ as in [the weighted charge estimate](WILSON_WEIGHTED_COLOR_CHARGE.md). Define
$$
 \begin{aligned}
   F&=\|f\|_2^2,\qquad G=\sum_k w_k\|D_k f\|_2^2,\\
   K_e&=\operatorname*{ess\,sup}_{U,k} H_{r_k}(1)|b_y|/w_k,\qquad
   Y_{e,k}=q(b_y-\operatorname{Ad}_m b_z)+Z_k,\qquad
   J_e=\mathbb E\,|[e,f]|^2\sum_k |Y_{e,k}|^2/w_k .
 \end{aligned}
$$
Here $Z_k$ uses $a=b_y$. Summing (3) and using Cauchy–Schwarz **after** that operation gives
$$
        \|[e,f]\|_2^2 \le 4K_e G+\sqrt{J_e G}.                      \tag{4}
$$
One may omit the correction on any exterior-measurable subset of each link's conditionings by putting $a=0$ there and keeping the entire original velocity in $Y$. For example this bounds $K_e$ on weak-staple exteriors. The omitted velocity still needs to be estimated.

## 3. A sufficient estimate permitting all pairs of links

For a general version, take an orthonormal frame of all link tangents, with a diagonal $W$ repeating each $w_k$ three times. Work intrinsically with a skew tensor $B$, using components only to state the contraction. Suppose a gauge velocity $V_e$ with root parameter $e$ has a decomposition in the following weak sense for smooth one-forms $\alpha$:
$$
    \int\alpha(V_e)\,d\mu =
    \int\left(\sum_{s<u} B_{su}\,d\alpha(s,u)+\alpha(Y_e)\right)d\mu .
                                                                        \tag{5}
$$
Here $\mu$ is the actual Wilson probability. Equation (3) supplies a block diagonal example with
$\|W^{-1/2}B W^{-1/2}\|_{\rm op}\le2K_e$. In general the contraction with $d\langle[e,f],df\rangle$ equals
$\sum_{s,u} B_{su}\langle[e,D_s f],D_u f\rangle$. Its absolute value is at most
$2\|W^{-1/2}B W^{-1/2}\|_{\rm op}\sum_k w_k |D_k f|^2$ by Hilbert–Schmidt Cauchy–Schwarz. Frame commutators are already in the exterior derivative.

It would suffice for each of the three root axes to find (5) with a common finite $K$ satisfying
$$
  \|W^{-1/2}B W^{-1/2}\|_{\rm op}\le K/\beta,\qquad
  \mathbb E |f|^2\,|W^{-1/2}Y_e|^2
               \le (K/\beta)(F+G/\beta).                            \tag{6}
$$
The second estimate only needs to hold on the smoothed triples in use. Indeed $\sum_e|[e,f]|^2=8|f|^2$ gives, writing $T=G/\beta$,
$$
     8F\le 6K T+6\sqrt{KT(F+T)}
        \le 6KT+3KT+3(F+T),\qquad
                     5F\le (9K+3)T.                                \tag{7}
$$
The same proof works summed over roots if the second estimate only holds after summation. A total additive $o(C/\beta)$ there gives an additional $o(C)$ in (7) by applying Young's inequality with $F+T+o(C)$, where $C=\sum_i\|c_i\|^2$.

For $f_i=72\beta(L+72\beta)^{-1}c_i$ the [smoothing inequalities](WILSON_WEIGHTED_COLOR_CHARGE.md#2-a-weighted-smoothing-inequality-at-arbitrary-coupling) give $\sum_i T_i\le72 C\mathcal A$ and $\sum_i F_i\ge C(1-\sqrt{\mathcal A})_+^2$. The resolvent preserves covariance. Smooth approximation at fixed mesh suffices for (5)–(7) with bounded coefficients, or one may impose the bounds on the approximation with convergence of the pairings. Consequently (6) would contradict $\mathcal A\to0$. This is a conditional sufficient test for the [critical-mode argument](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs). Its other hypotheses are still needed.

## 4. The remaining transport cost

With $a=b_y$ independent of its outgoing link and all rotations subtracted, the squared cost of $Y$ in (4) is precisely the gauge cost computed with the normalized staples. It can be a poor estimate of the **signed** pairing. The [local transport lower bound](WILSON_LOCAL_TRANSPORT_FLOOR.md) below applies to this new connection too. In particular the unsplit second bound in (6) fails for that choice on the critical sequence. It does not rule out cancellation with $Z$, different subtractions, or couplings between distinct links. The [Gaussian calculation](WILSON_COLLECTIVE_ROTATION.md) gives an explicit collective tensor and multiplier estimate for a comparison model. Transferring that calculation to the nonlinear law is open.
