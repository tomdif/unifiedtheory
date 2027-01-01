# Two predictions of the same cut detect a nearly flat energy band

27 December 2026 (New York) · Proof for review · [Sign method](WILSON_CUT_COSINES.md) · [Arc entropy](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_arc.md) · [Use on the six shapes](WILSON_INVERSE_LOG.md)

## 1. Finite comparison

Use the ordinary periodic law of a strictly positive symmetric transfer as in [the sign bound](WILSON_CUT_COSINES.md), with nonnegative spectrum, Perron units and $8\mid s$. Let $Y(v)=\log z(v)$ in these units. For any affine function $\ell$ put
$$
      \eta=\sup_{1/4\le r\le7/4}|Y(rs)-\ell(r)|,\qquad
                                    M=1+Y(s/8).
$$
Let $D$ be the supremum of opposite covariance on a symmetric reading of modulus at most one on the cuts at lag $s/4$. Impose independent gauge invariance on the two records in Wilson theory. No spatial invariance is imposed. Then
$$
       \boxed{\displaystyle
          1-e^{-Y(s)/2}\le\pi D+C M\sqrt\eta\qquad(0\le\eta\le1)}
                                                                    \tag{1}
$$
with an absolute constant. Only the values of the trace at $s$ and at $2a,2s-2a$ for $a/s=1/8,1/4,3/8,3/4$ are needed for $\eta$. In particular the slope of the affine approximation is unrestricted. A nearly flat **band of energies** can produce a nearly affine log trace even with large negative slope. [A bound for small trace decrement](WILSON_CUT_COSINES.md#1-the-ratio-test) alone would not handle that situation.

## 2. Reading a posterior density on each pair

Write $h=s/4$, $A=(X_0,X_h)$ and $B=(X_{2h},X_{3h})$. Let $Z=X_{5h/2}$ be the midpoint of the short arc of $B$. Use the square roots of the two conditional densities of $Z$ with respect to the cut reference,
$$
           v(A)=\sqrt{p(Z=\cdot\mid A)},\qquad
           w(B)=\sqrt{p(Z=\cdot\mid B)} .
$$
These are unit vectors in a real $L^2$ space. Both are symmetric in the two endpoints since the arc lengths to the midpoint on the relevant bridges are equal. The kernels are separately gauge-invariant in the Wilson case. Given $A,B$ the law of $Z$ depends only on $B$ by the bridge property. Therefore
$$
       \mathbb E\|v(A)-w(B)\|^2\le I(Z;B\mid A)=:J .                \tag{2}
$$
The squared root distance is bounded by relative entropy by Jensen and $-2\log a\ge2(1-a)$ at affinity $a$.

On symmetric pair functions the covariance form between $A$ and $B$ is positive semidefinite. Indeed for a centered reading $f$ the form is the trace of the square of $Q^{h/2}(f K_h)Q^{h/2}$ divided by $z(s)$, where $f K_h$ is kernel multiplication. This also gives Cauchy–Schwarz for the corresponding vector-valued form by summing over components. For each unit-vector reading the diagonal form is at most $\pi D/2$ by [the Gaussian sign argument](WILSON_CUT_COSINES.md#2-the-gram-vectors-of-a-positive-square-root). Its scalar signs are admissible, and all the odd tensor terms in the arcsine expansion are nonnegative in the form. It follows that the covariance of $v(A),w(B)$, with the inner product, is at most $\pi D/2$. Hence
$$
           1-\|\mathbb E w\|^2
               \le J+\pi D                                       \tag{3}
$$
by expanding the variance of $v(A)-w(B)$ and discarding the nonnegative variance of $v(A)$.

On the other hand, with $\pi_s$ the one-cut density, $\mathbb E w\le\sqrt{\pi_s}$ pointwise. Thus
$$
             \|\mathbb E w\|^2\le
                \langle\mathbb E w,\sqrt{\pi_s}\rangle
                           \le e^{-Y(s)/2}.                       \tag{4}
$$
The middle quantity is the affinity between the joint law of $(B,Z)$ and the product of the marginals. From $B$ sample $Z'=X_{h/2}$ by its conditional law. This sample is conditionally independent of $Z$ given $B$. The same processing on the two measures gives the actual opposite-cut joint law of $(Z',Z)$ and the product of their marginals. Affinity can only increase, by Cauchy–Schwarz applied at each output. The new affinity is $\langle\sqrt{\pi_s},Q^{s/2}\sqrt{\pi_s}\rangle/\sqrt{z(s)}\le e^{-Y(s)/2}$. This proves (4).

Equations (3)–(4) give the separate, exact estimate $1-e^{-Y(s)/2}\le\pi D+J$. We next bound $J$ from the trace, including the case where the thermal multiplicity is very large.

## 3. Comparing the entropies of the lag laws

Let $K_a$ denote the kernel of $Q^a$. Write $\mu_a=K_a K_{s-a}/z(s)$ for the joint density at lag $a$ and $\nu_a=K_a^2/z(2a)$ for the opposite density on the shorter or longer ring, both pointwise products. For each listed lag,
$$
 \begin{aligned}
  0\le\Delta_a&=Y(2a)+Y(2s-2a)-2Y(s)\le4\eta,\\
  D_{\rm KL}(\mu_a\Vert\nu_a)&\le\Delta_a,\\
           \|\sqrt{\mu_a}-\sqrt{\mu_{s/2}}\|_2&\le 2\sqrt{\Delta_a}.
 \end{aligned}                                                       \tag{5}
$$
For the entropy use Jensen on $K_{s-a}/K_a$ under $\mu_a$. The square-root distance to $\nu_a$ is consequently at most $\sqrt{\Delta_a}$. The affinity between $\nu_a$ and $\mu_{s/2}=\nu_{s/2}$ is
$$
       \exp\{Y(a+s/2)-[Y(2a)+Y(s)]/2\}
                   \ge e^{-\Delta_a/2},
$$
since $s$ is the convex combination with weights $2/3,1/3$ of $a+s/2$ and $2s-2a$. This proves (5) by the triangle inequality.

Put $m=\pi_s\otimes\pi_s$ and $I_a=D_{\rm KL}(\mu_a\Vert m)$. We have
$$
                     |I_a-I_{s/2}|\le C M\sqrt\eta .              \tag{6}
$$
Here it matters that the lag laws on the **same ring** have the same marginals. To check the requisite logarithm bounds set $f_a=d\mu_a/dm$. For all these lags including $s/2$, diagonal Cauchy–Schwarz for the positive semidefinite kernels and monotonicity of the diagonal yield
$$
       f_a(x,y)\le v_0(x)v_0(y),\qquad
       v_0(x)=K_{s/8}(x,x)/\pi_s(x),\qquad
       \int v_0\,\pi_s=z(s/8).
$$
Indeed both arc lengths are at least $s/8$. For the positive part of the log, $\Pr_{\pi_s}(\log v_0>t)\le\min(1,e^{M-t})$. The negative part satisfies $\Pr_{\mu_a}(-\log f_a>t)\le e^{-t}$ for $t>0$. Integrating tails gives $\int f_a|\log f_a|^2\,dm\le C M^2$.

For positive numbers $p\ge q$ use
$$
       |p\log p-q\log q|\le (p-q)(1+|\log p|)
                  \le 2|\sqrt p-\sqrt q|\,\sqrt p(1+|\log p|).
$$
The first bound follows from $q\log(p/q)\le p-q$. Apply it on the two order regions and use Cauchy–Schwarz with (5) and the log estimates. This proves (6) without a bound on the number of states or a positive lower bound on their probabilities.

## 4. Cancellation of the affine term

Define
$$
       F(a)=\mathbb E_{\mu_a}\log
                \frac{K_a(x,y)}{\sqrt{\pi_s(x)\pi_s(y)}} .
$$
The exact entropy identity is
$$
               2F(a)=I_a+Y(2a)-D_{\rm KL}(\mu_a\Vert\nu_a).
$$
Thus (5)–(6) imply $2F(a)=I_{s/2}+\ell(2a/s)+O(M\sqrt\eta)$ at each of the four lags. By direct division of the bridge densities in §2,
$$
         J=2F(h/2)-F(h)-2F(3h/2)+F(3h) .                          \tag{7}
$$
The numerator uses two arcs of length $h/2$ with normalizer $K_h$, the denominator two of length $3h/2$ with normalizer $K_{3h}$. All marginal factors cancel. The displayed combination annihilates every affine function of $a$. This proves $J\le C M\sqrt\eta$, and (3)–(4) prove (1).

All estimates are on a single spatial box. To use (1) in a limit it suffices that the finitely many listed traces converge. One can pass their errors against any chosen limiting affine function by allowing arbitrarily small slack. The new bound is useful when both the variance budget and the upper bound for the earlier trace are available, as in [the inverse-logarithm application](WILSON_INVERSE_LOG.md).
