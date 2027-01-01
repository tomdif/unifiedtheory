# Future tests in the joint interpolation on an actual Wilson chart

29 December 2026 · Proof for review · [Pairings](WILSON_LOW_GHOST_PAIRINGS.md) · [Weak estimate](WILSON_JOINT_WEAK_ESTIMATE.md)

## 1. The identity

Assume an open cube in the Wilson Gibbs specification with the rooted section and bounds of [the low pairings](WILSON_LOW_GHOST_PAIRINGS.md#1-conditional-algebra). Its side is polynomial in $B$. We require smooth cutoffs supported in this chart and equal to one off sets of probability smaller than every inverse power of $B$, with polynomial costs for the derivatives used. Condition on information $\mathcal E$ outside the cube. Use
$$
    Z_s=(Y_s,c_s,\bar c_s),\qquad Y_s=M_s a+\eta_s,\qquad
              \mathbb E[\eta_s\eta_t^t]= C_s M_t\quad (s\le t).
$$
The [real bridge](WILSON_SMOOTH_LINK_SHELLS.md#3-an-auxiliary-gaussian-family) is independent. Apply [the exact functional (1)](WILSON_LOW_GHOST_PAIRINGS.md#1-conditional-algebra) for the odd variables given $a$. Write $\mathbb J_\mathcal E$ for the combined conditional expectation with these rules. The smooth cutoff is understood on the Wilson variables.

Let $V$ be [the bare joint interaction (3)](WILSON_JOINT_LOCAL_FLOW.md#2-bare-functions-and-finite-polynomials) on the open cube, at $\tau=0$ and at the actual value of $g$, **without** Taylor truncation. Its force is
$$
                 F^{\rm ex}=(\partial V)(a,c_0,\bar c_0).
$$
It includes the one-link Haar term and the bilinear ghost interaction. There is no further log determinant in this force. Derivatives with respect to $a$ use the displayed functions in ambient link coordinates before restricting to the transverse slice.

Take a polynomial $h_s$ and a fixed polynomial $W_+$ of fields $Z_{t_i}$ with $s<t_i$. The order of odd factors is $h_s W_+$. All stencils used in differentiating $h_s$ and in the filters must have interior support, including the $O(2^s)$ neighborhoods of the arguments of $h_s$. Use fixed degrees and numbers of factors and polynomial sizes and counts of coefficients and indices. Then
$$
 \boxed{\displaystyle
 \frac{d}{ds}\mathbb J_\mathcal E[h_s(Z_s)W_+]
   =\mathbb J_\mathcal E\!\left[
     \left(\dot h_s-L_{\dot A_s}h_s+
                 \mathcal D_{\dot A_s}(h_s,F^{\rm ex})\right)W_+
                         \right]+O_p(B^{-\infty}) .}                 \tag{1}
$$
Only the terms depending on $h_s$ on the right are evaluated at $Z_s$. Here $L,\mathcal D$ have [the graded convention (1)](WILSON_JOINT_LOCAL_FLOW.md#1-conventions). The error has arbitrarily high inverse powers in any fixed finite moment over the exterior information. Derivatives are taken on open time intervals, with continuous one-sided values for integration, including at coincident times.

## 2. Proof

First keep the odd pairings at their current times and differentiate only the real dependence. In the conditional integral the determinant in the rooted Wilson density cancels **exactly** against the denominator of the odd functional. What remains in the integrand, apart from the testing factors and cutoff, is proportional to
$$
     \exp(-|da|^2/2-V^b(a))\,
                      \exp(-\bar c_0^t D^*Q(a)c_0)
$$
contracted by the free odd pairings. Other factors at the boundary do not change under the interior variations used below. The free pairings are independent of the integration variable $a$. The real integration by parts in a transverse interior column therefore uses precisely $d^*d a+F^{\rm ex}_x$, including differentiation of the bilinear. One can perform the differentiation first in the finite odd algebra and then restore (1) of the pairing proof. In particular the smallness of the cutoff derivative terms follows after restoring the **normalized** pairings, by their polynomial bounds and the actual Wilson probability of their support. This avoids using the absolute size of the expanded odd exponential in a norm estimate.

Write the contribution of the independent real bridge as in [the real differentiation proof](WILSON_FUTURE_TEST_IDENTITY.md#2-proof). The change of $M_s a$ is $-\dot C_s d^*d a$ on the rows used, since $D^*a=0$. The change of its noise covariance gives the current block $(2M_s-1)\dot C_s$ and current-later blocks $\dot C_s M_{t_i}$. Integrating the mean term by parts in columns of $\dot C_s$ subtracts $2M_s\dot C_s$ from the current covariance block and cancels the current-later terms, leaving $-L_{\dot C_s}h_s$ and the cross term with $F^{\rm ex}_x$. These are even derivatives so reordering signs do not occur.

Next differentiate only the free odd pairing times, keeping the tilt at time zero. For $s>0$ the current-current and current-zero blocks change by the negative of the odd block of $\dot A_s$. Every current-later block is independent of $s$ on this interval, since it is evaluated at the later time. The current-current term gives the odd part of $-L_{\dot A_s}h_s$. For the cross term write the factors in the order
$$
                h_s\,e^{-\bar c_0^t D^*Q(a)c_0}\,W_+ .
$$
This uses evenness of the tilt. Differentiating its pairings with $h_s$ gives the negative cross term from (1) of the joint flow. A left derivative of the exponential brings a further minus sign and the corresponding component of $F^{\rm ex}$. Thus the term left inside the expectation, after restoring the tilt, is exactly the odd part of $\mathcal D_{\dot A_s}(h_s,F^{\rm ex})W_+$. The denominators do not depend on the pairing times and the open $\dot G_s$ agrees with its infinite stencil here. This proves (1). This argument uses either differentiation of the finite Wick expansion or the fact that the second-order pairing operators commute. It applies for both parities of $h_s$ and $W_+$.

The bounds of [the low pairing proof](WILSON_LOW_GHOST_PAIRINGS.md#3-applying-the-estimates-to-products) and polynomial upper bounds on all real factors and coefficient derivatives justify the endpoint passage. For instance at $s\downarrow0$ the current ghost has exactly the pairings of the time-zero variable with all slots, and $Y_s$ tends to $a$ in moments. At any later-time equality the values from below are also the required joint moments.

## 3. Earlier force iterations

Let $F_s$ be the polynomial force through fixed order $N$ at $\tau=0$, now evaluated at $g=1/B$. For each component use
$$
 \begin{aligned}
 E_s &= F^{\rm ex}-F_s(Z_s),\\
 R_s &= \dot F_s-L_{\dot A_s}F_s+\mathcal D_{\dot A_s}(F_s,F_s),\\
 (K_s E)_k &=\mathcal D_{\dot A_s}(F_{s,k},E)(Z_s).
 \end{aligned}
$$
The second line is a polynomial, separate from the covariance notation of the pairing proof. The action on columns in the third line is with $E_j$ to the **right** of the differentiated component. For a fixed later test at times at least $t$, integrate (1) in an individual component to obtain
$$
 \mathbb J_\mathcal E[E_t W_+]
   =\mathbb J_\mathcal E[E_0 W_+]
     -\int_0^t\mathbb J_\mathcal E[
                      (R_s(Z_s)+K_s E_s)W_+]\,ds
                         +O_p(B^{-\infty}).                          \tag{2}
$$
Indeed $F^{\rm ex} W_+$ has unchanged moments on the integration interval since its slots use only time zero and the specified fixed later times. The residual has only powers strictly above $N$ by [the polynomial equations (6)](WILSON_JOINT_LOCAL_FLOW.md#2-bare-functions-and-finite-polynomials).

To iterate (2) move the single component of $E_s$ to the far left by graded commutativity. The resulting sign is determined by the parities of that component and the factors passed. Now every other factor has time at least $s$. Hold them fixed in the next application of (2). This gives nested products with a fixed sequence of species and time order, and no derivatives of later factors. Absolute estimates after the pairing substitutions are insensitive to the signs. This also applies when the initial test row contains the derivative of a marked polynomial, with the same convention for moving the single error component to the left.

