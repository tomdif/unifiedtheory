# Moments of the spatial change of a smoothed curl on a rough Wilson chart

29 December 2026 · Proof for review · [Weak iteration](WILSON_WEAK_FLOW_ITERATION.md) · [Reflection step](WILSON_COLOR_GRAM_REFLECTION.md)

## 1. Result

Use the chart hypothesis (1) of [the higher iteration](WILSON_WEAK_FLOW_ITERATION.md#1-assumptions-on-the-working-cube) with parameters there. Put $H_*=2^T\le C B^{2-\sigma}$, $1\le r=2^t\le H_*$ and $A=B^\omega$. In the statements below $A$ may be decreased to any deterministic upper bound $\ge1$ on the scaled log and primitive sup norms on the main chart event. We keep the larger cutoffs in integrations, since contributions from outside that event are negligible. For one face direction and color take the row
$$
               Z(x)=r^2\big((d M_t x)_{f}-(d M_t x)_{f'}\big),
                   \qquad \operatorname{dist}(f,f')\le C r ,
$$
where $f'$ is a translate. All stencils are in the interior with the fixed margins previously specified. Then
$$
          \boxed{\displaystyle
                \|Z(a)\|_p\le C_p\big(1+A(r/H_*)^3\big).}            \tag{1}
$$
The constant may depend on $\sigma$ and fixed margins. We have not assumed a uniform bound on either of the two smoothed curls individually.

## 2. Coefficient estimates

Apply the [interpolation identity](WILSON_FUTURE_TEST_IDENTITY.md#1-identity) at $s\le T$ with $u=2^s$. The covariance term for the single row is nonnegative and
$$
    \int_0^T Z\dot C_s Z^*\,ds=Z C_T Z^*\le Z C Z^*\le C'             \tag{2}
$$
by the curl projection and $r^4\|M_t\|_2^2\le C$. Also by [the cancellation of the first two moments in (2)](WILSON_BEYOND_ROOT_PRODUCTS.md#1-gaussian-comparison-for-smooth-curls),
$$
       \|Z\dot C_s\|_1\le C D(u,r),\qquad
   D(u,r)=\min(u^4/r,r^2 u),\qquad
       \int_0^T D(u,r) u^{-3}\,ds\le C .                            \tag{3}
$$
This step only uses the compact kernels. The estimate holds by summing the bounds for the two rows. For the late-time value, on the main event (1) of the higher iteration gives
$$
        |Z(M_T a)|\le C A (r/H_*)^3 .
$$
Indeed $\partial^2 M_T a$ has size $C A/H_*^3$ by moving the third difference onto $M_T$ using $a=d^*\Psi$. Take the difference of curls on a path of length $O(r)$ and use the absolute row bound on $M_t$. The noise in $Z(Y_T)$ has bounded moments by the same covariance estimate as (2). The additional factor $r/H_*$ in the deterministic bound is the reason for measuring a spatial difference.

## 3. Moment propagation

Take an even $p\ge2$ and set $U=\sup_{0\le s\le T}\|Z(Y_s)\|_p$, a finite deterministic number by the entry estimates. In (1) of the interpolation proof take $h(x)=Z(x)^p$. For $m(s)=\mathbb E Z(Y_s)^p$ we have
$$
 m'(s)=-\tfrac12 p(p-1)(Z\dot C_s Z^*)\,\mathbb E Z(Y_s)^{p-2}
     +p\,\mathbb E[ Z(Y_s)^{p-1} Z\dot C_s F^{\rm ex}(a)]
                                      +O(B^{-\infty}).
$$
Replace $F^{\rm ex}$ by $F_s(Y_s)$ using [the weak bound (3)](WILSON_WEAK_FLOW_ITERATION.md#3-weak-estimate-with-a-specified-test-norm) with the row $Z(Y_s)^{p-1}Z\dot C_s$. Its absolute sum has $L^{p'}$ norm at most $C D(u,r) U^{p-1}$. Thus no factor $A^{p-1}$ occurs. For the main force use Hölder with the same exponents and the size estimate (2) there. The second term in the last display is bounded in absolute value, up to negligible errors, by
$$
 C_p D(u,r) U^{p-1}
             \left(B^{-\chi}u^{-3}+B^{-12}+B^{-2+2\omega}H_*^{-3}\right).
$$
Its integral costs at most $C'_p U^{p-1}$ since $D(u,r)\le H_*^3$, $H_*\le C B^{2-\sigma}$ and (3) holds. Integrate backwards from $T$ and use (2). With $H=1+A(r/H_*)^3$ we obtain
$$
                    U^p\le C_p(H^p+U^{p-2}+U^{p-1}+1).
$$
If $U\ge H\ge1$, then $H^p\le H U^{p-1}$, giving $U\le C'_p H$. The other case is immediate. Since $Y_0=a$, this proves (1) at the indicated orders and hence at all fixed orders. A finite combination with uniformly bounded coefficients, including the changes among the four incident bases of a face orientation, satisfies the corresponding bound by the triangle inequality.

