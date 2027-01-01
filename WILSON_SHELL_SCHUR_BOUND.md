# A Schur complement bound for the extra Wilson links

28 December 2026 (New York) · Proof for review · [Observation law](WILSON_STARTING_LINK_OBSERVATION.md) · [Consequences](WILSON_STARTING_LINK_COMPACTNESS.md)

## 1. A comparison form including the pins

Use the [joint conditional density and observation](WILSON_STARTING_LINK_OBSERVATION.md). In the interior of $\mathcal Z$, write $\Psi(z,R)$ for minus the log marginal density, ignoring the domain indicator. Derivatives refer to the smooth positive density given by integrating $X$ on the fixed domain $\mathcal D$, also defined in a neighborhood of $\mathcal Z$. For a direction $(v,r)$ of $(z,R)$ put
$$
 \begin{aligned}
       q_r&=d_1^*d_T r,\qquad C=(\Delta+\kappa)^{-1},\quad J=\kappa\Delta C,\\
       a&=C(\kappa v-q_r),\\
       Q(v,r)&=\|d_1a+d_T r\|^2+\kappa\|a-v\|^2+\langle r,P r\rangle .
 \end{aligned}
$$
This is the minimum of the displayed quadratic in the inner link field $a\in\mathcal H$, by the normal equation. There are absolute constants $c_1,c_2>0$ with
$$
   c_1(\langle v,Jv\rangle+\|r\|^2)\le Q(v,r)
                      \le c_2(\langle v,Jv\rangle+\|r\|^2),\qquad
               |a|_1^2=\|d_1a\|^2\le C_1 Q(v,r).                   \tag{1}
$$
Indeed the pins give $\langle r,P r\rangle\ge\|r\|^2$, and $\|d_T r\|\le C_2\|r\|$ by bounded incidence. Use the triangle inequality to bound $|a|_1$. The minimum of $\|d_1 x\|^2+\kappa\|x-v\|^2$ in $x$ is $\langle v,Jv\rangle$. This proves the lower bound. Evaluate the full expression at that latter minimizer $\kappa C v$ for the upper bound, using $P\preceq3$.

The comparison of actual curvature to this quadratic is
$$
       \boxed{\displaystyle
      |\Psi''(z,R)[(v,r),(v,r)]-Q(v,r)|
                                \le C_3 B^{-1/1000} Q(v,r).}         \tag{2}
$$
It holds uniformly on the joint convex domain at every successful exterior. In particular the unsmoothed boundary coordinates keep a strictly positive coefficient in the scaled log variables.

## 2. Moving the integration direction

Let $H(X,z,R)$ be the joint negative log density in [the density formula (1)](WILSON_STARTING_LINK_OBSERVATION.md#1-the-joint-law) plus $\kappa\|X-z\|^2/2$. Use posterior expectations at fixed $(z,R)$ and normalize $Q(v,r)=1$. All directions are polynomially bounded by (1), the inner relative Poincaré bound $\Delta\succeq c m^{-2}$ and $J^{-1}=\Delta^{-1}+\kappa^{-1}$. With $w=(0,v,r)$, $a_0=(a,0,0)$, the marginal second derivative is $\mathbb E H''[w,w]-\operatorname{Var}(H'[w])$. Up to an error $O(B^{-\infty})$ we can replace $w$ in this expression by $w+a_0$. Indeed
$$
    \operatorname{Cov}(H'[a_0],H'[t])=
                  \mathbb E H''[a_0,t]+O(B^{-\infty})
                             \qquad(t=w,\ a_0)
$$
by integration by parts in $X$ with the [posterior cutoff](WILSON_PINNED_WILSON_MOMENTS.md#2-the-mean-stays-away-from-the-boundary-of-the-section). The omitted terms have polynomial size times a uniformly arbitrary-power small probability. The directions are fixed for this calculation. This is the same cancellation as in [the marginal identity](WILSON_SMOOTHED_WILSON_HESSIAN.md#1-exact-curvature-comparison-up-to-the-restriction-error).

For the joint quadratic part the derivative along $w+a_0$ is constant as a function of $X$ since $(\Delta+\kappa)a=\kappa v-q_r$. Its second derivative is $Q(v,r)$. It remains to bound
$$
   \mathbb E\big(W_{XX}[a,a]+2W_{XR}[a,r]+W_{RR}[r,r]\big)
                  -\operatorname{Var}\big(W_X[a]+W_R[r]\big),        \tag{3}
$$
where subscripts denote derivatives of the nonlinear remainder in the density.

## 3. Cancellation in the interior and control on the layer

At fixed $R$ both $W_X$ and $W_{XX}$ are the inner nonlinear derivatives with the given successful tangential data. From [the two-sided curvature bound (1)](WILSON_TWO_SIDED_SMOOTHED_HESSIAN.md#1-a-stronger-norm-on-the-error) and [the marginal identity](WILSON_SMOOTHED_WILSON_HESSIAN.md#1-exact-curvature-comparison-up-to-the-restriction-error), with observation direction $v'=(\Delta+\kappa)a/\kappa$,
$$
   \left|\mathbb E W_{XX}[a,a]-\operatorname{Var}(W_X[a])\right|
                          \le C B^{-1/1000}|a|_1^2+O(B^{-\infty}).
$$
Indeed $\kappa C v'=a$ and the stronger error norm there is $|a|_1^2$. All the estimates are deterministic for the indicated tangential norm and observation bounds. They do not require the tangential links to have been chosen independently of the exterior.

Use [the strip estimate (8)](WILSON_RELATIVE_COULOMB_OPERATORS.md#3-finite-smoothing-and-spectral-tails) and ordinary relative Poincaré to get
$$
           \|{\bf1}_{E_3}a\|\le C\sqrt m\,|a|_1 .
$$
By [the mixed derivative bounds (2)](WILSON_STARTING_LINK_OBSERVATION.md#1-the-joint-law) and our normalization, the remaining expected Hessians in (3) then cost at most $C h M(1+\sqrt m)$. For the variances, the posterior Hessian is at least $(\Delta+\kappa)/2$ on $\mathcal H$ by [the posterior estimate](WILSON_PINNED_WILSON_MOMENTS.md#1-small-hessian-perturbation). Thus
$$
  \begin{aligned}
       \operatorname{sd}(W_R[r])&\le C hM\kappa^{-1/2}\|r\|,\\
       \operatorname{sd}(W_X[a])&\le C hM\kappa^{-1/2}\|a\|
                                    \le C' hM\kappa^{-1/2} m .
  \end{aligned}
$$
This deliberately coarse pair of estimates suffices for the mixed covariance. The remaining variance terms in (3) cost at most $C h^2 M^2\kappa^{-1}(1+m)$. With $m\le B^{1+1/2000}$, $h=B^{-1}$, $M=B^{1/5000}$ and $\kappa=B^{-1/50}$, both extra costs are $O(B^{-2/5})$. Substitution in (3) and homogeneity give (2).

The positivity uses a pin in every free tangential coordinate. Releasing a further unpinned layer would require controlling a new Schur complement. No such iteration is taken here.

