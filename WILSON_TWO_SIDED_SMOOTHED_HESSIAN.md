# Two-sided comparison for the smoothed Wilson Hessian

28 December 2026 (New York) · Proof for review · [Quadratic scores](WILSON_REVERSE_QUADRATIC_SCORE.md) · [Response of the mean](WILSON_POSTERIOR_MEAN_RESPONSE.md)

## 1. A stronger norm on the error

Use the [smoothed density notation](WILSON_SMOOTHED_WILSON_HESSIAN.md), $B=\sqrt b$, $B\le m\le B^{1+1/2000}$, $h=1/B$, $\kappa=B^{-1/50}$ and $C=C_\kappa=(\Delta+\kappa)^{-1}$ acting on $\mathcal H$. Write
$$
      J=\kappa\Delta C,\qquad D_*=\kappa C\Delta^{1/2},\qquad
                   \delta=B^{-1/1000}.
$$
Here $J$ is a precision operator on the slice, unrelated to the potential inverse in the construction of frames. For every successful exterior and all $z$ in [the convex observation domain](WILSON_SMOOTHED_WILSON_DOMAIN.md#1-the-observation-domain), we have
$$
        \boxed{\ \Psi''(z)=J+D_* E_z D_*,\qquad
                        \|E_z\|_{\rm op}\le C_0\delta .\ }             \tag{1}
$$
In particular $(1-C_0\delta)J\preceq\Psi''\preceq (1+C_0\delta)J$ since $D_*^2=J(\kappa C)\preceq J$. The more precise (1) keeps extra decay at high spatial frequencies.

## 2. Matching the variance contribution

Fix $v\in\mathcal H$, $a=\kappa C v$, and apply [the reverse quadratic estimate (1)](WILSON_REVERSE_QUADRATIC_SCORE.md#1-estimate-in-centered-coordinates) to $Q=S_3'(X,Y)[a]$. In its centered coordinates, up to a constant,
$$
     Q=\tfrac12 y^*D y+g^* y,\qquad
      D=C^{1/2}D_a C^{1/2},\quad
                   g=C^{1/2} T_3[L,a,\cdot],
        \qquad L=(\mathbb E_{\mu_z}X,Y).
$$
Use the restriction to $\mathcal H$ of the forms in [the Taylor expansion](WILSON_SMOOTHED_WILSON_HESSIAN.md#2-taylor-notation). As in [the variance upper bound](WILSON_RELATIVE_VARIANCE_CORRECTION.md#3-an-upper-bound-for-the-score-variance),
$$
   \|D\|_{\rm HS}\le C_1\kappa^{-1}\|a\|,\qquad
          |g|\le C_1 \omega \sqrt{E(a)},\qquad
       E(a)=\|a\|^2+m^2 |a|_1^2,\quad\omega=O(B^{-1/500}).
$$
Hence
$$
      \operatorname{Var}(Q)=
          \tfrac12\operatorname{Tr}(C D_a C D_a)
              +O\big(B^{-9/10}\kappa^{-2}+\omega^2\big)E(a).
$$
The estimates there for the variance of $W'[a]-hQ$ and its covariance with $hQ$ are absolute. Consequently
$$
     \operatorname{Var}_{\mu_z}(W'[a])=
          \tfrac{h^2}2\operatorname{Tr}(C D_a C D_a)+
                                          O(h^2 B^{-1/250}) E(a) .   \tag{2}
$$

## 3. From the scalar comparisons to (1)

The expectation bound in [the same calculation §2](WILSON_RELATIVE_VARIANCE_CORRECTION.md#2-expectation-of-the-second-derivative) is already two-sided. From (2), [the smoothed identity (1)](WILSON_SMOOTHED_WILSON_HESSIAN.md#1-exact-curvature-comparison-up-to-the-restriction-error) and [the cancellation with absolute error](WILSON_FLAT_LOOP_DETERMINANT.md#3-removing-the-puncture),
$$
   |(\Psi''-J)[v,v]|
     \le C_2(h\omega/m+h^2 B^{-1/250}+h^2 B^{-1/100}) E(a)
              +O(B^{-\infty})\|v\|^2.
$$
By the relative eigenvalue bound $E(a)\le C_3 m^2 |a|_1^2$. Also $\|v\|\le(1+16/\kappa)\|a\|\le C_4 m\kappa^{-1}|a|_1$. Thus even the last term can be taken relative to $|a|_1^2$. Since $hm\le B^{1/2000}$, the right side is at most $C_5\delta |a|_1^2=C_5\delta\|D_*v\|^2$. The positive matrix $D_*$ is invertible on $\mathcal H$ at every finite volume. Conjugating by $D_*^{-1}$ proves (1).

