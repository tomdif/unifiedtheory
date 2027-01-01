# A nearly linear posterior mean in the Wilson section

28 December 2026 (New York) · Proof for review · [Two-sided comparison](WILSON_TWO_SIDED_SMOOTHED_HESSIAN.md) · [Projection law](WILSON_LOG_PROJECTION_LAW.md)

## 1. Exteriors and a restricted joint law

Use the [relative log section](WILSON_RELATIVE_COULOMB_GUIDE.md) and the [observation domain](WILSON_SMOOTHED_WILSON_DOMAIN.md). There is a set of exteriors of probability $1-O(B^{-\infty})$ such that uniformly on this set,
$$
     \Pr(\mathscr A^c\mid F^c)+
           \Pr(\mathscr A,\ z\notin\mathcal Z_Y^{1/2}\mid F^c)
                                                   =O(B^{-\infty}).   \tag{1}
$$
Here $\mathscr A$ is representability in the relative section, $F$ the free links, and the superscript on $\mathcal Z_Y$ halves both allowances in its definition in the coordinate $u=C_\kappa(\kappa z-q_\partial)$. Indeed [the observation probability proof §1](WILSON_SMOOTHED_WILSON_DOMAIN.md#1-the-observation-domain) uses bounds little-oh of each allowance and gives (1) after averaging. Use as threshold the square root of the supremum of the averaged left side at that $B$ over the permitted geometries, plus $e^{-B}$. Markov's inequality gives both statements. All such exteriors have successful boundary choices for large $B$.

At any of these fixed exteriors write $\mathbb E_*$ for expectation on the section with observation, restricted to $z\in\mathcal Z_Y$ and normalized. Thus $z$ has the restricted marginal of [the smoothed convexity calculation](WILSON_SMOOTHED_WILSON_CONVEXITY.md), and at every $z$ the posterior $\mu_z$ is unchanged. Put
$$
    C=C_\kappa,\quad J=\kappa\Delta C,\quad
    S=(\Delta C)^{1/2},\quad A_0=(\kappa C)^{1/2},\qquad
                    \delta=B^{-1/1000}.
$$
These are commuting operators on $\mathcal H$. We use three centered vectors
$$
 \begin{aligned}
    Z&=J^{1/2}(z-\mathbb E_* z),\\
    T&=C^{-1/2}(X-\bar X(z)),\qquad \bar X(z)=\mathbb E_{\mu_z}X,\\
    U&=\Delta^{1/2}(X-\mathbb E_* X).
 \end{aligned}
$$
All vector norms now use the Euclidean structure of $\mathcal H$. The spatial norm $|a|_1$ of the earlier calculation is not used for distances in $Z$.

## 2. Response estimate

We have the identity and bounds
$$
   \boxed{\begin{aligned}
        U&=S T+A_0 Z+R_0(Z),\qquad S^2+A_0^2=1,\\
        \mathbb E_* R_0(Z)&=0,\qquad
            \operatorname{Lip}(R_0)\le C_1\delta,\qquad
                    \|\operatorname{Cov}_*(R_0)\|_{\rm op}\le C_2\delta^2 .
   \end{aligned}}                                                     \tag{2}
$$
Define $R_0=\Delta^{1/2}(\bar X(z)-\mathbb E_* X)-A_0 Z$. Differentiate the full density prior to restricting $z$. Gaussian observation gives
$$
          \nabla_z\bar X(z)=\kappa\operatorname{Cov}_{\mu_z}(X)
                           =1-\kappa^{-1}\Psi''(z).
$$
For the leading term $J$, the response $1-\kappa^{-1}J$ is $\kappa C$. Thus $\Delta^{1/2}(\kappa C)J^{-1/2}=A_0$. For the error use precisely [the stronger factorization (1)](WILSON_TWO_SIDED_SMOOTHED_HESSIAN.md#1-a-stronger-norm-on-the-error):
$$
       \nabla_Z R_0=-\kappa^{-1}\Delta^{1/2}D_* E_z D_* J^{-1/2}
                    =-\Delta C\,E_z\,A_0 .
$$
Both outer factors are contractions, so $\|\nabla_Z R_0\|_{\rm op}\le C_1\delta$. Convexity gives the Lipschitz bound along every chord and the lower curvature $1-C_1\delta$ in $Z$ gives the covariance estimate by Poincaré in each unit direction. This is why the extra $D_*$ factors in the two-sided estimate are useful.

## 3. Score and covariance on the two levels

For either $Z$ with its restricted marginal or $T$ at fixed $z$, denote the corresponding vector by $V_0$ and its smooth negative log density inside the support by $H_0$. Write $s=\delta$ in the former case, $s=B^{-9/10}$ in the latter. Uniformly,
$$
 \begin{aligned}
       \|\nabla^2 H_0-1\|_{\rm op}&\le C_3 s,\qquad
           \|\operatorname{Cov}(V_0)-1\|_{\rm op}\le C_4 s,\\
         r_0&=\nabla H_0-V_0,\qquad
           |\mathbb E r_0|=O(B^{-\infty}),\qquad
            \|\operatorname{Cov}(r_0)\|_{\rm op}\le C_5 s^2 .
 \end{aligned}                                                       \tag{3}
$$
For $T$ these were proved in [the score calculation](WILSON_REVERSE_QUADRATIC_SCORE.md#1-estimate-in-centered-coordinates). For $Z$ the Hessian bound follows by conjugating the two-sided comparison by $J^{-1/2}$. Use a smooth cutoff equal to one on the half-allowance region and zero before the boundary of the full region. As in [the posterior construction](WILSON_PINNED_WILSON_MOMENTS.md#2-the-mean-stays-away-from-the-boundary-of-the-section), take a product of smooth cutoffs in the individual segment and point inequalities for $u$, using squared norms. The failure probability is $O(B^{-\infty})$ by (1), and all derivative bounds needed here are polynomial since the linear transformations, their inverses, the number of constraints and their inverse allowances are polynomial. Both support diameters in centered coordinates are polynomial. The score in $Z$ before centering is obtained from $\nabla_z\Psi=\kappa(z-\bar X(z))$ by the constant coordinate change, and hence is polynomially bounded as well.

Integration by parts through this cutoff gives $|\mathbb E\nabla H_0|=O(B^{-\infty})$ since there is no boundary term. The input vector itself is centered. The curvature estimate gives a Poincaré constant at most $(1-C_3s)^{-1}$, so applying it to components of $r_0$ gives the asserted covariance bound for the defect. Finally integrate in any unit direction $e$ against the reading $e^* V_0$ with the same cutoff. The result is
$$
      \operatorname{Var}(e^* V_0)
                  +\operatorname{Cov}(e^* V_0,e^* r_0)
                               =1+O(B^{-\infty}).
$$
The variance is bounded by Poincaré, so the covariance is $O(s)$. This proves (3) for $Z$.

For later use, $\|\operatorname{Cov}_*(U)-1\|_{\rm op}\le C_6\delta$. Indeed the $T$ part of (2) is orthogonal to any function of $Z$ by conditional centering. Use (3), $S^2+A_0^2=1$, and Cauchy with the covariance bound in (2). All these estimates also hold at a single successful exterior satisfying (1) with the corresponding uniform error convention.

