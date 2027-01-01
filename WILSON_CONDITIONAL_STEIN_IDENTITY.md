# A conditional integration by parts estimate for the unsmoothed Wilson field

28 December 2026 (New York) · Proof for review · [Response estimates](WILSON_POSTERIOR_MEAN_RESPONSE.md) · [Diffusion generator](WILSON_MODE_GENERATOR_RESIDUAL.md)

## 1. Statement

Work at any good exterior as in [the posterior mean calculation §1](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law). Use the actual conditional law and the section event $\mathscr A$. For a bounded reading $g$ invariant at $I$ and smooth in the free variables, let $g_Y(X)$ be its expression on the section and write $d g_Y=\nabla_{\mathcal H}g_Y$. Define
$$
    e_g^2=\mathbb E_F[{\bf1}_{\mathscr A}|d g_Y|^2],\qquad
                        H_g=\|g\|_\infty,\qquad \delta=B^{-1/1000}.
$$
Then in Euclidean norm on $\mathcal H$,
$$
   \boxed{\displaystyle
    \left\|\operatorname{Cov}_F(\Delta^{1/2}X,g)
           -\Delta^{-1/2}\mathbb E_F[{\bf1}_{\mathscr A} d g_Y]\right\|
                \le C_1\delta m\,e_g+O(B^{-\infty})H_g .}             \tag{1}
$$
Here the matrix $\Delta$ is the relative spatial Laplacian, and the section coordinate $X$ is set to zero on failure. The test need not depend just on the low modes. The only cost of its derivative in (1) is a mean squared norm. The proof uses $C=C_\kappa$, $J=\kappa\Delta C$, $A_0=(\kappa C)^{1/2}$ from the response estimates.

## 2. A useful integration rule

At either centered variable $V_0$ from [the score bounds (3)](WILSON_POSTERIOR_MEAN_RESPONSE.md#3-score-and-covariance-on-the-two-levels), take $s$ as there, namely $B^{-9/10}$ on the posterior, $\delta$ on the marginal. For smooth bounded scalar $q$ in these variables,
$$
 \left\|\mathbb E[V_0 q]-\mathbb E\nabla q\right\|
        \le C_2 s\,(\mathbb E|\nabla q|^2)^{1/2}
                                 +O(B^{-\infty})\|q\|_\infty .         \tag{2}
$$
In fact integrate by parts with the cutoff there against $q-\mathbb E q$. Removing the cutoff from its derivative pairing costs at most $O(B^{-\infty})(\mathbb E|\nabla q|^2)^{1/2}$ by Cauchy. The cutoff derivative and the error on the score term cost $O(B^{-\infty})\|q\|_\infty$. For the remaining difference $\operatorname{Cov}(r_0,q)$ apply the operator covariance bound on $r_0$ and Poincaré on $q$. This proves (2) with no factor from the dimension.

## 3. Putting the two levels together

First work under the restricted joint law $\mathbb E_*$ of the response estimates. For the fixed posterior write $\bar g(z)=\mathbb E_{\mu_z}g_Y$ and $e(z)^2=\mathbb E_{\mu_z}|d g_Y|^2$. In the posterior coordinates $T=C^{-1/2}(X-\bar X(z))$, the gradient of the reading is $C^{1/2}d g_Y$. Thus (2) gives
$$
  \operatorname{Cov}_{\mu_z}(X,g_Y)
       = C\mathbb E_{\mu_z}d g_Y+e_1(z),\qquad
   \|e_1(z)\|\le C_3 B^{-9/10}\kappa^{-1}e(z)+O(B^{-\infty})H_g.
$$
The Gaussian observation identity gives **exactly**
$$
           \nabla_z \bar g=\kappa \operatorname{Cov}_{\mu_z}(X,g_Y).
$$
It follows that $\|\nabla_z \bar g\|\le C_4 e(z)+O(B^{-\infty})H_g$. The density ratio of the restricted $X$ marginal relative to the original conditional law on the section is bounded by $1+O(B^{-\infty})$ since the observation was restricted by an event of this probability deficit. Therefore $\mathbb E_*e(z)^2\le(1+O(B^{-\infty}))e_g^2$. In the centered marginal coordinate $Z=J^{1/2}(z-\mathbb E_* z)$ we have
$$
    (\mathbb E_*|\nabla_Z\bar g|^2)^{1/2}
        +\sqrt{\operatorname{Var}_*\bar g}
              \le C_5 m e_g + O(B^{-\infty})H_g
$$
by $\|J^{-1/2}\|_{\rm op}\le C_6 m$ and the marginal Poincaré inequality.

Now apply total covariance on the restricted law:
$$
 \begin{aligned}
   \operatorname{Cov}_*(\Delta^{1/2}X,g_Y)
    &=\Delta^{1/2}\mathbb E_*\operatorname{Cov}_{\mu_z}(X,g_Y)
                 +A_0 \mathbb E_*[Z\bar g]+\operatorname{Cov}_*(R_0,\bar g).
 \end{aligned}
$$
Use [the response formula (2)](WILSON_POSTERIOR_MEAN_RESPONSE.md#2-response-estimate) for this identity and for the last term, of norm at most $C_7\delta m e_g+O(B^{-\infty})H_g$. Use (2) of the present note on the middle term and then the formula for $\nabla_z\bar g$. Up to the same error, the first two terms sum to
$$
     \left(\Delta^{1/2} C+A_0 J^{-1/2}\kappa C\right)
           \mathbb E_* d g_Y=\Delta^{-1/2}\mathbb E_* d g_Y .
$$
Indeed $A_0 J^{-1/2}=\Delta^{-1/2}$ and $\Delta C+\kappa C=1$. The errors from $e_1$ are bounded by $C_8(1+m\kappa)B^{-9/10}\kappa^{-1} e_g+O(B^{-\infty})H_g$, which fit the indicated bound.

Finally remove the section and observation restrictions from the covariance, keeping $X=0$ on section failure. This costs $O(B^{-\infty})H_g$ using polynomial support size in log coordinates. Replace $\mathbb E_* d g_Y$ by $\mathbb E_F[{\bf1}_{\mathscr A}d g_Y]$ using Cauchy on the omitted set and normalization, at cost $O(B^{-\infty}) e_g$ even after $\Delta^{-1/2}$. This proves (1).

