# Holding the later tests fixed in a Gaussian interpolation of Wilson logs

29 December 2026 · Proof for review · [Covariances](WILSON_SMOOTH_LINK_SHELLS.md) · [Density](WILSON_TRANSVERSE_WILSON_SCORE.md) · [Error iteration](WILSON_FUTURE_ERROR_ESTIMATE.md)

## 1. Identity

In the interior of the open chart use $Y_s=M_s a+\eta_s$ with the auxiliary Gaussian variables of [the shell construction (4)](WILSON_SMOOTH_LINK_SHELLS.md#3-an-auxiliary-gaussian-family). The interaction force $F^{\rm ex}(a)$ is the ambient log derivative in [the score calculation (3)](WILSON_TRANSVERSE_WILSON_SCORE.md#3-exact-internal-integration-by-parts). Use $\mathbb E_\mathcal E$ for conditional expectation given external links, including integration over all the auxiliary Gaussians. Take polynomial observations of the form
$$
                 h_s(Y_s)\,\mathcal W,\qquad
       \mathcal W=W(Y_{t_1},\ldots,Y_{t_j}),\qquad s\le t_i.
$$
The factors may be components of vectors or tensors. All dependence on $s$ is in $h_s$ and the Gaussian joint law. We require the later test to be fixed during the differentiation. In particular, if it already contains any earlier parameters from nested integrals, those are held fixed. Assume the relevant stencils for $Y$ and the columns of $\dot C_s$ have interior support, including every column based at an argument of $h_s$. The roles of the walls are specified in §3 below.

For each open interpolation interval and $s<\min_i t_i$,
$$
 \boxed{\displaystyle
 \frac{d}{ds}\mathbb E_\mathcal E[h_s(Y_s)\mathcal W]
  =\mathbb E_\mathcal E\left[
    \left(\dot h_s-\tfrac12\dot C_s:\nabla^2 h_s+
                   \nabla h_s\,\dot C_s F^{\rm ex}(a)\right)(Y_s)
                                                     \mathcal W\right]
                 +O_p(B^{-\infty}).}                                \tag{1}
$$
Only the functions $h_s$ and their derivatives in parentheses are evaluated at $Y_s$. The force in this formula still uses $a$. The dot on $h_s$ differentiates only its coefficients. The notation $\nabla h_s$ denotes a row derivative, a Jacobian for vector outputs. The result holds with empty later list. It integrates up to equality of the times by continuity of Gaussian moments for continuous coefficients.

## 2. Proof

Write $\nabla_i$ for a derivative in the $i$th later array and $\nabla$ in the current one. From (1) of the shell construction, $\dot C_s=-\dot M_s C$. Direct differentiation of the joint Gaussian moments at fixed $a$ gives the following extra terms beyond $\dot h_s$:
$$
 \begin{aligned}
 &\nabla h_s\,\dot M_s a\,\mathcal W,\\
 &\tfrac12\big((2M_s-1)\dot C_s\big):\nabla^2 h_s\,\mathcal W,\\
 &\sum_i \nabla h_s\,\dot C_s M_{t_i}(\nabla_i W)^* .
 \end{aligned}
$$
Indeed the current covariance is $M_s(1-M_s)C$ and the current-later block is $C_s M_{t_i}$. The two appearances of each off-diagonal block remove the factor $1/2$ in the last line. This calculation follows by differentiating pairings and applies to singular joint laws.

Now $\dot M_s a=-\dot C_s d^*d a$ at the relevant rows. Apply [the internal integral identity (4)](WILSON_TRANSVERSE_WILSON_SCORE.md#3-exact-internal-integration-by-parts) in each column of $\dot C_s$ to the first term, with the corresponding component of $\nabla h_s$ times $\mathcal W$ as the tested function. Its expectation becomes the sum of expectations of
$$
 \begin{aligned}
    &\nabla h_s\,\dot C_s F^{\rm ex}(a)\,\mathcal W,\\
    &-(M_s\dot C_s):\nabla^2 h_s\,\mathcal W,\\
    &-\sum_i \nabla h_s\,\dot C_s M_{t_i}(\nabla_i W)^* .
 \end{aligned}
$$
The last lines in the two displays cancel exactly. The Hessian terms leave $-\tfrac12\dot C_s:\nabla^2h_s$ since the multipliers commute. This proves (1). Thus recursive use on an earlier force in a product introduces no derivative of any later factor.

## 3. Integrated error equation

Use any vector polynomial $F_s$ with $F_0=F^T$, the polynomial at time zero from [the finite expansion](WILSON_SHORT_GHOST_CYCLES.md). Let
$$
 \begin{aligned}
 R_s&=\dot F_s-\tfrac12\dot C_s:\nabla^2F_s+\nabla F_s\,\dot C_s F_s,\\
 E_s&=F^{\rm ex}(a)-F_s(Y_s),\qquad
                   K_s=\nabla F_s(Y_s)\,\dot C_s .
 \end{aligned}
$$
In this notation $R_s$ is a deterministic polynomial and $E_s,K_s$ are evaluated variables. For a fixed test $\mathcal W$ at times at least $t$, (1) gives
$$
 \begin{aligned}
   \mathbb E_\mathcal E[E_t\mathcal W]
    =\mathbb E_\mathcal E[E_0\mathcal W]
       -\int_0^t\mathbb E_\mathcal E[
                       (R_s(Y_s)+K_s E_s)\mathcal W]\,ds
                   +O_p(B^{-\infty}).                               \tag{2}
 \end{aligned}
$$
This is a weak equation with an exact error term. It does not bound the absolute moments of $E_t$ by those of $E_0$. In its last product one can hold $K_s\mathcal W$ fixed and apply (2) at time $s$ to each component of $E_s$. Only products of successively earlier matrices need to be bounded. This feature will let us stop after a fixed number of insertions.

The only size requirements at this step are fixed degrees, polynomial coefficient sizes, polynomially many indices and time intervals of length at most $O(\log(2B))$. Use continuous coefficients that are piecewise continuously differentiable. Smooth chart cutoffs can be kept everywhere on both sides of (1)–(2) and then dropped at negligible cost. When considering the exact force outside a cutoff use a larger smooth cutoff and extend by zero, as in the score calculation. Derivatives and moments involved in differentiating cutoffs have polynomial bounds. The initial closed equation is used only at rows far enough from the walls to include the supports of the currents, all fixed further insertions and their tests. No formula applied to the exact force requires a truncated column at the wall.

