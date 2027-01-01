# Gaussian smoothing with a free layer of starting links

28 December 2026 (New York) · Proof for review · [Boundary construction](WILSON_STARTING_LINK_SHELL.md) · [Schur bound](WILSON_SHELL_SCHUR_BOUND.md)

## 1. The joint law

Use [the boundary construction](WILSON_STARTING_LINK_SHELL.md) and the product restriction $(X,R)\in\mathcal D\times\mathcal R$ at a successful exterior of $U'$. Write $d_1$ for the curl from the inner free links $F_-$, $d_\partial$ for the curl of the tangential list, and $d_T r$ for $d_\partial$ applied just to increments of $R$. These take values on all faces of $\Omega_-$. Norms and adjoints use the counting convention. Write $P r=(p_e r_e)_{e\in T'}$ with the pin counts of the boundary construction.

The restricted conditional density in Lebesgue coordinates on $\mathcal H\times\mathbb R^{3|T'|}$ is proportional to the product indicator times
$$
        \exp\left\{-\tfrac12\|d_1 X+d_\partial Y(R)\|^2
                    -\tfrac12\langle R,P R\rangle
                    -\ell(R)-W(X,R)\right\} .                         \tag{1}
$$
Here $\ell$ can contain the constant and linear terms of the pins and irrelevant exterior constants. To verify the formula, use [the relative density (2)](WILSON_RELATIVE_GAUGE_JACOBIAN.md#1-exact-restriction-of-the-conditional-law) for $X$ in $\Omega_-$, keeping **all** its faces. The gauge Jacobian $V(h X)$ depends only on $X$ since the interior gauge action on the tangential layer is trivial. Use the ordinary exponential-coordinate Haar factors for $R$. Each pin has all other links fixed. Its price in the chosen chart is $h^{-2}(1-\operatorname{Re}(\exp(hR_e)V_e))$ with constant $V_e$ within $C h A$ of identity, using cyclic permutation and reversal as needed. Its squared term is $\tfrac12|R_e|^2$ up to a Hessian error $O(h A)$ on the domain. All nonlinear remainders, the difference from this squared term after removal of constants and first derivatives at zero, and the negative log volume factors are in $W$.

At fixed $R$, all $X$ derivatives of $W$ agree with those of [the relative observation construction](WILSON_MASSIVE_CONDITIONAL_CENTER.md#1-two-conditional-variables) with boundary $Y(R)$. In addition
$$
  \begin{aligned}
      \|W_{XX}\|_{\rm op}+\|W_{RR}\|_{\rm op}
                                 +\|W_{XR}\|_{\rm op}&\le C h M,\\
             |W_{XR}[a,r]|&\le C h M\|{\bf1}_{E_3}a\|\ \|r\| .
  \end{aligned}                                                       \tag{2}
$$
Here $E_3$ is the width-three boundary strip of the component rectangles of $F_-$. Use [the posterior derivative bounds](WILSON_PINNED_WILSON_MOMENTS.md#1-small-hessian-perturbation), Taylor expansion at the identity on faces of bounded incidence and the $O(h^2)$ log Haar Hessian in the $R$ variables. The only mixed terms are on faces meeting the boundary. Derivatives and variables of every fixed order needed below are at most polynomial on this set. In particular estimates of the weighted quadratic terms do not involve a small bound on the total action remainder.

## 2. One observation and a joint convex set

Write $\Delta=d_1^*d_1$ on $\mathcal H$, using the [inner relative Laplacian](WILSON_RELATIVE_COULOMB_OPERATORS.md#1-notation-and-boundary-conditions), and let
$$
     \kappa=B^{-1/50},\quad C=(\Delta+\kappa)^{-1},\quad
      q(R)=d_1^*d_\partial Y(R),\quad u=C(\kappa z-q(R)).
$$
The vector $q(R)$ belongs to $\mathcal H$ since $d_1d_0=0$. Observe $z=X+\kappa^{-1/2}\xi$ with an independent standard Gaussian on $\mathcal H$, keeping $R$ unsmoothed. Restrict the pair $(z,R)$ to
$$
       \mathcal Z=\{R\in\mathcal R,\ [u]_\beta\le M/8,\quad
                         \|{\bf1}_{E_{3N_0}^c}u\|_\infty\le B^{-1/500}\},
                  \qquad N_0=\lfloor B^{1/20}\rfloor .               \tag{3}
$$
This is a compact convex body since $u$ is affine in the pair and the $z$-to-$u$ map is bijective at each $R$. At every such pair the posterior of $X$ is precisely the posterior on $\mathcal D$ with fixed $Y(R)$ and observation $z$ in [the conditional formula (2)](WILSON_MASSIVE_CONDITIONAL_CENTER.md#1-two-conditional-variables). Its curvature and cutoff estimates hold uniformly because $[Y(R)]_\beta\le C_0 A$.

The full joint probability lost, including unsuccessful exteriors, the product restriction and the observation restriction, is $O(B^{-\infty})$. Indeed the [entry estimates](WILSON_STARTING_LINK_SHELL.md#2-boundary-frames-depending-only-on-the-exterior-of-u) supply the same small segment norms for $X,Y$ needed in [the observation proof](WILSON_SMOOTHED_WILSON_DOMAIN.md#1-the-observation-domain). Its deterministic massive bounds and Gaussian tails now apply directly to the sampled $R$. By the square-root Markov selection of [the mean response estimate §1](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law) we can use good exteriors with both exceptional exterior probability and conditional lost probability $O(B^{-\infty})$. Write $\mathbb E_*$ for the normalized joint law on this restriction at each such exterior.

For a smooth reading $f$ invariant at $I_-$ write $f_0(X,R)$ for the value at the representative. At fixed exterior the charts in $X$ and $R$ are independent as coordinate maps, and the differential of the exponential at a link in scaled coordinates has norm at most $h$. Thus
$$
  \int_{\rm good}\mathbb E_*
         \left(|\nabla_X f_0|^2+|\nabla_R f_0|^2\right)\,d\mathbb P_{\rm ext}
              \le(1+o(1))b^{-1}\mathbb E|\nabla_{U'}f|^2 .           \tag{4}
$$
Use isometry under fixed rotations and gauge invariance of the gradient norm. The coefficient includes the normalization factor for the lost mass. This does not require differentiating the frame as a function of the fixed exterior.

