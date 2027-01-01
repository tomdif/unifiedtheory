# Hessian of the Gaussian-smoothed section density

27 December 2026 (New York) · Proof for review · [Posterior bounds](WILSON_PINNED_WILSON_MOMENTS.md) · [Cubic estimates](WILSON_RELATIVE_CUBIC_BOUNDS.md)

## 1. Exact curvature comparison up to the restriction error

Use $\mathcal H,\mathcal D,C_\kappa$ and the observation $z$ of [the conditional construction](WILSON_MASSIVE_CONDITIONAL_CENTER.md). Denote by $\Psi$ minus the log of the Lebesgue density of $z$ on $\mathcal H$ before restricting $z$ in any way. This density is strictly positive and smooth by the Gaussian convolution on a finite-dimensional space. For $z\in\mathcal Z_Y$ and $v\in\mathcal H$, put
$$
                  a=\kappa C_\kappa v,\qquad H_\kappa=\Delta+\kappa .
$$
Then with expectation and variance under $\mu_z$ at fixed exterior,
$$
  \boxed{\displaystyle
       \Psi''(z)[v,v]=
          \kappa\langle v,\Delta C_\kappa v\rangle+
             \mathbb E W''(X)[a,a]-\operatorname{Var}(W'(X)[a])
                             +O(B^{-\infty})\|v\|^2 .}               \tag{1}
$$
The first term equals
$$
               |a|_1^2+\kappa^{-1}\|\Delta a\|^2.                    \tag{2}
$$
Here $|a|_1^2=\langle a,\Delta a\rangle$ and $W$ is the nonlinear part defined after (1) of the construction.

For proof take $\|v\|=1$ by homogeneity. Differentiation in $z$ gives $\Psi''[v,v]=\kappa-\operatorname{Var}\langle\kappa v,X\rangle$. Put
$$
        S=\langle H_\kappa a,X-u\rangle+W'(X)[a].
$$
Integrate in the $a$ direction on $\mathcal H$ with the cutoff of [the mean calculation §2](WILSON_PINNED_WILSON_MOMENTS.md#2-the-mean-stays-away-from-the-boundary-of-the-section). Using the uniform estimates there, derivatives of the cutoff and all replacements by one in these expectations cost $O(B^{-\infty})$. Indeed $\|a\|\le1$, all fields and first two derivatives entering the score calculation are polynomially bounded on the section, and the exceptional probability is uniform for $z\in\mathcal Z_Y$. Thus up to those errors
$$
    \mathbb E S=0,\qquad
    \mathbb E S^2=\langle a,H_\kappa a\rangle+\mathbb E W''[a,a],
           \qquad \mathbb E S W'[a]=\mathbb E W''[a,a].
$$
Taking the variance of $S-W'[a]$ and using $H_\kappa a=\kappa v$ proves (1). Identity (2) follows by writing $v=a+\kappa^{-1}\Delta a$. All terms are evaluated at the posterior for the given $z$, so the cutoff kept only lines of integration in $X$.

## 2. Taylor notation

Let $S_j$ be the homogeneous degree-$j$ part of $S_\Omega$ in the **full** unscaled logs about zero. For a full list $X^\circ=(X,Y)$ use
$$
   W(X)=h S_3(X^\circ)+h^2 S_4(X^\circ)+V(hX)+\operatorname{rem}(X).
$$
Here $S_4$ refers solely to the quartic term, regardless of the dimension notation elsewhere. Variations of $X$ are in free directions, set to zero on tangential boundary links. The ambient Hessian in these variables satisfies
$$
       \|\operatorname{rem}''\|_{\rm op}\le C h^3 M^3,\qquad
       \|(W-hS_3)''\|_{\rm op}\le C h^2 M^2                           \tag{3}
$$
by bounded incidence and [the volume bounds](WILSON_RELATIVE_GAUGE_JACOBIAN.md#2-uniform-derivative-bounds). Write $T_j=S_\Omega^{(j)}(0)$ as a symmetric multilinear form, so $S_j(x)=T_j[x,\ldots,x]/j!$. Define real symmetric matrices on free links, using zero extensions, by
$$
     D_a(y,y')=T_3[a,y,y'],\qquad
                   K_a(y,y')=\tfrac12 T_4[a,a,y,y'] .
$$
In particular $S_3'[a]$ is a quadratic polynomial of the free variables with Hessian $D_a$, and $S_4''(X^\circ)[a,a]$ has quadratic part $K_a(X,X)$. These matrices need not preserve $\mathcal H$ as ambient matrices. The two-sided projection in $C_\kappa$ imposes the relevant restrictions in traces.

The scalar that must be evaluated to leading order is
$$
     \mathcal Q_{\kappa,m}(a)=V''(0)[a,a]
            +\operatorname{Tr}(C_\kappa K_a)
            -\tfrac12\operatorname{Tr}(C_\kappa D_a C_\kappa D_a).    \tag{4}
$$
The next estimates justify using (4) in the lower bound with coefficient $h^2$. Its two trace factors come respectively from a quartic expectation and an upper estimate on a quadratic variance. The identity in (1) alone would not fix the factor $1/2$ in the last term.

