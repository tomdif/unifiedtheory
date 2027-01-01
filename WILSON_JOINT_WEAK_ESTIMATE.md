# Arbitrarily accurate weak force comparison on polynomial cubes

29 December 2026 · Proposed proof for review · [Identity](WILSON_JOINT_FUTURE_EQUATION.md) · [Chart application](WILSON_POLYNOMIAL_WILSON_CHARTS.md)

## 1. Parameters and claim

Fix a length exponent $K\ge1$, a precision $D_0\ge1$, and $0<\omega\le1/10$. Use
$$
 N=\lceil4D_0+12\rceil,\qquad
 \chi=1-4\omega,\qquad B=\sqrt b,\qquad 1\le 2^T\le C B^K .
$$
Consider the actual Wilson law and the open-chart and cutoff assumptions of [the joint interpolation](WILSON_JOINT_FUTURE_EQUATION.md#1-the-identity) with $A=B^\omega$. Use a cube of side a sufficiently large fixed multiple of $2^T$, with room for the stencils of the fixed orders, the $N$ successive error iterations and the tests. These margins may depend on $N$. All probability norms are with respect to the full law, including when taking a norm of a conditional expectation. Let $E_s,R_s,K_s$ be as in [the error identity (2)](WILSON_JOINT_FUTURE_EQUATION.md#3-earlier-force-iterations), $0\le s\le T$. Use $\mathbb J$ for the unconditional version of the joint functional. Let $p>1$, $p'=p/(p-1)$.

For a real polynomial test row $w$ of later $Y$ fields at times at least $s$ and $W=\sum_i |w_i|$, the following bounds hold in the fixed-degree and polynomial-size convention of that identity:
$$
 \boxed{\begin{aligned}
    |\mathbb J[w E_s]| &\le C_p B^{-D_0}\|W\|_{p'}+O(B^{-\infty}),\\
    |\mathbb J[w F_s(Z_s)]| &\le C_p B^{-\chi} 2^{-3s}\|W\|_{p'}
                                                     +O(B^{-\infty}).
 \end{aligned}}                                                       \tag{1}
$$
Here we only need rows in the ordinary link components. Conditional versions use the $L^p$ norm of $\mathbb J_\mathcal E$ of each tested expression on the left and $\|W\|_{2p}$ on the right. Constants may depend on fixed parameters. The unconditional exponent $p'$ is important in the proof of chart growth.

For the single-face polynomial $h_s=[X_f]_s$ through order $N$, at $\tau=0$, the additional estimates are
$$
 \boxed{\begin{aligned}
 \big\|\mathbb J_\mathcal E[
       \mathcal D_{\dot A_s}(h_s,E_s)(Z_s)]\big\|_p
                            &\le C_p B^{-D_0},\\
 \big\|\mathbb J_\mathcal E[h_s(Z_s)-h_s(0)
         -\tfrac12|(dY_s)_f|^2]\big\|_p
                            &\le C_p B^{-\chi}2^{-4s}.
 \end{aligned}}                                                       \tag{2}
$$
In the first line use the derivative of $h_s$ at $Z_s$ and leave $E_s$ as defined. Its product with $E_s$ is taken **before** applying the odd functional. Negligible cutoff errors are absorbed in the bounds.

## 2. Sizes after pairing

Use the following meaning of an estimate for a product containing odd fields. Fix the field degrees and species, the ordering signs and any one set of pairings in the **whole product**, and make the real Gaussian substitutions of [the open pairing argument](WILSON_LOW_GHOST_PAIRINGS.md#3-applying-the-estimates-to-products). Take an ordinary $L^p$ bound for the absolute value of the resulting factor, or its spatial maximum or absolute row sum as appropriate. Row bounds use the same arrays for every entry of a row. Below $O_p$ refers to every fixed finite moment with these substitutions. The estimates are uniform in the other partners and their times. Thus they also give bounds for the entire contracted product by Hölder and summation over the fixed set of pairings.

At $r=2^s$ we have
$$
 \begin{aligned}
 \|F_s(Z_s)\|_\infty &= O_p(B^{-\chi}r^{-3}),&
 \|K_s\|_\infty &= O_p(B^{-\chi}),\\
 \|R_s(Z_s)\|_\infty &= O_p(B^{-\chi(N+1)} r^{-3}),&
 |R_s^h(Z_s)| &= O_p(B^{-\chi(N+1)} r^{-4}),\\
 \|k_s\|_1 &=O_p(B^{3\omega}/r),&
 |h_s(Z_s)-h_s(0)-\tfrac12 |(dY_s)_f|^2|
                              &= O_p(B^{-\chi} r^{-4}).              \tag{3}
 \end{aligned}
$$
Here $R_s^h=\dot h_s-L_{\dot A_s}h_s+\mathcal D_{\dot A_s}(h_s,F_s)$ and $k_s$ is the row acting on $E_s$ in (2). Matrix norms are maximum absolute row sums. All maxima are spatial, with times fixed.

Indeed each slot costs at most $O_p(B^\omega)$ times the smooth input ball, by the pairing argument and the bound on $M_s a$. Use the [coefficient estimates (1) and (3)](WILSON_JOINT_POWER_COUNTING.md#1-claim-and-norms), including the absolute row bound for a differentiated polynomial followed by the shell. At positive order $n$ there are at most $n+2$ fields and
$$
                   -n+(n+2)\omega\le-\chi n-\omega .
$$
This absorbs all fixed powers of $1+\log r$ since $K$ is fixed. At order zero the face has the given quadratic plus a constant and the force has no terms. The derivative row of that quadratic costs at most $C B^{3\omega}/r$ in every fixed moment by the same rules. Each residual consists only of products of total order $n>N$. They have at most $n+2$ fields since a derivative joins two factors as in (6) of the local flow. Their estimates use the same inequality. This proves (3), including the second line of (2) by conditional Jensen after the substitutions.

At time zero the exact force is local with at most two ghost slots. Analyticity in $g a$ on a fixed small ball and the convergent expansions of the Haar and $Q$ factors imply
$$
     \|E_0\|_\infty=O_p(B^{-\chi(N+1)}),\qquad
     \|F^{\rm ex}\|_\infty=O_p(1).
$$
More explicitly the remainder at order $N$ in the even gradient of the face interaction costs $C_N B^{-N-1} A^{N+2}$. The bilinear and its derivatives use the same bound allowing a factor $O_p(B^\omega)$ per ghost in place of a log input, since derivatives at a link use only neighboring vertices. The Haar term has fewer powers of $a$. This proves the claims including the exact force bound using (3) at time zero.

## 3. Weak iteration

Expand [the earlier-force equation (2)](WILSON_JOINT_FUTURE_EQUATION.md#3-earlier-force-iterations) through $N$ matrices, moving the one remaining error to the far left at each stage. Each initial or residual term has the factor $B^{-\chi(N+1)}$ above. The final term has $N$ matrix bounds and a remaining error with $O_p(1)$ maximum since both forces have that bound. The time integrals cost at most $C_N(1+\log B)^N$. With a real test row only, use $\|W\|_{p'}$ and the $L^p$ bound on the whole product of the other factors. For the conditional form use conditional Jensen after finite pairing and Hölder with $\|W\|_{2p}$ and the $2p$ moment for the remaining product. The proof of the second inequality in (1) uses just the first entry of (3). When the initial row is $k_s$, use its estimate in (3) in this same product before taking expectations. Signs from all species reorderings are immaterial to the bounds. Since
$$
               \chi N-3\omega>D_0+1,
$$
all estimates in (1) and (2) follow. Only a finite number of fixed-degree operations have been used, so cutoff derivatives and drops remain negligible as in the interpolation proof. In particular no initial error proportional to an inverse power of the outer length is present.

