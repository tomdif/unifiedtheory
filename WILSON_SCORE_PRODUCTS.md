# Products of a color coefficient and a curvature in a moving frame

29 December 2026 · Analytic proof for review · [Score tails and notation](WILSON_SCORE_TAILS.md) · [Midpoint comparison](WILSON_MIDPOINT_FRAME_ERROR.md) · [Potential](WILSON_POTENTIAL_WEDGE.md)

Use §§2–4 of the score note, including the meaning of $\lesssim_*$ and
$$
             g=\beta^{-1/2}\le s^{-2},\qquad t=s^2 .
$$
All statements involving the frame are on $T\le2$. Random estimates may also exclude probability $O_N(\beta^{-N})$ for every $N$. Work on the interior of that construction, with the full stencils and kernels within maximum radius $7M/4$. All products allow fixed shifts and orientation choices. The symbol $X$ denotes scaled raw derivatives, holding independent auxiliary variables fixed.

## 1. A contraction bound for a score

For a real or vector output consider
$$
        L=\sum_{x,j} c_{xj}\,B_x J_j ,
$$
where $B_x$ is a linear map on color, $j$ a link, and $J$ the rotated three-component score from the [frame calculation](WILSON_SCORE_TAILS.md#4-two-consequences). The coefficients $c_{xj}$ are deterministic. We will use the bounds
$$
 \begin{gathered}
    \left\|\sum_x|c_{xj}|\right\|_{\ell^2(j)}\lesssim_* A_1,\quad
       \sum_x\left(\sum_j|c_{xj}|^2\right)^{1/2}\lesssim_* A_2,
       \quad \sum_{x,j}|c_{xj}|\lesssim_* A_3 ,\\
     |B_x|+\|XB_x\|_2\lesssim_* K,\qquad
     \left\|\sum_u(X_{j,u}B_x)\,O_j u\right\|_{\ell^2(j)}
                                                   \lesssim_* K_0 .
 \end{gathered}
$$
The bound with $K$ is required globally on smooth extensions agreeing through first derivatives on the event in use. The bound with $K_0$ is only required on that event. Then
$$
        \boxed{|L|\lesssim_* K A_1 + K_0 A_2 + g^2 K A_3.}          \tag{1}
$$
Indeed take one component of $V_{j,u}=\sum_x c_{xj}B_x O_j u$. Its total norm and scaled derivative norm are bounded by $O_*(K A_1)$ on the full space, by Minkowski in the differentiating index and the uniform frame derivative. Use the [exponential tail (1)](WILSON_SCORE_TAILS.md#1-a-uniform-divergence-estimate). The adjoint includes the term $L$. Returning the derivatives on $B$ costs $K_0 A_2$ by Cauchy–Schwarz row by row. Returning those on $O_j$ costs $O_*(g^2 K A_3)$ by (5) of the frame calculation. This proves (1) simultaneously for polynomial lists, with no independence between $B$ and $J$.

For example if $B_x u=D_x\times u$ with $D_x=a$ or $F$ at any fixed relative position, one can take $K=1,\ K_0=g$ by (4) of the frame calculation. Clip each vector smoothly outside a ball of radius $\beta^{C\epsilon}$, keeping it unchanged in the smaller ball in use. Its scaled derivative still has bounded norm. For a multiplier $B_x u=\Theta_x(D_x\times u)$ with
$$
       |\Theta_x|\lesssim_* L_0,\qquad\|X\Theta_x\|_2\lesssim_*1
                                                                    \tag{2}
$$
globally and $L_0\ge1$, take $K=L_0,\ K_0=1+gL_0$. The derivative hitting $\Theta_x$ needs no cancellation.

## 2. The local Hodge formula

Use $\nabla,d,d_2$ for the forward vertex, link and face coboundaries and stars for their counting adjoints. The positive Laplacian $\Delta$ acts componentwise in each degree. The Taylor formulas, in the notation of this note, are
$$
          d^*F=J+gP_1+O_*(g^2),\qquad
          d_2 F=gP_2+O_*(g^2),                                    \tag{3}
$$
where every $P$ is a fixed sum of constant multiples of $D_x\times F_y$ with $D$ of type $a$ or $F$ and $x-y$ bounded. For the first identity differentiate each face at a boundary link, bringing the generator to the face base by the boundary prefix. Its adjoint is the identity plus $g$ times the bracket with a signed linear list of $a$'s, up to $O_*(g^2)$. Here the frame is frozen at the given configuration. For the second use the [based cube word](WILSON_LOCAL_ACTION_SCORE.md#3-the-other-half-of-the-hodge-identity) and expand its imaginary part. Scalar parts near one differ from one by $O_*(g^2)$. Formula (3) uses the actual force, with no frame divergence added.

For dyadic $u$ use the truncated lattice inverse $G_u$ and $\psi_u=1-\Delta G_u$, where $1$ is the convolution identity, as in the [band calculation](WILSON_COMPOSITE_CURVATURE_BOUNDS.md#1-compactly-supported-bands). In particular $\psi_u$ is a scale-$u$ test, of size $O(u^{-4})$ and first differences $O(u^{-5})$ on support of radius $C u$. For $1\le l\le s$ dyadic,
$$
 F=\psi_l*F+dG_l*J+
       g(dG_l*P_1+d_2^*G_l*P_2)+O_*(g^2 l).                      \tag{4}
$$
This is the identity $\Delta=d d^*+d_2^*d_2$ applied under a compactly supported convolution. The kernels of one derivative of $G_l$ have absolute sum at most $C l$, and counting $\ell^2$ norm bounded by $C$ by the $O((1+|x|)^{-3})$ bound. Also
$$
             |\psi_l*F|\lesssim_* l^{-2}+g                         \tag{5}
$$
by [the common-frame curvature estimate](WILSON_ROOTED_FRAME_AVERAGES.md#1-the-estimate), which holds for all small-link frames at once. No derivative bound on the event in (5) is needed.

## 3. Averages of quadratic terms

Let $w_r$ be any deterministic array on a cube of side $O(r)$ with $|w_r|\le C r^{-4}$, $r\ge1$. No regularity in position is required. Take $1\le l\le\min(r,s)$ dyadic. With $B_x$ as in §1 acting on the indicated face component, (1) and (4) give
$$
 \left|\sum_x w_r(x)B_x F_{x}\right|
       \lesssim_* K\left(l^{-2}+g+g l+
                          \frac{l}{r^2}+g^2 l\right)+K_0 .          \tag{6}
$$
In fact the score coefficients $c_{xj}=w_r(x)(dG_l)_{xj}$ have $A_1\le C l/r^2$ by convolution, $A_2\le C$ by the squared kernel bound and $A_3\le C l$. Use (5) and the absolute sizes of the remaining terms of (4). Taking $r\le s$, $l$ dyadic comparable to $r$ and $D_x$ as before gives
$$
 \boxed{\displaystyle
       \left|\sum_x w_r(x)D_x\times F_{x}\right|\lesssim_* 1/r.}    \tag{7}
$$
Here $g r\le 1/r$. The result also covers shifts of the face relative to $x$. All estimates concern polynomial lists of prescribed tests. We do not take a supremum over the deterministic weights.

For $s\le r\le s^2$ and $\Theta_x$ satisfying (2) with $L_0=\sqrt r$, take $l=s$ in (6). We obtain
$$
       \left|\sum_x w_r(x)\Theta_x(D_x\times F_{x})\right|
                                  \lesssim_* 1                      \tag{8}
$$
because $\sqrt r/s\le1$, $\sqrt r\,s/r^2\le1$ and $g\sqrt r\le1$. Notice that the leading derivative of $D_x$ still cancels when $\Theta_x$ is included.

## 4. A matrix coefficient with a small contracted derivative

Suppose in addition to (2) with $L_0=\sqrt r$ that on the event in question
$$
      \left\|\sum_u(X_{j,u}\Theta_x)O_j u\right\|_{\ell^2(j)}
                                      \lesssim_* g\sqrt r .
$$
Then for $s\le r\le s^2$,
$$
        \boxed{\displaystyle
             \left|\sum_x w_r(x)\Theta_x F_x\right|
                                               \lesssim_* s/r .}   \tag{9}
$$
To see this use (4) with $l=s$. The first term costs $O_*(\sqrt r/s^2)$. By (1) the second costs
$$
             O_*\left(\sqrt r\,s/r^2+g\sqrt r+g^2\sqrt r\,s\right).
$$
The absolute remainder costs $O_*(g^2\sqrt r\,s)$. Each is bounded by $O_*(s/r)$. For the quadratic terms in (4) interchange the two sums. For any one of the one-derivative kernels $K_s$ the matrix multiplying $P_y$ is
$$
       \sum_x w_r(x) K_s(x,y)\Theta_x
                  =s r^{-4}\widetilde\Theta_y .
$$
The resulting $\widetilde\Theta_y$ satisfies (2) with the same size and derivative bounds up to constants by the absolute kernel sum. Its support has side $O(r)$. Now (8) gives cost $O_*(g s)\le O_*(s/r)$ after restoring the factor $g$. This proves (9). Direct absolute summation of the quadratic term before the interchange would lose as much as $\sqrt r$.

The proof does not require the auxiliary data to be observable at a cut. For the [application to the difference of two frames](WILSON_MIDPOINT_FRAME_ERROR.md) we will first condition on independent Gaussian noise only in the divergence estimate. The separate positivity argument for a crossing uses the joint, unconditioned midpoint law.
