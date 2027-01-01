# The quadratic potential term and a differentiated approximation

29 December 2026 · Analytic argument for review · [Curvature products](WILSON_SCORE_PRODUCTS.md) · [Change of frame](WILSON_MIDPOINT_FRAME_ERROR.md) · [Use in a rotation](WILSON_THREE_QUARTER_CHARGE.md)

## 1. Approximation to be used

Use the [notation of the frame calculation](WILSON_SCORE_TAILS.md#2-conventions-for-the-four-subsequent-estimates). Let $u=g a$ be the imaginary link and $j=gJ=O D S$ the rotated force. Using the same truncated lattice Green functions componentwise, set
$$
           \xi=\nabla^*(G_t*u),\qquad
           \mathcal R=u-\nabla \xi-G_s*j,\qquad
          t=s^2,\quad s\asymp\beta^{1/4-\delta}.
$$
Products with a kernel here mean convolution. Use tails of maximum radius at most $3M/2$ for the outputs. The estimates we need are
$$
 \boxed{\begin{aligned}
    \max_l|\mathcal R_l|&\lesssim_* g/s
                           &&\text{with the stated high probability},\\
    \max_l\|D\mathcal R_l\|_2&\lesssim_* s^{-2}+g s+g^2s^2
                           &&\text{everywhere on }T\le 2,\\
    \max_y|\xi_y|&\lesssim_* g s
                           &&\text{everywhere on }T\le 2 .
 \end{aligned}}                                                     \tag{1}
$$
The second line uses **unscaled** derivatives over all raw links. The third line applies also on a fixed number of extra layers. The first line allows the negligible probability exceptions of the [product estimates](WILSON_SCORE_PRODUCTS.md) and [new curvature bound](WILSON_MIDPOINT_FRAME_ERROR.md), and of $T>1$. Constants in $\lesssim_*$ have the same convention throughout.

On $T\le2$, sums of $a$ along any straight segment of length $m$ are $O_*(\sqrt m)$ by [the segment calculation](WILSON_MIDPOINT_FRAME_ERROR.md#3-behavior-of-the-reserved-paths-in-the-actual-frame) applied to $W$. Thus testing $a$ at scale $r$ with a smooth kernel bounded by $C r^{-4}$ with first differences at most $C r^{-5}$ costs $O_*(r^{-1/2})$. Use partial summation along that link direction on each line. This also gives first differences of size $O_*(r^{-3/2})$ for kernels with a second difference bound $C r^{-6}$. The kernels $\psi_r=1-\Delta G_r$ satisfy such bounds, by taking further differences of the smooth cutoff and the infinite Green kernel, with exact cancellation near the origin. In particular summing the dyadic one-derivative kernels of $G_t$ costs $O_*(\sqrt t)$ on $a$, proving the last line of (1).

## 2. The shorter potential

For $h=s,t$ let $p_h=\nabla^*(G_h*a)$. The potential $p_h$ is a color vector and is distinct from the site quaternion used in the definition of $O$. We have $|p_h|\lesssim_*\sqrt h$, and $|\nabla p_h|\lesssim_*1$ directly by the absolute sum of two derivatives of the Green kernel. Write
$$
               F=d a+g\mathcal B(a)+O_*(g^2).
$$
For an oriented elementary square with four signed successive link vectors $z_1,\ldots,z_4$ in $a$ coordinates,
$$
                      \mathcal B(a)=\sum_{i<j} z_i\times z_j .      \tag{2}
$$
This is the imaginary part of the second degree terms of the product. Inverse edges contribute the negative vector at the positive slot. There is no imaginary term from the quadratic Taylor coefficient of a single real part. By the score and face expansion [at (3)](WILSON_SCORE_PRODUCTS.md#2-the-local-hodge-formula),
$$
          d^*d a-J=g(P_1-d^*\mathcal B(a))+O_*(g^2)+d^*O_*(g^2).
$$
Convolve with $G_s$. On a dyadic piece at size $r\le s$, (7) of the same note bounds the $P_1$ term before $g$ by $O_*(r^2/r)$. The term with $d^*$ costs $O_*(r)$ by absolute summation. Include the initial bounded size. The result is
$$
   |G_s*(d^*d a-J)|\lesssim_* g s+g^2s^2\lesssim_* 1/s .
$$
Consequently the identity $\Delta=\nabla\nabla^*+d^*d$ gives
$$
        a=L+G_s*J+O_*(1/s),\qquad L=\nabla p_s+\psi_s*a.             \tag{3}
$$
All required versions have room for the enlarged stencils of radii $O(t)$.

## 3. Smoothing the quadratic part

For $s\le r\le t$ take a scale-$r$ weight $w$ supported within a cube of side $O(r)$ as in §1 with first difference control. We claim
$$
                  \left|\sum_x w(x)\mathcal B(a)_x\right|
                                            \lesssim_* s/r .       \tag{4}
$$
First replace both inputs of (2) by $L$. In each difference of two products the changed slot is $G_s*J$ plus a uniform $O_*(1/s)$ error, and the other slot is $a$ or $L$. The error costs $O_*(1/s)$. For the score term apply [the contraction estimate (1)](WILSON_SCORE_PRODUCTS.md#1-a-contraction-bound-for-a-score) with $A_1\le C s^2/r^2$, $A_2\le C\sqrt{1+\log s}$ and $A_3\le C s^2$ by the norms of $G_s$. The multiplier is cross product with $a$ or $L$, so $K=1,\ K_0=g$ in the notation allowing the indicated power losses. Indeed each entry of $L$ is a scalar combination of link vectors with absolute coefficient sum $O(1+\log s)$. Use the clipped link vectors in making the extensions and [the color derivative (4)](WILSON_SCORE_TAILS.md#4-two-consequences). Thus replacing the inputs costs at most
$$
              O_*(s^2/r^2+g+g^2s^2+1/s)=O_*(s/r).
$$

Set $B=\psi_s*a$. We have $|B|\lesssim_*s^{-1/2}$ and $|\nabla B|\lesssim_*s^{-3/2}$. Terms of $\mathcal B(L)$ with two such factors cost $O_*(s^{-1})$. For one factor and one gradient move the difference off $p_s$ onto the weight and the translated $B$. This costs $O_*(1/r+1/s)$ by the bound on $p_s$.

There is an exact cancellation for two gradients. On a face with successive vertices $x_0,\ldots,x_4=x_0$ put $P_i=p_s(x_i)$. Then
$$
   \sum_{i<j}(P_i-P_{i-1})\times(P_j-P_{j-1})
      =\sum_{j=1}^4 P_{j-1}\times(P_j-P_{j-1}) .
$$
The right side is the coboundary of the edge list $p_s(y)\times(p_s(z)-p_s(y))$ on $yz$, since reversing an edge reverses its entry. Moving the derivative onto $w$ costs $O_*(\sqrt s/r)$. These estimates prove (4). An absolute product bound on the two gradients here would be insufficient.

## 4. Adding the longer range

The exact remainder satisfies
$$
       \mathcal R/g=\psi_t*a+G_s*(d^*d a-J)
                                  +d^*(G_t-G_s)*(d a).
$$
The first two terms are $O_*(1/s)$ by §§1–2. Split the last kernel at dyadic radii $s\le r<t$. On each piece it is $O(r)$ times a scale-$r$ weight of the type in (4). Substitute $d a=F-g\mathcal B(a)+O_*(g^2)$. The [new curvature bound (1)](WILSON_MIDPOINT_FRAME_ERROR.md#1-a-curvature-average-in-one-specific-frame) and (4) give the total on this piece at most
$$
             O_*\big(1/r+g s+g^2 r\big)=O_*(1/s).
$$
This proves the first line of (1), since there are logarithmically many pieces.

## 5. Differentiating the remainder without a probability estimate

For a raw input $(k,h)$ with unit basis color $h$, write $B_{l;k,h}=1_{l=k}O_k h$ and $z$ for the site derivative from [the frame estimate (3)](WILSON_SCORE_TAILS.md#3-keeping-the-direction-of-the-differentiated-link). As a row in the raw inputs, uniformly at each output,
$$
            D u=B-\nabla z+E,\qquad \|E_l\|_2\lesssim_*g .
$$
This is the variation of a link given in the earlier proof, before replacing the $z$'s. Also
$$
      (D_{k,h} j)_l=(d^*d B_{\cdot;k,h})_l+
                      [z_{x(l);k,h},j_l]+E'_{l;k,h}.
$$
Here $E'$ is supported on the link and cofacial neighbors with entries $O_*(g)$. To see it, differentiate the raw action gradient for fixed frame, then the frame at the output tail. At the identity connection the former derivative is the curl Hessian $d^*d$. On $T\le2$ its bounded stencil changes by $O_*(g)$ by smoothness. These are the derivatives of the **unscaled** force and link.

In $D\mathcal R$ apply
$$
                 I-\nabla\nabla^*G_t=\psi_t+d^*d G_t .
$$
The contribution of $B$ after subtracting $G_s d^*d B$ has counting row norm $O(t^{-2}+s^{-2})$, by summing the squared-kernel norms of the two-derivative annuli (or their norms geometrically). On the gradient of $z$ only $\nabla\psi_t*z$ remains. Its row norm is $O(1/t)$ by the absolute kernel sum and the bounded row norm of $z$. The contributions of $E,E'$ are $O_*(g)$, using the absolute sum of the two-derivative kernel for $E$, and the square sum of $G_s$ with bounded incidence for $E'$.

For the remaining bracket after convolution by $G_s$, split $z$ according to (3) of the frame estimate. The error term costs $O_*(g^2 s^2)$ by the norm $O_*(g)$ of both that row error and each force. The common term with $b_{0k}$ costs at most $C|(G_s*j)_l|$. Deterministically this is $O_*(g+g^2s^2)$, since $j=d^*d u+O_*(g^2)$ and two differences of $G_s$ have logarithmic absolute sum. For the other term use the kernel $(1+|x-k|)^{-3}$. Its truncation at a fixed multiple of $s$ has absolute sum $O(s)$ and the remaining kernel has counting norm $O(1/s)$. Young's inequality with the square and absolute norms of $G_s$ respectively gives $O_*(s)$ in counting norm. Multiplication by the size of $j$ makes this $O_*(g s)$. Combining the estimates proves the derivative line of (1).

In particular take $h_* =g\beta^\delta/s$ and a Lipschitz $\kappa$ equal to one through one, zero from two, and linear in between. Use the invariant event and cutoff
$$
 \mathcal H=\{T\le1,\ \max_l|\mathcal R_l|\le h_*\},\qquad
 \chi=\kappa(T)^2\kappa(\max_l|\mathcal R_l|/h_*)^2 .
$$
With $\epsilon$ sufficiently small, the event has complement of probability $O_N(\beta^{-N})$ for every $N$. The deterministic bounds give
$$
                |D\chi|\le C\sqrt\chi\,\beta^{1/2-\epsilon}
                                     \quad\text{almost everywhere}. \tag{5}
$$
Indeed $s^{-2}\lesssim g s$ since $1/4-\delta>1/6$, and $g^2s^2\le g s$. Division by $h_*$ therefore costs $O_*(s^2\beta^{-\delta})=O_*(\beta^{1/2-3\delta})$. For $T$ use its simple rectangle Lipschitz bound $C/(g A)$. Finite maxima preserve the same bound. All quantities entering $\mathcal H$ and $\chi$ are defined using the original links alone. This is why the derivative calculation need not differentiate any random midpoint noise.
