# A local Wilson force estimate with a variable density

30 December 2026 (New York) · Proposed analytic proof for review · [Shell rotation](WILSON_TILED_SHELL_ROTATION.md) · [Mixed costs](WILSON_TILED_MIXED_COST.md)

## 1. Local statement

Use the four-dimensional $SU(2)$ Wilson measure with density proportional to $\exp(-b\mathcal S)$, $\mathcal S=\sum_p(1-\operatorname{Re}U_p)$. Put $B=\sqrt b$, $g=1/B$ and write $D_j$ for raw, unit-speed left multiplication in a specified color at a link. Let $X_j=gD_j$. Write $\mathcal J=D\mathcal S$ for the unscaled force, a three-vector at each positive link. All stencils below are strictly interior, so the argument also works with fixed exterior links. We use
$$
       s\asymp B^{.655},\qquad t=B^{-.990},\qquad
       \delta=B^{-.660},\qquad
       \mathcal E=t/s+\delta/s^2+t\delta+\delta^3+s^2t^3 .
$$
Here $s$ is an integer, $s\delta=o(1)$ and $g<t<\delta$. The notation $\lesssim_{\log}$ permits a fixed power of $\log(2B)$ independent of the volume and the choice of test.

On a cube $T_z$ of maximum radius $16s$ around a vertex $z$ use the open Coulomb section rooted at $z$, with unscaled logs $u$ and vertex adjoint matrices $O(x)$. The section has $D_0^*u=0$, where $D_0$ is the forward vertex difference. Use $d$ for the link curl, $\Delta$ for the positive lattice Laplacian and $T^*$ for the [open inverse giving a primitive](WILSON_PRIMITIVE_GAUGE.md#1-a-product-rule-on-an-open-cube), so $u=d^*T^*u$. In the region of application, up to a common rotation, require
$$
  u=v+e,\qquad v=d^*\Theta_v,\qquad
  \|v\|_\infty+\|\Theta_v\|_\infty\le C t,\qquad
  \|e\|_{\ell^2(T_z)}\le C\delta,\qquad
  \|u\|_\infty+\|T^*u\|_\infty\le C\delta .                       \tag{1}
$$
All spatial norms are counting norms unless explicitly averaged. The decompositions in (1) are for inequalities only. The field being differentiated is the actual $U$ in its own section.

Take a nonnegative smooth function $q$ supported inside the unit ball, bounded by one, and positive around zero. Put $q_z(y)=q((y-z)/s)$. For positive links in the same direction with tails $y,x$ use
$$
     L_z(y,x)=G_s(y-x)\frac{q_z(y)+q_z(x)}2 ,
$$
where $G_s$ is the [even truncated scalar Green function](WILSON_COMPOSITE_CURVATURE_BOUNDS.md#1-compactly-supported-bands) with cutoff supported at distance $s$. Act componentwise on link directions. Write $j_x=O(x)\mathcal J_x$. Only outputs $|y-z|_\infty\le2s$ need consideration.

Let $H$ be a scalar or vector first Sobolev function of the links, supported within a closed subregion of the chart with (1) and a margin for a smooth section. It can depend on the links outside the cube. Set
$$
        \mathscr N(H)^2=\mathbb E\left[|H|^2+\sum_{j\subset T_z}|X_j H|^2\right].
$$
The sum includes the three colors. Our claim is
$$
 \boxed{\displaystyle
   \left(s^{-4}\sum_{y}\mathbb E\,
        |H|^2\,|(L_z j)_y-q_z(y)u_y|^2\right)^{1/2}
                          \lesssim_{\log}\mathcal E\,\mathscr N(H).} \tag{2}
$$
The sum includes the four directions. In particular we can use $H$ containing a smoothed conditional color. There is no term involving its supremum divided by its second norm. This matters for selections of exponentially small ordinary mass.

## 2. Differential and summation bounds

Write $K_a(x,y)=(1+|x-y|_\infty)^{-a}$, allowing bounded shifts and truncation to a sufficiently large constant times $s$. Absolute counting sums in four dimensions give
$$
 \|K_2\|_1\lesssim s^2,\quad \|K_3\|_1\lesssim s,\quad
 \|K_4\|_1+\|K_2\|_2^2\lesssim_{\log}1,\quad
 \|K_3\|_2+\|K_6\|_1\lesssim 1.
$$
Here norms of translation kernels are row norms. We use $K_2 K_4+K_3 K_3\lesssim_{\log} K_2$ and $K_2 K_3\lesssim K_1$ for matrix products. Split at half the separation around each endpoint, then sum dyadic annuli in the remaining region where the two distances are comparable. In particular $\|K_1\|_2\lesssim s$. These bounds also hold on restricted cubes. Write $[F]_2=(s^{-4}\sum_y |F_y|^2)^{1/2}$ in space.

Here are the derivative facts on (1). For a link $k$ and basis vector $a$, put $b_k=O(x_k)a$ where $x_k$ is the tail. Let $\Pi$ be the orthogonal projection off gradients on $T_z$. Then
$$
 \begin{aligned}
   X_{k,a}u_l&=g\{\Pi(l,k)b_k+E_{l;k,a}\},&
   \|E_{l;\cdot}\|_2&\le C(K_4|u|)_l,\\
   \|D O(x)\|_2&\le C,&
   \left|\sum_a D_{k,a}(O(x_k)a)\right|
     &\le C\{(K_6|u|)_k+K_3(z,k)\}.
 \end{aligned}                                                       \tag{3}
$$
The derivative norms sum over all raw inputs. In particular the error row in the first line is $\lesssim_{\log}\delta$. The spatial root mean square over $k$ of the contracted diagonal derivative on the last line is $\lesssim t+\delta/s^2+1/s^2$.

For the proof use the [linearized open Coulomb equation (2)–(4)](WILSON_LARGE_FRAME_DERIVATIVE.md#1-exact-first-differential) with $\delta\log(2s)=o(1)$. In unit speed, before rooting, the restoring rotation $\zeta_y(k,a)$ has norm bounded by $C K_3(y,k)$. The log variation is $h-D_0\zeta+F$, where $h$ is the unit input at $k$ transported by $O(x_k)$, and $|F_l|\le C|u_l|K_3(l,k)$. The transverse projection of $h+F$ gives its exact mean-zero-frame variation. By the open kernel bound $|\Pi(l,j)|\le C K_4(l,j)$ and the bounded squared row sum of $K_3$, the $F$ term gives the first row error. Rooting adds $-[\zeta_z,u_l]$ and costs at most $C|u_l|$ in this norm.

For the frame the derivative generator is $\zeta_y-\zeta_z$. In $\zeta_{x_k}=J_0(h+F)_{x_k}$, with $J_0=(D_0^*D_0)^\dagger D_0^*$, the term $J_0(x_k,k)b_k$ commutes with $b_k$. The $F$ term is bounded by $C\sum_l K_3(x_k,l)K_3(l,k)|u_l|$, giving $K_6$. This proves (3). The argument uses deterministic smallness on the actual chart, with no moment assumption on the surrounding field.

## 3. The two quadratic terms

Let $u_{\rm loc}(x)$ denote a sum of the norms of the logs on a bounded stencil about $x$. Within the required interior, write $j=\Delta u+R$. At each positive link the expansion is
$$
       R=d^*\mathcal B(u,u)+P(u,du)+R_3,\qquad
       |R_3|\le C u_{\rm loc}^3,\qquad |R|\le C u_{\rm loc}^2.       \tag{4}
$$
The bilinear terms are finite lists of cross products with constant coefficients and bounded shifts. For a face with four successive signed logs $u_1,\ldots,u_4$ the imaginary part of its product is $du+\mathcal B+O(u_{\rm loc}^3)$, where $\mathcal B=\sum_{i<j}u_i\times u_j$. The left force at a boundary link is the incidence sign times this imaginary part rotated by the inverse prefix adjoint. The prefix stops after the inverse occurrence for a negative edge. Its inverse adjoint has linear term $-\operatorname{ad}_{\rm prefix\ sum}$, giving $P$ applied to the linear curl. This is the [face derivative convention](WILSON_LOCAL_ACTION_SCORE.md#2-the-trace-improvement-and-the-score). The linear force is $d^*du=\Delta u$ by the Coulomb equation. All expansions are at fixed frame.

For the linear term in (2), move the positive Laplacian onto $L=L_z$ in $x$. With $\psi_s=\delta_0-\Delta G_s$ the product rule gives
$$
   \Delta_x L(y,x)=q_z(y)\mathbf1_{x=y}+B(y,x),\qquad
   |B|\le C s^{-1}K_3,\quad |\nabla_x B|\le C s^{-1}K_4 .
$$
In fact $|\nabla^j G_s|\le C K_{2+j}$ through order three, $|\nabla^j q_z|\le C s^{-j}$, and $\psi_s,\nabla\psi_s$ cost $O(s^{-4}),O(s^{-5})$. The source coefficient is evaluated at $x=y$ before taking differences. Pair $B$ with $v=d^*\Theta_v$ using a difference on $B$, and with $e$ using $\|B\|_{2\to2}\le C$ by both absolute sums. This proves
$$
     [L\Delta u-q_z u]_2\lesssim_{\log} t/s+\delta/s^2.
$$
For the cubic term $|L R_3|\lesssim s^2t^3+\delta^3$ pointwise by (1), bounded incidence and $\sum |e|^3\le\|e\|_2^3$.

After moving $d^*$ onto $L$ for the first term in (4), each quadratic contribution is a finite sum of terms of one of two types,
$$
 \sum_x A(y,x)\,u_{x+\alpha}\times (D' u)_{x+\alpha'},
 \qquad
 \begin{array}{c|c|c}
        D'& A & H_0=D' G_s\\ \hline
        d & O(K_2)&O(K_3)\\
        I & O(K_3)&O(K_2).
 \end{array}                                                        \tag{5}
$$
Here $D'$ takes the indicated components, the shifts are fixed, and a difference in the input of either kernel improves its decay exponent by one. For $A$ this follows by differentiating $L$ up to order two, using the smooth spatial cutoff. We suppress the shifts and index signs from here on.

Use the exact interior identity
$$
         D'u = D'\psi_s*u + H_0*j-H_0*R.
$$
For $D'=I$ the first term costs $C(t/s+\delta/s^2)$ pointwise, by the primitive for $v$ and the counting second norm of $\psi_s$ on $e$. For $D'=d$ it costs $C(t/s^2+\delta/s^3)$ by one more kernel difference. In (5) multiply these bounds by $C(s t+\delta)$ for $A=O(K_3)$ or $C_{\log}(s^2t+\delta)$ for $A=O(K_2)$. The resulting costs are $\lesssim_{\log}\mathcal E$ in either case. All shifted supports, including the second convolution, lie strictly inside $T_z$.

## 4. Bounds before taking the adjoint

For fixed output $y$ write the coefficient mapping a color in slot $k$ to the output of (5) as
$$
          V_{yk}h=\sum_x A(y,x) H_0(x,k)\, (u_{x+\alpha}\times h).
$$
The notation treats one component of the input form at a time. Define $S_y=\sum_k|V_{yk}|$ in operator norm. We need the following two estimates together,
$$
      |V_{yk}|\lesssim_{\log}\delta K_2(y,k),\qquad
      [S]_2\lesssim_{\log}t s^2+\delta s.                            \tag{6}
$$
Use $u=d^*T^*u$ and move its difference onto the scalar product of the two kernels. The resulting absolute sums are bounded by $C\delta$ times $K_3K_3+K_2K_4+K_4K_2$ at bounded shifts. This proves the first estimate and hence $\|V_{y\cdot}\|_2\lesssim_{\log}\delta$. For the second, use this same argument on $v$ with factor $t$. For $e$ take absolute values before the $x$ sum. The $k$ sum costs $C s$ or $C s^2$, respectively. Young's inequality with the remaining kernel costs $C s^2$ or $C s$, respectively, in counting second norm. Thus the error in spatial root mean square is at most $C s^{-2}s^3\delta$. In particular $[S]_2\lesssim_{\log}1+t s^2$. Keeping only the uniform row bound would make this step too expensive.

By (4) and (1), $|R_k|\le C(t^2+|e_{\rm loc}(k)|^2)$, with $\sum_k|e_{\rm loc}(k)|^2\le C\delta^2$. Consequently
$$
                 [V R]_2\lesssim_{\log} t^2(1+t s^2)+\delta^3
                                        \lesssim\mathcal E.         \tag{7}
$$
This takes care of the last term of the interior identity. It remains to bound $Vj$ in the weighted norm.

## 5. One use of the raw Wilson adjoint

For the basis colors $a$, let $W_{k,a}=V_{yk}O(x_k)a$, fixing $y$. Use the scaled raw derivatives $X$ of §1. On (1),
$$
       \|W\|_2\lesssim_{\log}\delta,\qquad
       \|XW\|_{\rm HS}\lesssim_{\log}g(1+\delta s)\lesssim_{\log} g.             \tag{8}
$$
For the differentiated $O$ this follows by (3) and the squared row bound on $V$. When differentiating $u$, the leading $\Pi$ in (3) acts on the array $A(y,x)H_0(x,k)$ as a contraction in $x$ for each $k$, up to bounded shifts and finite incidence. The input frame at each differentiating link is orthogonal. The sum of squared array entries over $x,k$ is $\lesssim_{\log}1$ by the kernel second norms. The remaining derivative row costs $C_{\log}g\delta$ at each $x$. For each $k$ multiply by $\sum_x |A(y,x)H_0(x,k)|\le C K_1(y,k)$, and use $\|K_1\|_2\lesssim s$. This proves (8).

The trace needs a separate bound. Write $T_y=\sum_{k,a}X_{k,a}W_{k,a}$. Differentiating $O$ costs $Cg S_y$. In the $u$ derivative the term $g\Pi(x+\alpha,k)O(x_k)a$ has zero cross product with $O(x_k)a$. Bound the other terms by (3) and Cauchy–Schwarz in $k$ against the row of $H_0$. Thus
$$
     |T_y|\lesssim_{\log}g\left(S_y+
                   \sum_x |A(y,x)|(K_4|u|)_{x+\alpha}\right),\qquad
      [T]_2\lesssim_{\log} g(1+s^2t).                              \tag{9}
$$
Indeed $[u]_2\le C(t+\delta/s^2)$, the sum of $|A|$ in either slot is $O(s^2)$, and $K_4$ costs a logarithm. No differentiated error was estimated by integrating its absolute value over all pairs of sites.

For a raw vector field $Y$, the [adjoint estimate (3)](WILSON_COMPOSITE_CURVATURE_BOUNDS.md#2-a-raw-divergence-estimate) gives
$$
  \mathbb E\left|\sum_{k,a}X_{k,a}^*Y_{k,a}\right|^2
      \le C\mathbb E(\|Y\|_2^2+\|XY\|_{\rm HS}^2),\qquad
  X_{k,a}^*=\mathcal J_{k,a}/g-X_{k,a}.
$$
It uses only bounded incidence and $b g^2=1$. Apply it to $Y=H W$ componentwise, taking tensor products for vector $H$. By the product rule,
$$
       H(Vj)_y=g\sum_{k,a} X_{k,a}^*(H W_{k,a})
                    +g\sum_{k,a}(X_{k,a}H)W_{k,a}+g H T_y .
$$
The first two terms have probability second norm bounded by $C_{\log}g(\delta+g)\mathscr N(H)$ at every $y$ by (8). The last one costs $C_{\log}g^2(1+s^2 t)\mathscr N(H)$ after taking spatial root mean square by (9). Both are $\lesssim_{\log}\mathcal E\mathscr N(H)$ since $g\le t\le\delta$. The adjoint calculation is valid first with smooth local extensions on the support of $H$, then for first Sobolev products by approximation on the compact link manifold at fixed volume. The chart margin allows a smooth extension equal to the original function throughout that support. Only the values and derivatives where $H$ or its weak gradient can be nonzero enter the estimate.

Combining these bounds with §§3–4 proves (2). The weight stayed inside the adjoint calculation. In particular the proof does not need an ordinary failure probability small compared to the selected mass.

[Application to the shell rotation](WILSON_TILED_SHELL_ROTATION.md) · [Finite checks](scripts/wilson_tiled_force_checks.py) · [Lean deductions](UnifiedTheory/Audit/WilsonTiledForceBounds.lean)
