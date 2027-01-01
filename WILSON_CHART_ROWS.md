# Linear tests in an open Coulomb patch up to its walls

29 December 2026 · Proof for review · [Larger window](WILSON_THREE_EIGHTHS_WINDOW.md) · [Path estimate](WILSON_QUIET_PATHS.md)

## 1. Setting and scales

Use the ordinary isotropic $SU(2)$ Wilson law on an even periodic four-dimensional rectangle, with probability Haar and coefficient $b=B^2$ multiplying each half trace. Set
$$
       g=B^{-1},\qquad s_0\asymp B^{1/2},\qquad
                  cB^{1/2}\le L\le C B^{3/4}.                      \tag{1}
$$
Use a dyadic $s_0\le\sqrt B$ a small enough fixed fraction of $\sqrt B$ for the stated margins. Take the periods at least $C_* L\log(2b)$, enlarging $C_*$ for any fixed patch constants. An open cube $P$ of side comparable to $L$ may also have a fixed number of larger enclosing cubes, of sides comparable to $L$ with fixed fractional margins. Use $O_p$ for every fixed finite probability moment including vector and matrix entries. Kernel notation is $K_j(x,y)=(1+|x-y|_\infty)^{-j}$ at cell bases, allowing bounded shifts. All constants may depend on the fixed enlargement factors.

Use the [open Coulomb section](WILSON_COULOMB_PATCH_MOMENTS.md) with scaled log $a_l$, scaled curvature $F_i=B\operatorname{Im}U_i$ in the frame, and vertex adjoints $r_x$ from raw coordinates to that frame. All links satisfy $a_l=O_p(1)$ including at the walls, $F_i=O_p(1)$, with a negligible failure probability $O_A(B^{-A})$ for each fixed $A$ at the chart cutoff $\max |a_l|\le B^{1/1000}$. The checks for extending that proof to (1) are as in [the earlier change of size](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart). In detail, the counting fourth-norm input requires $L\le C B$ and periods longer than twice the open side plus two. All sup-norm contractions and absorptions in §§3–5 of the section proof use $g L B^{2/1000}$ times fixed logarithmic powers tending to zero. The high counting moments for the maximum require only a polynomial relation between $L$ and $B$. The last annulus sum for the individual moments in §6 uses $g L B^{2/1000}=O(1)$. The implicit derivative bounds use $g L B^{1/1000}=o(1)$. Each property holds through (1). No infinite-grid limit of moments in that proof is used.

For differentiations use left-multiplication derivatives $D=g\nabla$ on the raw links and weighted adjoint $\delta=D^*$. Use nested chart cutoffs as in [the local score proof](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives), with the smaller supported where the next is one, and all equal to one on the common good event. All uses below involve polynomial numbers of terms and polynomial bounds on the larger charts, so cutoff derivatives and changes of cutoffs cost less than any prescribed inverse power in each fixed moment.

## 2. A short stencil in the surrounding cube

On a larger cube $P^+$ write the corresponding quantities with superscript $+$. Use a fixed root for this larger frame. For every face $i$ of $P$, including boundary faces,
$$
       F_i^+=\delta(\beta_{i,s_0}r^+_{\cdot})+O_p(g),\quad
       |\beta_{i,s_0}(e)|\le C K_3(i,e),\quad
       |(d\beta_{i,s_0})_j|\le C K_4(i,j).                          \tag{2}
$$
The vector adjoint in a color $u$ uses link velocity $\beta_{i,s_0}(e)(r_e^+)^{-1}u$. The oriented row is $d^*G_{s_0}(\cdot-i)$ supported at distance at most $C s_0$, with $G_{s_0}$ the compact scalar Green kernel. This is [the short force estimate](WILSON_COULOMB_FORCE_SQUARE.md) in a larger section. To check its use here, every force derivative input is in the radius-$O(s_0)$ interior stencil, including the partner computations. The absolute sums of $K_3(o,e)$ on that stencil are at most $C s_0$ for any root $o$, and $\log(2L)\le C\log(2s_0)$. In the double sum (6) there the $K_2$ kernels have squared sums $O(\log(2L))$ and all $K_2 K_3$ sums are bounded. The transported curvature estimate on the shorter scale is independent of the choice of section. Thus the proof gives (2) under (1). In particular it does not require the improved path estimate below.

## 3. A norm estimate for arbitrary deterministic rows

For a real row $w$ on faces of $P$ (zero-extended where necessary),
$$
   \boxed{\displaystyle
     F(w)=\sum_i w_i F_i
         =O_p\left(\left[\sqrt{\log(2L)}+\sqrt{g s_0 L}\right]
                                   \|w\|_2+g\|w\|_1\right).}       \tag{3}
$$
The coefficients need no difference bound. Put $O_i=r_i(r_i^+)^{-1}$ at the base of $i$, so $F_i=O_i F_i^+$. Use a free Haar common multiplier for the smaller section and its mean-zero lift from [the score proof](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives). This removes the root term in the derivative of $F_j$ in $P$. The higher frame may stay rooted. All functions entering the product test for the adjoint are smooth in this lifted space. In particular $O_i^T |F(w)|^{2k-2}F(w)$ is independent of the small frame's common multiplier. Its raw derivative can be evaluated with exactly the indicated lift. The estimates use only rotation-invariant norms in their conclusions.

Write $Z=F(w)$. Insert (2) on the first factor of $\mathbb E\langle\sum_i w_i O_iF_i^+,|Z|^{2k-2}Z\rangle$. The residual costs at most $C_k g\|w\|_1\|Z\|_{2k}^{2k-1}$. For the derivative of $O_i$ use
$$
         |D_e O_i|\le Cg(K_3(i,e)+K_3(o^+,e))
$$
on the charts, with $o^+$ the outer root. This follows from the pointwise infinitesimal rotation bound, omitting the small term if $e$ is outside $P$. Each of the two kernels has bounded product sum against $|\beta_{i,s_0}|$. Thus this derivative costs the same order as the residual.

For the derivative of $Z$, fix a unit $u$ and evaluate $D F_j$ on the vector of (2). At every boundary link $e$ of face $j$ the velocity in the smaller frame is $\beta_{i,s_0}(e) O_e u$. Here $O_e$ is the relative rotation at its tail. We have $O_e-O_j=O_p(g)$ by comparing the products of a bounded number of links in the two frames. Therefore the leading curl derivative is
$$
                (d\beta_{i,s_0})_j O_j u+
                      O_p\left(g\sum_{e\in\partial j}|\beta_{i,s_0}(e)|\right).
$$
This uses the entire boundary of that face, which is present even at a wall of $P$. By [the unrooted derivative (1)](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives), the remaining error is bounded in fixed moment norms by
$$
               C_p g\sum_{e\in P} K_3(j,e)|\beta_{i,s_0}(e)|.
$$
The first kernel in (2) for the curl has absolute row and column sums $O(\log(2L))$. The last product kernel has row and column sums at most $C Ls_0$ before the factor $g$, since the $K_3$ factor ranges over the patch and the other over its shorter stencil. These bounds also cover the finite boundary-link error without the curl. Cauchy–Schwarz or $2|w_i w_j|\le w_i^2+w_j^2$ therefore gives a partner cost at most
$$
             C_k(\log(2L)+gLs_0)\|w\|_2^2\|Z\|_{2k}^{2k-2}.
$$
In this computation the derivative of $z\mapsto|z|^{2k-2}z$ has norm at most $(2k-1)|z|^{2k-2}$. Hölder uses sufficiently high fixed moments of the coefficient errors. Normalize first by $\|w\|_2=1$ to absorb all negligible errors, then take roots of the moment inequality and use homogeneity. This proves (3) and applies also to any finite sum of row types. The same estimate is available in any one cube by providing one more surrounding cube.

## 4. Link tests

The open inverse $T=d^*\Delta_2^{-1}$ has kernel bounded by $C K_3$ and $Td a=a$ by the divergence condition. The log expansion gives $da=F+O_p(g)$ per face. From (3) every real row $v$ on links satisfies
$$
 \boxed{\displaystyle
 a(v)=O_p\left(B^{1/8}
          \left[\sum_{l,k}|v_l v_k|K_2(l,k)\right]^{1/2}
                                     +g L\|v\|_1\right).}          \tag{4}
$$
Indeed $\|vT\|_1\le C L\|v\|_1$, $\|vT\|_2^2$ is bounded by that double sum times a constant using $K_3*K_3\le C K_2$, and $\sqrt{g s_0 L}\le C B^{1/8}$. In particular for $|v_l|\le C K_3(f,l)$, (4) gives
$$
               a(v)=O_p(B^{1/8}\sqrt{\log(2L)}+gL^2)
                                    =O_p(B^{1/2}) .                 \tag{5}
$$
Use $\|vT\|_2^2\le C\sum_e K_2(f,e)^2\le C'\log(2L)$ directly. The conclusion still holds after convolving the row majorant with any uniformly summable nonnegative kernel, by taking a weighted sum of the translated estimates. A fixed power of a logarithm on the row can instead be absorbed as the corresponding factor in (5).
