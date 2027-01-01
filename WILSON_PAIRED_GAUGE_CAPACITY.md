# A force correction beyond the square-root radius in the Wilson law

29 December 2026 · Analytic argument for review · [Pointwise capacity](WILSON_SHARP_GAUGE_CAPACITY.md) · [Two-form identity](WILSON_ROTATION_CURRENTS.md#3-a-sufficient-estimate-permitting-all-pairs-of-links) · [Effect on a selected root](WILSON_PAIRED_CHARGE_SELECTION.md)

## 1. A localized inequality

Take the periodic four-dimensional $SU(2)$ Wilson law with density proportional to $\exp(-\beta S)$, $S=\sum_p (1-\operatorname{Re}U_p)$. Use quaternion units, the unit $S^3$ metric, and an oriented root link with tail zero. Denote by $r_k$ the Euclidean distance of the midpoint of link $k$ from that of the root, in lattice units. Write
$$
    g=\beta^{-1/2},\quad \tfrac12<v<\tfrac35,\quad
    M=\lfloor\beta^v\rfloor,\quad s=\lfloor\beta^{1/5}\rfloor .
$$
Assume all periods exceed $10^4 M$. For $f$ an adjoint triple at zero, invariant at the other vertices of the patch, put
$$
     G(f)=\mathbb E\sum_{k\in F}(1+r_k^2)|D_k f|^2,\qquad
     F=\{k: |x(k)|_\infty\le 2M\},
$$
where $x(k)$ is the tail, $D_k$ is the unscaled link derivative, and derivative norms are Hilbert–Schmidt. Only gauge identities for vertices of radius at most $M+1$ are needed. One may use arbitrary external links as parameters subject to these identities. Use finite first Sobolev norm in the free variables.

There is a gauge-invariant event $\mathcal H$ depending only on the configuration in a cube of radius $100M$ about zero, with
$$
                \Pr(\mathcal H^c)=O_N(\beta^{-N})\quad
                        \text{for every fixed }N>0,
$$
such that uniformly for these triples,
$$
 \boxed{\displaystyle
      G(f)\ \ge\
        \left(\frac{4v}{\pi^2}-o(1)\right)(\log\beta)
                         \mathbb E[1_{\mathcal H}|f|^2].}             \tag{1}
$$
In particular if $\|f\|_\infty/\|f\|_2$ has fixed polynomial growth, the full squared mass can be used with an $o(1)$ adjustment. The same holds with any fixed $L^{2+\delta}$ norm in the numerator. The limiting coefficient as $v\uparrow3/5$ is $12/(5\pi^2)$, compared with $2/\pi^2$ from the pointwise rotation cost $4\pi^2/\log\beta$. The gain comes from an integrated skew derivative. The pointwise capacity itself retains its old asymptotic.

We will also give an ordinary-law residual estimate without a cutoff. These conclusions refer to the microscopic configuration gradient. They do not give a mass in physical units. Even in (1) the factor on the right after comparison with link resampling is of order $(\log\beta)/\beta$.

## 2. A differentiable common frame

Fix $\epsilon>0$ sufficiently small in terms of $3/5-v$, for example $(3/5-v)/100$. Write $A=\beta^\epsilon$. Define
$$
       T=\max_{\mathcal R}
       \frac{|1-U_{\mathcal R}|}{g A\,d(\mathcal R)^{1/2+\epsilon}},
       \qquad \mathcal H=\{T\le1\},
$$
over nondegenerate coordinate rectangles in the indicated cube of radius $100M$, with $d$ the longer side. The [strip moments including the extension](WILSON_LONG_STRIPS.md#9-keeping-the-first-marked-link-at-every-derivative-order) give the probability assertion. Indeed $200M<\beta/16$ eventually, and in the absence of the logarithmic period margin one tiles at side $\lfloor M/(2\log H)\rfloor$ with $H$ as in that argument. This only costs $O((\log H)^2)$ pieces for a large rectangle, absorbed by taking exponent loss $\epsilon/2$ before tiling. Sum over polynomially many tests, using arbitrarily high fixed moments. The product-metric Lipschitz constant of $T$ is $O((g A)^{-1})$ since a simple rectangle uses at most $4d$ links, once each.

Here are explicit smooth matrix functions $O_x$ of norm at most one. On $T\le2$ they are rotations $\operatorname{Ad}_{p_x}$ and on that set the transformed links $W_{xz}=p_x U_{xz}p_z^{-1}$ satisfy
$$
 \begin{split}
    &|1-W_{xz}|\le C g A,\\
    &|1-W_{\rm segment}|\le C g A\,d^{1/2+\epsilon}
 \end{split}                                                        \tag{2}
$$
on every straight segment of length $d\ge1$ in the cube of radius $2M+2$. Everywhere, each derivative of $O_x$ with respect to **one** raw link is at most $C\log\beta$.

For the construction use quaternion averaging as in [the frame recursion](WILSON_UNIFORM_PATH_GAUGE.md#2-keeping-the-path-estimate-on-all-shorter-scales), starting with ordered coordinate transport $P(x,y)$ from $y$ to $x$ at radius three. Thus $P(x,y)$ is the product on the path starting at $x$ and ending at $y$ in the link convention. Use
$$
         L_{2t}(x,y)=\sum_z w_t(x-z)L_t(x,z)P(z,y),\qquad
         w_t(u)=(2t-1)^{-4}1_{\{|u|_\infty\le t-1\}},
$$
with $|x-y|_\infty\le2t$. Use the first final radius $t_*\ge 2M+2$ and center zero. The estimates use only descendants within the stated enlarged cube. Each summand in the expanded recursion is a unit word with $O(\log\beta)$ coordinate paths. Each such path uses a given link at most once. Hence $|L|\le1$ and the required one-link derivative bound holds. Use the adjoint of the conjugate of $L_{t_*}(x,0)/|L_{t_*}(x,0)|$, multiplied by a smooth cutoff of its pre-normalization length, equal to one from $3/4$ and zero through $1/2$. This gives $O_x$.

For detail, on $T\le2$ the discrepancy $|L_t(x,y)-P(x,y)|$ is $O(g A t^{1/2+\epsilon})$ by sorting the two joined paths using a bounded number of rectangles at each scale and summing geometrically. For $x,x'$ separated along a coordinate by $d$, start at $t\asymp d$ or three. The discrepancy $|L_t(x,y)-P(x,x')L_t(x',y)|$ there has the same bound. At each doubling the common part of the two weight lists propagates this discrepancy. On the remaining mass $O(d/t)$ subtract the common $P(x,y)$ from both outputs after transporting to $x$. Thus the increase is $O(g A\,d\, t^{-1/2+\epsilon})$, summable from $t\asymp d$. The final frames have length at least $3/4$ since $g A M^{1/2+\epsilon}=o(1)$. Normalization is Lipschitz there and commutes with left unit multiplication. This proves (2) directly in unit quaternions. No derivative of a discontinuous choice of lift occurs.

## 3. Approximating the connection by a gradient and a force

In this section work on $T\le2$. Index positive links by their tails and axes. Write $u=\operatorname{Im}W$, let $\nabla$ be the forward vertex difference (head minus tail) and $d$ the ordinary curl, with the counting adjoints denoted by stars. For left multiplication fields $X_{k,a}(U_k)=a U_k$ with $a$ a unit quaternion axis, write $J_k$ for the three derivatives of $S$. In the common frame
$$
      j_k=O_{x(k)}J_k,\qquad
      j=d^*d u+O(g^2 A^2).
$$
This uses only fixed-frame gauge covariance of the force at each configuration. The quadratic Taylor term in the action near identity is $\sum |du|^2/2$ and every force has bounded local stencil. All pointwise estimates below use links within the buffered patch and are uniform there.

Let $K=G_s$ be the [even cutoff Green function](WILSON_COMPOSITE_CURVATURE_BOUNDS.md#1-compactly-supported-bands) with smooth radial cutoff equal to one near zero and zero outside radius $s$. Apply it separately on each axis. Then $\Delta K=\delta_0-\psi$ for the positive scalar Laplacian, where $\psi$ has size $O(s^{-4})$, first differences $O(s^{-5})$ and range $s+1$. Also
$$
 \|K\|_{\ell^1}\le C s^2,\qquad
 \|\nabla K\|_{\ell^1}\le C s,\qquad
 \|\nabla^2 K\|_{\ell^1}\le C\log(2s).
$$
Define $\xi=\nabla^*K*u$ with the meaning $\nabla^*(K*u)$. Then $|\xi|\le C g A s$. The identity $\Delta=d^*d+\nabla\nabla^*$ on links and the preceding force expansion give
$$
       u=\nabla\xi+K*j+E,\qquad
       |E|\le C\big(g A s^{-1/2+\epsilon}+g^2 A^2 s^2\big)=:E_* .
                                                                    \tag{3}
$$
Indeed the remaining average $\psi*u$ in each direction uses parallel lines of length $O(s)$. Every partial sum of $u$ on such a line has size at most $C(g A s^{1/2+\epsilon}+g^2 A^2 s^2)$ by (2) and expanding the word, since $g A s=o(1)$. Summation by parts along that direction costs $C/s$ by the support and first differences of $\psi$. This proves (3). In particular $M E_*$ decays by a fixed power of $\beta$. The two powers before the $\epsilon$ losses are $v-1/2-1/10$ and $v-1+2/5$.

Use $\phi_y=1$ through Euclidean radius one, zero from $M$, and $\log(M/|y|)/\log M$ in between. We also allow an inner plateau through $M_0=\lceil 2\beta^a\rceil$ with $1/5<a<v$, changing the denominator to $\log(M/M_0)$. Use $\Phi_k=\phi_{x(k)}$. For later use
$$
 C_l=\sum_{k\parallel l} K(x(l)-x(k))(\Phi_k-\Phi_l) j_k ,
 \qquad
 |C_l|\le C\left(g A\min(s,s^2/(1+r_l))+g^2 A^2s^2\right).           \tag{4}
$$
Here $k\parallel l$ means equal positive axes. To see this use $d^*d u$ for the linear part and move one difference to the product kernel. For $r_l\le 3s+10$ the derivative on $K$ costs $C s$. The derivative on $\Phi$ costs at most
$\sum_{|y-x(l)|\le s+2} C(1+|y-x(l)|)^{-2}(1+|y|)^{-1}\le C s$,
by splitting at half the center radius or summing dyadically. Farther away, the profile difference is $O(s/(1+r_l))$ and its edge difference is $O(1/(1+r_l))$. This proves (4), keeping the factor $g A$ from $du$. With the larger plateau $C_l=0$ whenever $r_l\le M_0-s-3$.

## 4. The skew term and its derivatives

All coefficients here are in raw left multiplication frames. For a fixed root vector $e$ set $e'=O_0 e$, write $\operatorname{ad}_e u=[e,u]=2e\times u$, and use the skew block matrix
$$
 M^e_{lk}=1_{k\parallel l} K(x(l)-x(k))\,
             \frac{\Phi_k+\Phi_l}{2}
             O_{x(l)}^\top\operatorname{ad}_{e'}O_{x(k)} .           \tag{5}
$$
In this formula only, $M^e$ denotes a matrix, with $M$ still the radius. Zero entries outside $F$ are understood. In fact the support in either slot is inside radius $M+s+2$. This includes diagonal blocks. Let $W_0$ be the diagonal matrix of weights $1+r_k^2$ repeated on the three components. For $|e|\le1$ the [Green function Schur bound](WILSON_GREEN_KERNEL_BOUNDS.md#1-operator-cost-with-arbitrary-rotations-of-individual-blocks) and the absolute row sums show
$$
 \|W_0^{-1/2}M^e W_0^{-1/2}\|\le C,\qquad
 \|M^e\|\le C s^2,\qquad
 \|W_0^{-1/2} M^e\|\le C s.                                        \tag{6}
$$
For the last estimate factor the dominating positive convolution by the kernel of the infinite Green function, restricted to $|x-y|\lesssim s$. More explicitly one may take the positive semidefinite matrix $P$ of the **full** infinite Green function on each cube of side $10s$ separately. There $\|P\|\le C s^2$ by row sums and $\|W_0^{-1/2}P W_0^{-1/2}\|\le C$, so $\|W_0^{-1/2}P\|\le C s$ by the square root. Partition outputs into disjoint $s$-cubes and enlarge each to include the contributing inputs. Dominate block norms by $C P$, then sum squares using bounded overlap.

Use single-component indices $j,l$ in the next formula, writing $X_j$ for the corresponding left multiplication field. For a Lipschitz scalar cutoff $\chi$ put $N=\chi M^e$. Define
$$
 Z_l(N)_{\rm comp}=\sum_j\big(N_{lj}J_j-\beta^{-1}X_j N_{lj}\big),
 \quad
 Z(N)=\sum_l Z_l(N)_{\rm comp} X_l
                  -\frac{1}{2\beta}\sum_{l,j}N_{lj}[X_j,X_l].
$$
The first expression denotes the component before the bracket term. Integration by parts in product Haar gives, for any smooth one-form $\alpha$,
$$
       \mathbb E\alpha(Z(N))
           =\frac{1}{2\beta}\mathbb E\sum_{l,j}N_{lj}
                                                  d\alpha(X_j,X_l). \tag{7}
$$
Indeed the derivative of $\alpha(X_l)$ against $X_j$ yields the force and coefficient derivative displayed above. Skew symmetry gives the other half of the exterior derivative. The bracket is essential on a single link. This also works for Lipschitz coefficients by weak differentiation. At $\chi=1$ the discrepancy between $Z(M^e)$ and $M^e J$ in each output slot is at most $C g^2 s^2\log\beta$ by the one-link derivative in §2, the absolute kernel sum and bounded brackets at a link. At general $\chi$ there is exactly one further term,
$$
                 Z(\chi M^e)=\chi Z(M^e)-g^2 M^e D\chi              \tag{8}
$$
in component notation. Thus one may use a common field-dependent gauge in the tensor, paying for its derivatives in the formula.

## 5. The velocity that remains

On $T\le2$ use vertex colors $b_y$, supported in radius $M$, given in the common frame by
$$
           O_y b_y=\phi_y(e'+[e',\xi_y-\xi_0]).
$$
They have $b_0=e$. Write $V^e_l=b_y U_l-U_l b_z$ for $l=(y,z)$, identified with its left component by multiplying on the right by $U_l^{-1}$. This pointwise gauge velocity needs no derivatives of $b$. With $Y^e=V^e-Z(M^e)$, (3)–(5) give
$$
 O_y Y_l^e=(\phi_y-\phi_z)e'+\mathcal E_l^e,\qquad
 |\mathcal E_l^e|\le C\left(E_*+g^2s^2\log\beta+
                  g A s|\phi_y-\phi_z|+|C_l|\right)|e|.             \tag{9}
$$
Indeed $O_y V^e_l$ is $O_y b_y-\operatorname{Ad}_{W_l} O_z b_z$. Expansion gives the scalar difference and $\phi_y[e',u_l-(\nabla\xi)_l]$ up to the displayed errors. The sign uses $\operatorname{Ad}_{W_l}a=a+[u_l,a]+O(g^2 A^2)|a|$. The term $M^eJ$ transformed at $y$ is $\phi_y[e',(K*j)_l]+\tfrac12[e',C_l]$. This is the cancellation. In particular, for some $\rho>0$,
$$
      \|e\mapsto W_0^{-1/2}\mathcal E^e\|_{\rm op}=O(\beta^{-\rho}).
$$
For the constant per-slot errors, $\sum_{k\in F}(1+r_k^2)^{-1}=O(M^2)$. For (4) the first part costs $O(g A s^2\sqrt{\log\beta})$ in norm by splitting at $3s+10$. The scalar difference obeys the [radial sum](WILSON_RADIAL_GAUGE_COST.md#3-the-scalar-constant)
$$
       L_0=\sum_{l=(y,z)}\frac{(\phi_y-\phi_z)^2}{1+r_l^2}
               =\frac{2\pi^2}{\log(M/M_0)}+O((\log\beta)^{-2}),     \tag{10}
$$
where $M_0=1$ for the first profile. The leading map in (9) is a scaled isometry of the input color space with norm $\sqrt{L_0}$.

As a separate consequence, use $V^e$ supported just at the root vertex on $T>2$, and keep (5) uncut everywhere. All velocities then have at most polynomial size, even on that exceptional set. For the first profile, in every fixed probability norm $L^p$, $1\le p<\infty$,
$$
    \left\|\ \|e\mapsto W_0^{-1/2}Y^e\|_{\rm op}^2
                      -\frac{2\pi^2}{v\log\beta}\ \right\|_{L^p}
                               =O_p((\log\beta)^{-2}).              \tag{11}
$$
The uncorrected pointwise minimum in the [sharp capacity theorem](WILSON_SHARP_GAUGE_CAPACITY.md#1-a-weighted-green-function) has leading constant $4\pi^2$. Here the velocity subtracted from a gauge rotation has controlled integrated pairing and can depend on all the links.

## 6. Localizing before integration

Use $\chi=1$ on $T\le1$, zero from $T=2$, linear in between. Write $U_f=\mathbb E\chi |f|^2$. Apply (7) to $\alpha^e=\langle[e,f],df\rangle$ for each basis vector $e$. Its exterior derivative contains only products of first derivatives because the two second derivatives cancel against the bracket. By (6),
$$
       \left|\sum_e\mathbb E\langle[e,f],D f[Z(\chi M^e)]\rangle\right|
                                                 \le C G(f)/\beta .
$$
For the cutoff term of (8) we may and do replace the above linear cutoff by its square, so that $|D\chi|\le C\sqrt\chi/(g A)$. By (6), its pairing costs at most $C(g s/A)\sqrt{U_f G(f)}$. Finally $D f[V^e]=[e,f]$ by the separate infinitesimal vertex identities. Pairing with these commutators and using (9) gives
$$
    8 U_f\le
     \sqrt{8 U_f G(f)}\,\big(\sqrt{L_0}+O(\beta^{-\rho'})\big)
                          + C G(f)/\beta                            \tag{12}
$$
for some $\rho'>0$. Here the Hilbert–Schmidt norm squared of $e\mapsto[e,f]$ is $8|f|^2$. The norm of the product of the weighted differential with the residual map uses the **operator** norm of the latter, so there is no extra factor of three. These calculations first apply to smooth gauge-covariant readings, then by approximation and compact gauge averaging at fixed mesh to the stated space. Alternatively only the finitely many weak vertex identities and (7) for the integrated pairing are needed.

If $U_f>0$ divide by it. On a subsequence with $G(f)/(U_f\log\beta)$ bounded the second term tends to zero. Squaring the remaining inequality gives (1) since $\chi=1$ on $\mathcal H$. The statement is immediate for zero retained mass or a divergent ratio. Equation (12) also works summed over any finite list of roots and triples, with the same constants, by Cauchy–Schwarz. See [the response calculation](WILSON_PAIRED_CHARGE_SELECTION.md) for smaller weights near the root.

