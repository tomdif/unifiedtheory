# Moving the color test through a Wilson conditional update

29 December 2026 · Analytic argument for review · [Deterministic kernel](WILSON_SYMMETRIC_SHELLS.md) · [Symmetric response](WILSON_SYMMETRIC_COLOR_CHARGE.md) · [Selected gauge](WILSON_SELECTED_SQUARE_ROOT_GAUGE.md)

## 1. Two identities and the differentiated tests

Take periodic four-dimensional $SU(2)$ Wilson probability at half-trace coefficient $\beta$. Let $h$ be a bounded measurable gauge-invariant scalar, $P_i$ the mean conditional on all links except $i$, and $Q_i=1-P_i$. Use the [conditional colors](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response)
$$
   \xi_i=\operatorname{Im}(U_i m_i^{-1})/\sigma_i,\qquad
   c_i=P_i(\xi_i h)/\sqrt{C},\quad
   C=\sum_i\|P_i(\xi_i h)\|_2^2>0 .
$$
Here the pole $m_i$ is the normalized staple sum, with a fixed staple as equivariant fallback, and the scalar $\sigma_i$ gives $P_i\xi_i\xi_i^\top=I$, $P_i\xi_i=0$. If $i,j$ are distinct noncofacial links, define $M_{ij}=P_j(c_i\xi_j^\top)$. Then
$$
       M_{ij}=\frac1{\sqrt C} P_i P_j(\xi_i\xi_j^\top Q_iQ_j h)
             =M_{ji}^\top,\qquad
       \|M_{ij}\|_2^2\le C^{-1}\|Q_iQ_j h\|_2^2.                   \tag{1}
$$
These are exact, since given the exterior of the pair its two laws are independent and neither pole uses the other link. The nine products of components are conditionally orthonormal. Matrix norms without a subscript inside expectations are Hilbert–Schmidt.

Use $R(c)e=[e,c]$. For $i=(x,\mu)$ and a vertex $y$, choose a real matrix $T_{i,y}$ taking color at $y$ into color space at $x$, supported on a finite patch. Its entries can use the whole configuration. For $j=(y,z)$ let
$$
     V_{ij}=T_{i,y}-T_{i,z}\operatorname{Ad}_{U_j}^{\top}.
$$
Write $X_{jb}$ for the field multiplying $U_j$ on the left at basis speed $b$, $J_j$ for the left force of the unscaled sum of plaquette prices, and
$(\operatorname{div}_j V_{ij})_a=\sum_b X_{jb}(V_{ij})_{ab}$. For bounded tests with first derivatives in $L^2$ the weak gauge identity is
$$
 \boxed{\displaystyle
     \sum_i\mathbb E\langle R(c_i),T_{i,x}\rangle
       =\sum_{i,j}\mathbb E\left\langle Q_j c_i,\
                       \beta V_{ij}J_j-\operatorname{div}_j V_{ij}\right\rangle .}
                                                                    \tag{2}
$$
Indeed for a smooth equivariant $c_i$, contracting the infinitesimal vertex identities with $T$ gives $\sum_j\langle D_j c_i,V_{ij}\rangle$ on the right before integration. The variation at the head has left component $-\operatorname{Ad}_{U_j}e$, accounting for the transpose. Haar integration by parts gives the displayed divergence and force. The vector paired with $Q_j c_i$ has conditional mean zero at $j$. For general $c_i$ the same proof uses the distributional vertex identities, which follow by differentiating the gauge action against smooth tests. The measure is gauge-invariant and each $c_i$ is bounded at fixed mesh. Approximation in the product Sobolev space, or smooth approximation in the coordinates of differentiation only, gives (2). The test coefficients need no covariance. In particular (2) does not differentiate $h$.

Two useful estimates for a matrix $B$ on this product are
$$
 \begin{aligned}
    \|\beta B J_j-\operatorname{div}_j B\|_2^2
       +\|\beta |J_j|\, B\|_2^2
             &\le C_1\big(\beta\|B\|_2^2+\|D_j B\|_2^2\big),\\
    \|Q_j B\|_2^2&\le C_1\beta^{-1}\|D_j B\|_2^2
              \quad\text{if } B=0\text{ where }|\Sigma_j|<3 .
 \end{aligned}                                                       \tag{3}
$$
Here $\Sigma_j$ is the sum of six staples. In the first inequality integrate $\beta J_{jb}|B|^2$ against the score in the same component. The derivative of the force is bounded by six and the derivative of $|B|^2$ is bounded by $2|B||D_j B|$. Absorb half the score square. The divergence costs at most three times the squared derivative.

For the second bound, condition on the exterior. For tilt $\lambda=\beta|\Sigma_j|\ge 3\beta$, use $t=\operatorname{Re}(U_jm_j^{-1})$ and $L=-\Delta-\lambda\nabla t\cdot\nabla$ on the unit three-sphere. The Bochner potential on one-forms is $2+\lambda t$. For the positive scalar $w$ given by $(\log w)'=-\lambda a(t)$, $a(t)=(2-t)/6$, one has
$$
   2+\lambda t+Lw/w=
   2+\lambda t^2/2+
       \big(\lambda^2 a(1-a)-\lambda/6\big)(1-t^2)
                                  \ \ge\ \lambda/2 \quad(\lambda\ge5).
$$
Expanding $\int w^2|\nabla(v/w)|^2$ for a vector field $v$ gives the lower bound $\int|\nabla v|^2\ge\int (Lw/w)|v|^2$ with the conditional weight. Apply this to the gradient of a first nonconstant eigenfunction in the integrated Bochner formula. Compactness gives the conditional Poincaré bound. The small-tilt event in (3) is exterior-measurable and the test is identically zero there.

Finally
$$
       \beta J_j=\lambda\sigma_j\xi_j,\qquad
       (\lambda\sigma_j)^2=\lambda P_j t\le 6\beta .                \tag{4}
$$
This follows by integrating $\Delta t=-3t$, $|\nabla t|^2=1-t^2$ against the tilted measure. The ratio $\lambda\sigma_j/\sqrt{6\beta}$ tends uniformly to one where $|\Sigma_j|=6-o(1)$ by ordinary cap concentration.

## 2. Inputs at one range of radii

Suppose $\beta\to\infty$, $0<a<b<1/2$, $d=2\beta^a$, $D=\beta^b/2$. Choose $b<w<1/2$ and $l=\lfloor\beta^w\rfloor$. Use the following assumptions, verified for the [application](WILSON_SYMMETRIC_COLOR_CHARGE.md). The periods exceed $100l$. Let $r_{ij}$ be Euclidean midpoint distance in ticks, and $\nu$ the probability on roots and fields with weights $|c_i|^2$.
* We have $\mathcal A=\sum_{i,j}\|Q_j c_i\|_2^2=o(1)$ and
$$
           \sum_{2\le r_{ij}\le 3D} r_{ij}^2\|Q_j c_i\|_2^2
                                           =O((\log\beta)/\beta).   \tag{5}
$$
* With $\nu$-probability tending to one, a cube of maximum radius $10l$ around the root tail admits a gauge with fourth counting norm of the internal link chords to identity at most $\tfrac14 h_0$, where $h_0=\beta^{-\eta}$ for some $\eta>0$. Decrease $\eta$ if necessary so that $2b+2\eta<1$ and $\eta<1/4$.
* Under $\nu$, $\sqrt\beta$ times the largest plaquette chord in a cube of any fixed radius around the root is tight.

We claim that for the annulus $\mathcal I=\{(i,j):d\le |y-x|\le D\}$ of **tail distances**, there are matrices $K_{ij}$ supported there for which
$$
 \begin{aligned}
       8+o(1)&=\sqrt{6\beta}\sum_{\mathcal I}\mathbb E
                                      \langle M_{ij},K_{ij}\rangle,\\
       \sum_{\mathcal I} r_{ij}^{-2}\mathbb E
                      \|\mathscr S K_{ij}\|^2
          &\le \frac{8\pi^2+o(1)}{L}, \qquad
                     L=\log(D/d)+O(1).
 \end{aligned}                                                       \tag{6}
$$
The important point is the constant in the second line after symmetrization.

For the test use $f_i=72\beta(L_{\rm all}+72\beta)^{-1}c_i$ with the unscaled configuration diffusion on **all** links. By the [unweighted smoothing inequality](WILSON_WEIGHTED_COLOR_CHARGE.md#2-a-weighted-smoothing-inequality-at-arbitrary-coupling),
$$
    \sum_i\|f_i\|_2^2\le1,\qquad
    \sum_i\|f_i-c_i\|_2^2=o(1),\qquad
    \sum_{i,j}\|D_j f_i\|_2^2\le 72\beta\mathcal A=o(\beta).         \tag{7}
$$
These functions are bounded at fixed mesh by the Markov resolvent. Only the last bound will be used to differentiate them. It need not have a specified power saving.

## 3. A frame that can be differentiated

For a tail $x$ let $A_x$ be the minimum fourth norm of internal link chords over gauges on the cube of radius $4l$ around $x$. Choose $\chi_x$ one for $A_x\le h_0$, zero for $A_x\ge2h_0$, interpolating linearly. Its one-link Lipschitz constant is at most $1/h_0$ by using the same gauge in both minima. Where $A_x<3h_0$, choose a rooted Coulomb gauge $p^x_y$ on that cube, $p^x_x=1$. It satisfies
$$
 \left(\sum_{j=(y,z)} |1-p^x_y U_j (p^x_z)^{-1}|^4\right)^{1/4}
          \le C h_0\log\beta,\qquad
                   |D_j p^x_y|\le C .                              \tag{8}
$$
For the first bound take principal logs after minimizing and apply the [restoring contraction](WILSON_OPEN_CUBE_GAUGE.md#2-extension-by-a-single-layer). The [rooted chart](WILSON_OPEN_CUBE_GAUGE.md#3-rooted-integration) is unique and nonsingular in this region. To see the second bound, differentiate at a field already in this gauge. The perturbation of link logs induced by varying a single raw link has second norm $O(1)$. The derivative of the restoring gauge with vertex parameter $v$, after projecting onto gradients, has leading operator the vertex difference and remainder bounded in second norm by $C\|a\|_4\|v\|_4$ where $a$ are the new logs. One can solve first with $v$ of mean zero, since common rotations change $a$ by a co-closed bracket. By the [open Sobolev bound](WILSON_OPEN_CUBE_GAUGE.md#1-uniform-estimates-in-the-counting-norms) $\|v\|_4\le C\|\nabla v\|_2$. Absorb the error and subtract the value at the root, bounded by the same fourth norm. This gives (8), including in raw unit-speed coordinates by isometry. This argument uses an already small representative. The total plaquette action on this cube need not be small.

Modify $p^x_y$ at $|y-x|_\infty\le10$ to be transport from $y$ to $x$ along a fixed coordinate path (product starting at $x$). This makes the transformed links with $r_{ij}<2$ products of a bounded number of conjugated nearby faces by sorting the two paths. In the unmodified gauge each such path, including all those to radius ten, is within $O(h_0\log\beta)$ of one, so (8) still holds with a larger constant even across the interface. Write $O^x_y=\operatorname{Ad}_{p^x_y}$ for the modified frames.

Use a second cutoff $\zeta_x$ on the maximum chord of all internal faces of the cube of maximum radius five around $x$, one through $K_0/\sqrt\beta$ and zero from $2K_0/\sqrt\beta$, with
$$
             K_0=\min(\log\beta,(\mathcal A+\beta^{-1})^{-1/4}).
$$
Its one-link derivative costs $O(\sqrt\beta/K_0)$ and is supported only at links internal to this cube. Each such link has transformed chord $O(K_0/\sqrt\beta)$ on the active cutoff, since the coordinate path sorting stays inside that same cube. This applies in particular when $r_{ij}<2$. Both cutoffs retain all but $o(1)$ squared mass of $c$, and also of $f$ by (7).

## 4. The angular test and its deterministic comparison

Use the notation $h'=y-x$, $r=|h'|$, $n=h'/r$, and $\psi,H,L,p_r$ of the [annular calculation](WILSON_SYMMETRIC_SHELLS.md#1-the-estimate), with endpoints $d,D$ as above. Define
$$
 \begin{aligned}
   u^x_\alpha(r)&=\sum_z p_r(z-x)O^x_z f_{z\alpha},\\
   T_{i,y}&=\chi_x\left\{\zeta_x\frac{H(r)}{L}R(f_{x\mu})
       +\frac{\psi(r)}{3L} n_\mu\sum_\alpha n_\alpha R(u^x_\alpha(r))\right\}O^x_y,\\
   K_{ij}&=\chi_x\frac{\psi(r)}{Lr}
        R\left(\zeta_x n_\nu f_{x\mu}
            -\tfrac13\sum_\alpha B_{\mu\nu\alpha}(n)u^x_\alpha(r)\right)O^x_y ,
 \end{aligned}                                                       \tag{9}
$$
where $B_{\mu\nu\alpha}=\delta_{\mu\nu}n_\alpha+n_\mu\delta_{\nu\alpha}-2n_\mu n_\nu n_\alpha$. Take zero for each term off its support. The gauge construction is used strictly inside its domain, with the product taken zero across the outer cutoff. At $y=x$ the test is $\chi_x\zeta_x R(f_i)$. Thus the left side of (2) is $8+o(1)$ by (7) and the cutoff assertions.

For clarity let $\widetilde V_{ij}$ be the difference of the two expressions for $T$ in (9) using **the same final factor** $O^x_y$ at both ends, before multiplication by any link. Then
$$
 \begin{aligned}
   \sum_{\mathcal I}r_{ij}^{-2}\mathbb E\|K_{ij}\|^2&=O(1/L),\\
   \sum_{\mathcal I}r_{ij}^{-2}\mathbb E\|\mathscr S K_{ij}\|^2
                                                    &\le(8\pi^2+o(1))/L,\\
   \sum_{2\le r_{ij}\le3D}r_{ij}^{-2}\mathbb E
                             \|V_{ij}-K_{ij}\|^2 &=o(1/L).
 \end{aligned}                                                       \tag{10}
$$
Here and below $V_{ij}$ uses the full $T$ as in §1. We give the details of the reduction to a common frame, since an independent norm bound for each order of a pair would lose the second line.

First remove $V-\widetilde V$. A convenient dominating square for the color factors is
$$
           W_x=\sum_{|z-x|\le D}
             (1+|z-x|)^{-4}\sum_\alpha |f_{z\alpha}|^2 .
$$
It dominates the squared size of $f_{x\mu}$ and of $u^x_\alpha(r)$ on the indicated supports up to a fixed factor by Jensen. Moreover $\sum_x\mathbb E W_x=O(\log\beta)$. By (8) and Cauchy–Schwarz,
$$
   \sum_{2\le r_{ij}\le3D} r_{ij}^{-2}\mathbb E
                    \|V_{ij}-\widetilde V_{ij}\|^2
     \le C\sqrt{\log\beta}\,(h_0\log\beta)^2\sum_x\mathbb E W_x
     =o(1/L) .
$$
In the velocity difference the factor is $O^x_y-O^x_z\operatorname{Ad}_{U_j}^{\top}$, controlled by the chord of the transformed link.

Both $\widetilde V$ and $K$ are supported on $d-1\le r\le D+1$ and have norm bounded by
$$
       \frac{C}{Lr}\left(|f_{x\mu}|
             +r^{-4}\sum_{|z-x|\le r/4,\alpha}|f_{z\alpha}|\right). \tag{11}
$$
This follows by taking the difference of the scalar coefficients in (9), including the normalizer of $p_r$. In the angular term each individual averaged coefficient after taking the difference is $O(1/(Lr^5))$. Squaring (11), summing first over $x$ at fixed $h'$ by Jensen and then over $h'$ with the inverse weights proves the first line of (10). The same estimate applies to $\widetilde V$.

Partition each lattice axis into intervals of lengths between $l$ and $2l$, then shift the resulting box partition uniformly on the torus. In estimating (10) we may drop pairs crossing boxes at squared error $O((D/l)/L)$ averaged over shifts, by (11) and the same bound for the transposed contributions. In same-box terms we may replace $f$ in the averages by zero outside that box at the same squared cost. Indeed the chance for any contributing $z$ to be separated from $x$ is $O(D/l)$, independently of the configuration. Apply Jensen before averaging. These steps may be done with the square root of the summed norm, treating the random shift as one further probability coordinate.

In each box containing any $x$ with $\chi_x\ne0$ use the frame from one such $x$ on the entire box. Denote it by $P_z$ in adjoint coordinates. The other active frames agree up to their root rotation to error $O(h_0\log^2\beta)$, uniformly for all box sites,
$$
                     \|O^x_z-P_x^\top P_z\|\le C h_0\log^2\beta .
$$
Indeed in quaternions the ordinary edge differences of the ratio of the two gauges are bounded by the two transformed chords. Its fourth gradient norm is at most $C h_0\log\beta$ by (8). The [oscillation bound](WILSON_OPEN_CUBE_GAUGE.md#1-uniform-estimates-in-the-counting-norms) applies on the cube of radius $2l$ about $x$ restricted as needed to the common domain, since both centers are within $2l$ in maximum norm and both frames are defined through $4l$. This cube contains the entire box. Use the value at $x$ to fix the common rotation. The error of the frame substitution in (11) is bounded by its right side times $C h_0\log^2\beta$, including for $\widetilde V$ because its difference has already been taken in the scalar coefficients. In a box with no active $x$, take arbitrary $P_z$.

After substitution, multiply the output of each entry by $P_x$ and its input by $P_y^\top$. This preserves the matrix norms and commutes with the transpose exchange. Equivariance of $R$ puts all values into the one list $u_\alpha(z)=P_z f_{z\alpha}$ extended by zero outside the box. The cutoff $\chi_x\zeta_x$ multiplying $u_\mu(x)$ may be replaced by one at squared cost $o(1/L)$ by (7) and the retained mass. In the angular part, $\chi_x$ can be removed at the same cost: if $|z-x|\le D$ and the assumed $10l$ gauge event holds at $z$, then $\chi_x=1$ by restriction. Hence the loss is bounded by (11) applied just to the list where that event fails at $z$, of expected squared mass $o(1)$. This reasoning also covers a box with no active $x$. The cutoff on the fixed inner neighborhood was deliberately kept off the angular term.

Apply the [symmetric estimate (1)](WILSON_SYMMETRIC_SHELLS.md#1-the-estimate) and [difference estimate (5)](WILSON_SYMMETRIC_SHELLS.md#4-realizing-the-matrix-by-vertex-differences) to each extended list. Restrict both endpoints to the same box for the result. When obtaining $\widetilde V$ by a unit difference in a box, the final frame is that of the tail at both evaluations. Thus the head may be one site outside without affecting the substitution. Summing gives exactly the remaining lines of (10), using $\sum_i\|f_i\|_2^2\le1$ and $r_{ij}=r+O(1)$. All error estimates were for the weighted direct-sum norm or its square, so the leading constant is unchanged.

## 5. Differentiating the coefficients

We need small derivative cost only in the input link $j$. With the same sums and norms as above,
$$
 \begin{aligned}
   \sum_{r_{ij}<2}\big(\beta\|V_{ij}\|_2^2+\|D_j V_{ij}\|_2^2\big)
                                                       &\le C(1+K_0^2),\\
   \sum_{2\le r_{ij}\le3D}r_{ij}^{-2}
      \left(\|D_j V_{ij}\|_2^2+\|D_j K_{ij}\|_2^2\right)
                                             &=o(\beta/\log\beta).  \tag{12}
 \end{aligned}
$$
For the first line use the inner path gauge in §3. The undifferentiated velocity has size $C K_0 |f_i|/\sqrt\beta$ on its support. The frame and transformed link have bounded one-link derivatives. A derivative of $\zeta_x$ costs $C\sqrt\beta/K_0$ against the small transformed chord and that of $\chi_x$ costs $O(\beta^\eta)$ against the same chord. The derivative of $f_i$ uses (7) multiplied in squared norm by $C K_0^2/\beta$.

For the second line derivatives on frames, links, or $\chi_x$ cost at most $C\beta^\eta\sqrt{W_x}$. Derivatives on $\zeta_x$ cost at most $C|f_i|$ since they are supported on links of small transformed chord in a fixed cube, where the radial profile is constant. The total squared cost of these terms after weighting is $O(D^2\beta^{2\eta}\log\beta)=o(\beta/\log\beta)$.

For derivatives on $f$ the old and new endpoint terms have to be kept together in $V$. In the radial part the multiplying norm is at most $C(d^{-1}+h_0\log\beta)$ by the scalar slope and (8). In the angular part, at $r\asymp |y-x|\ge d-1$, the coefficient of any $D_j f_{z\alpha}$ has norm at most
$$
            C(d^{-1}+h_0\log\beta)r^{-4}1_{\{|z-x|\le r/4\}} .
$$
This follows from (11) for the scalar difference and (8) for the endpoint discrepancy. The corresponding coefficients in $K$ obey the same bounds directly. By Jensen, then summing over $x$ for each $j,z$, the cost even without the inverse weights is bounded by
$$
      C(d^{-1}+h_0\log\beta)^2\log\beta\sum_{z,\alpha,j}
                                              \|D_j f_{z\alpha}\|_2^2 .
$$
Here the factor $\log\beta$ permits the sum of $r^{-4}$ over all admitted $x$. This proves (12) using (7).

## 6. Extraction of the two conditional coordinates

In (2) the inner contribution $r_{ij}<2$ is $O((1+K_0)\sqrt{\mathcal A})=o(1)$ by (3) and (12). No term outside $r_{ij}\le3D$ is present. For the rest, (5) allows an error of squared norm $o(\beta/\log\beta)$ with inverse weights by Cauchy–Schwarz. By (3), (10), and (12), we may therefore replace $V$ by $K$, then omit $\operatorname{div}_j K_{ij}$.

The support of $K$ implies that all six staples at $j$ are within $O(h_0\log\beta)$ of the link by (8), since all incident faces are in the cube. Thus $K$ is zero at tilt $<3\beta$ for large $\beta$. Apply the second bound of (3) followed by the first, using $D_j Q_j K_{ij}=D_j K_{ij}$. This gives
$$
  \sum_{\mathcal I}r_{ij}^{-2}
              \|\beta (Q_j K_{ij})J_j\|_2^2
                  \le C_1'\sum_{\mathcal I}r_{ij}^{-2}
                        \|D_j K_{ij}\|_2^2=o(\beta/\log\beta).
$$
Consequently we can use $P_jK_{ij}$ against the force. By (4), conditional integration now gives the pairing of $\lambda_j\sigma_j M_{ij}$ with $P_j K_{ij}$, hence also with $K_{ij}$ by measurability of that first factor. The scalar $\lambda_j\sigma_j$ can be replaced by $\sqrt{6\beta}$ since the relative error is uniformly $o(1)$ on support. The unsigned pairing at this scale is bounded by Cauchy–Schwarz, (5), the first line of (10), and $\|M_{ij}\|_2\le\|Q_j c_i\|_2$ by conditional Bessel. This proves the first line of (6) and completes the proof.

