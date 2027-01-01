# Local control of the nonlinear 27-path Wilson blocking map

22 December 2026 · [Flat symbol and finite square certificate](WILSON_SYM27_STIFFNESS.md#5-a-local-inequality-on-arbitrary-fine-face-fields) · [Gemini Route D](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE13_MULTISCALE_INDUCTION_I1_I2.md) · [Layer comparison](WILSON_RG_EXIT_AUDIT.md#2-repeating-one-layer-and-choosing-a-signed-vertex)

## 1. Result for actual links

Take arbitrary $SU(2)$ links on $\mathbb Z^4$ or an even periodic lattice. Use the polar map $V=B(U)$ defined by averaging the transverse paths and dividing by length as in [the symbol calculation, §2](WILSON_SYM27_STIFFNESS.md#2-the-symbol-and-covariance-recursion). If the average is zero choose the straight path product. This is a deterministic configuration map. The Wilson coefficient is omitted from the energy. For the six positive faces based at each site of a set $D$ put
$$
 d_p=1-\operatorname{Re}U_p,\qquad e_p=\sqrt{d_p},\qquad
 E_D(U)=\sum_{p\in D}d_p .
$$
There are absolute constants $h,C<\infty$ and $c>0$ such that for any finite coarse site set $A$ and any fine site set $D$ containing the sup-norm $h$-neighborhood of $2A$,
$$
 \boxed{\displaystyle
 E_A(BU)+c\sum_{i=1}^4\sum_{\substack{p\in D\\p+\hat i\in D}}
                |e_{p+\hat i}-e_p|^2
       \ \le\ E_D(U)+C\sum_{p\in D} d_p^{3/2}.}                        \tag{1}
$$
The shifted face has the same orientation. This holds for **all configurations**. There is no factor above one on the leading fine energy. The constants in the error and collar are existential. For a region on a torus use a collar interpreted periodically. The same proof works on an embedded patch with unspecified links beyond its enlarged neighborhood.

For nested cubes $D_0,\dots,D_k$ as in §4, $D_j$ on the lattice of spacing $2^j$, there is an $\epsilon_*>0$ independent of the depth such that
$$
           E_{D_0}(U)\le\epsilon_*
     \quad\Longrightarrow\quad
           E_{D_k}(B^k U)\le 2 E_{D_0}(U).                             \tag{2}
$$
The sum of the gradient terms over all steps is also bounded by a constant times the initial energy. The smallness in (2) is **total action on a region**, a stronger hypothesis than smallness of each individual plaquette.

Section 5 gives a simultaneous defect probability bound under the original Wilson measure for a growing number of steps, $16^k\le c_\delta b$. The [open cube pressure argument](WILSON_SYM27_PRESSURE.md) improves this range on dyadic tori. Both ranges fall well short of blocking to a fixed physical scale on an exponentially refining sequence. No inverse to the blocking map or control of the discarded transfer states follows from (1).

## 2. Passing a finite quadratic identity through parallel transport

Use $F_p=\operatorname{Im}U_p$ and $G_P=\operatorname{Im}V_P$ as three-vectors based at the corresponding initial vertex, with coarse sites identified with doubled sites. Write $g={\bf1}_A G$, zero on all other coarse sites. For each term in the finite real stencil $R$ of [the flat calculation, (6)](WILSON_SYM27_STIFFNESS.md#5-a-local-inequality-on-arbitrary-fine-face-fields), transport the input to the output by conjugation along a fixed bounded fine path, equivariant under coarse translations. Call this operator $R_U$ and use the adjoint with reversed transports. Use bounded paths also for coarse differences, writing $\nabla^U$. All constants below can depend on these finitely many stencils. Set $D$ large enough to include their paths, the patches in the proof and a further fixed collar.

Two local observations suffice.

1. In a box of fixed size gauge the links on a coordinate tree to identity. Every other link differs from identity by at most $C\sum_{p\ {\rm nearby}} e_p$. Indeed its based loop contracts by a bounded number of square moves and backtracks, and each square move costs $\sqrt{2}e_p$ in chordal distance. The same bound holds for the difference of transports between two paths with identical endpoints, using the adjoint representation. On a periodic lattice this argument uses the local lift to the cover, allowing repeated links. The paths compared here give the same displacement on the cover.
2. In this local gauge, if the sum of prices $e_p$ is small, the polar denominators are bounded away from zero. The usual Taylor expansion at identity, with uniformly bounded second derivatives on that neighborhood, gives
$$
           |G_P-(R_U F)_P|\le C\sum_{p\ {\rm nearby}}e_p^2,\qquad
           \sqrt{1-\operatorname{Re}V_P}\le C\sum_{p\ {\rm nearby}}e_p.  \tag{3}
$$
Indeed the linear terms agree by $d_cP=R d_f$, and derivatives of the transports multiply a zero curvature at the origin. At larger sums the same estimates follow by boundedness on the compact link space and finite patch size. In particular no derivative of polar normalization near a singular average is used. Both sides transform in the same local frame, or are scalar.

Now use the **finite square identity** (7) of the flat calculation. Replace each shift in the squares, in $R^*$ and in the forward differences by the corresponding bounded parallel transport. On expansion, each quadratic term joins two coarse inputs. For a given pair of endpoints and displacement, the flat identity equates the sums of its coefficients. This follows by coefficient comparison of the finite Laurent polynomials, or by polarization on the infinite lattice. Identify their transports with a common reference path. The cost per term is bounded by
$$
       C |g_P|\, |g_{P'}|\sum_{p\ {\rm nearby}}e_p .
$$
By (3), bounded multiplicity and $abc\le(a^3+b^3+c^3)/3$, the sum of all costs is bounded by $C\sum_D e_p^3$. The transported squares remain nonnegative. Thus, with $J=\sum_D e_p^3$,
$$
            \|R_U^*g\|^2+\tfrac1{20}\|\nabla^U g\|^2
                     \le \|g\|^2+C J .                               \tag{4}
$$
This argument needs a local sum of squares. A sampled lower bound on a symbol would not by itself imply (4).

## 3. Recovering the fine differences

Put $f={\bf1}_D F$. By (3), $\langle R_U f,g\rangle=\|g\|^2+O(J)$. The support of $R_U^*g$ lies in $D$. Expand $\|f-R_U^*g\|^2$ and apply (4) to obtain
$$
     \|g\|^2+\|f-R_U^*g\|^2+\tfrac1{20}\|\nabla^U g\|^2
                    \le \|f\|^2+C J .                                \tag{5}
$$
For the flat operator $R^*$, constant input per orientation gives a constant fine field with value one quarter of that input. Indeed in §2 of the symbol calculation $G=I$ on the zero alias and $G=0$ on every other alias at $k=0$, and the volume normalization is four. Equivalently each output parity of $R^*$ has this same coefficient sum. Thus each nearest-neighbor difference of $R^*g$ is a finite linear combination of coarse differences. For example subtract one common nearby coarse value for each orientation and telescope along fixed coarse paths.

With transports the identical subtraction costs an additional $C(\sum_{\rm nearby}e_p)^2$ per difference by the first local observation and (3). Squaring and summing costs at most $C J$, since $e_p\le\sqrt2$. The fine difference operator itself is bounded in $\ell^2$ by the triangle inequality and unitarity. These facts give
$$
 \sum_{\text{fine neighbors in }D}|\nabla^U F|^2
 \le C\big(\|f-R_U^*g\|^2+\|\nabla^U g\|^2+J\big).
$$
The scalar difference of the norms is bounded by the norm of the transported difference. Moreover $|F|^2=2d-d^2$, hence $|e-|F|/\sqrt2|\le C e^3$ even at $d=2$. The same bound on the sum of squared differences therefore applies to $e$. Finally $\|f\|^2\le 2 E_D$ and $\|g\|^2\ge2 E_A(BU)-C J$ by (3). Retain a sufficiently small fixed fraction of the nonnegative terms in (5). This proves (1).

## 4. Summing the nonlinear error without a loss per step

On a cube of side $L$ let $H_D$ denote the sum of squared scalar differences in (1). The four-dimensional discrete Sobolev estimate with free sides gives
$$
   \sum_D e_p^3\le \sqrt{E_D}\left(\sum_D e_p^4\right)^{1/2}
             \le C\sqrt{E_D}\left(H_D+L^{-2}E_D\right).                 \tag{6}
$$
For completeness reflect each component across the sides into a triple cube and cut it off linearly in the added collar with slope at most $C/L$. The squared gradient sum increases to at most $C(H_D+L^{-2}E_D)$. On the full grid the $\ell^{4/3}$ norm of a finitely supported scalar $u$ is bounded by $C\sum|\nabla u|$. Indeed bound its value by the sum of absolute differences on each of the four coordinate lines, multiply the four bounds to the power $1/3$, sum and apply the discrete Loomis–Whitney inequality (successive Hölder). Apply this to the cube of the absolute value of the extended field. Cauchy bounds the sum of its differences by $C(\sum e^4)^{1/2}(\sum|\nabla e|^2)^{1/2}$ for that extension. Division and squaring give the asserted bound. Sum over the six components. For $L=1$ the estimate is immediate.

Choose $D_k$ a cube of side at least one. For each preceding step take a cube $D_j$ containing the fixed collar of $2D_{j+1}$ with $2L_{j+1}\le L_j\le 2L_{j+1}+2h+2$. In particular $\sum_{j<k} L_j^{-2}\le1/3$. Use ordinary cubes in the cover or full successively halved periodic cubes. Write $E_j=E_{D_j}(B^jU)$. As long as $E_j\le2\epsilon_*$, take $\epsilon_*$ small enough to absorb the first term in (6) into the left of (1), giving
$$
            E_{j+1}+(c/2)H_{D_j}
          \le (1+C'\sqrt{2\epsilon_*}\, L_j^{-2}) E_j .
$$
Take $\exp(C'\sqrt{2\epsilon_*}/3)<2$. Induction proves (2). Dividing by the successive products of these factors and summing gives the gradient assertion as well. This is a bound for iterated **polar** blocking, including the new normalization at each stage.

## 5. A growing range of simultaneous defect estimates

Use the ordinary isotropic Wilson measure on the periodic four-cube of side $n\ge 6$, $b\ge1$, $n\ge\log(1+b)$ and $2^k\mid n$. At level $k$ specify any set $\Gamma$ of coarse sites. Let a defect at a site mean that at least one of its six positive faces has price at least $\delta$, for fixed $0<\delta\le2$. There exist constants $a_\delta,c_\delta>0$, independent of $b,n,k,\Gamma$, such that
$$
 \boxed{\displaystyle
     16^k\le a_\delta b
       \quad\Longrightarrow\quad
      \mathbb P_b(\text{defect at every }v\in\Gamma)
                     \le \exp(-c_\delta b|\Gamma|).}                    \tag{7}
$$
Assume the outer cubes below embed, for example $n\ge C_h 2^k$. The same argument covers a fixed neighborhood with a fixed positive total-action threshold by increasing the last cube and changing the constants.

Here is a proof requiring only axial reflection on the **original** measure. For any set $F$ of distinct fine faces,
$$
                 \log\mathbb E_b e^{(b/2)\sum_F d_p}\le C_0 |F| .       \tag{8}
$$
Indeed [the axial layer comparison](WILSON_RG_EXIT_AUDIT.md#2-repeating-one-layer-and-choosing-a-signed-vertex) bounds log pressure per site after this change by the mean homogeneous anisotropic log pressure per site, sampling one coefficient per orientation uniformly in position. With probability at most $|F|/n^4$ some coefficient changed. In that case the pressure increases by at most $f_n(b/2)-f_n(b)$ by positivity of the prices. This difference is bounded uniformly. To see it, set $V=n^4$, gauge a spanning tree to identity and restrict each of the $3V+1$ remaining links to a cap of radius $b^{-1/2}$. Cap volume is at least $c b^{-3/2}$, and each face price is at most $8/b$. Hence $f_n(b)\ge -(3+1/V)(3/2)\log b-C$. For the upper bound at $b/2$ retain just the temporal faces between successive levels of the open cylinder, dropping the closing step and all spatial prices. Temporal gauge and successive Haar integration yield $w(b/2)^{3V(1-1/n)}$, where the one-face factor satisfies $w(b/2)\le C b^{-3/2}$ by radial integration. The log mismatch is $O((\log b)/n)$, proving (8).

For each specified defect take (2) with the innermost cube just that site. The original outer cube of side at most $C_h 2^k$ must carry energy at least $\eta=\min(\epsilon_*,\delta/3)$. These outer cubes are translates spaced on the $2^k$ grid. A greedy selection retains at least $|\Gamma|/M_h$ pairwise disjoint ones since the overlap degree is bounded independently of depth. Each selected cube contains at most $K_h16^k$ faces. For $m$ selected cubes use (8) on their union and Markov's inequality to get $\exp[m(C_0 K_h16^k-b\eta/2)]$. Taking $a_\delta=\eta/(4 C_0 K_h)$ and $c_\delta=\eta/(4M_h)$ proves (7).

The cost $16^k$ comes from the number of original faces in a region, even though the deterministic leading energy factor in (1) is one. A uniform estimate after a number of steps proportional to $b$, including the effects of the nonlinear effective law on correlations, is still missing. The deterministic inequality applies to abelian links as well. It cannot by itself distinguish a confining theory from a massless one.
