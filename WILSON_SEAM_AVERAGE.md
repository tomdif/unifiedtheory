# A stronger conditional seam criterion by averaging the local field

24 December 2026 AST · New proof for review · [Route D Wave 50](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE50_FRUSTRATED_SEAM_AND_COUPLED_ECOVER.md#13-theorem-w50-1c-proved-unconditional-8-lines--observation-w50-1d-obstruction-scope-limit-checkerboard-hilbert-space-nonlinear-seam-gap-theorem) · [Bipartite seam](WILSON_SEAM_BIPARTITE.md) · [Directional marking](WILSON_DIRECTIONAL_SITES.md)

## 1. Scope and numerical statements

Use the seam spin model on an arbitrary finite simple bipartite graph of maximum degree six,
$$
  \frac1Z\exp\left(\sum_i h_i\cdot X_i+
               g\sum_{\{i,j\}} X_i^T O_{ij} X_j\right)\prod_i d\sigma(X_i).
$$
Here $X_i\in S^3$, the reference is probability area, $O_{ij}=O_{ji}^T\in O(4)$ and $|h_i|\le(6-d_i)g$, where $d_i$ is the degree. This includes a cubic seam with arbitrary sites omitted and their spins frozen in any configuration. It also allows edges to be deleted. Define $T$ on real four-vectors by $(Tu)_i=\sum_{j\sim i}O_{ij}u_j$ and write $\Lambda=\|T\|$. All statements concern the conditional three-dimensional spin model at fixed links. They do not give a gap for the other Wilson variables or prove a physical mass gap.

**Theorem.** In each row the rate-one single-site heat-bath gap is at least the displayed bound for $0\le g\le G$ and $\Lambda$ at most the indicated cutoff. The gradient diffusion gap is at least three times the heat-bath bound. The estimates are independent of volume. The full column assumes every degree is six. The punctured column also covers irregular graphs as specified above.

| $G$ | Full cutoff | Gap | Punctured cutoff | Gap |
|---:|---:|---:|---:|---:|
| 0.750 | 4.904 | 0.00016381 | 4.851 | 0.00009027 |
| 0.800 | 4.616 | 0.00016192 | 4.549 | 0.00007860 |
| 0.900 | 4.134 | 0.00019520 | 4.044 | 0.00015233 |
| **0.940** | **3.970** | **0.00002108** | **3.872** | **0.00011697** |
| 1.000 | 3.747 | 0.00001339 | 3.639 | 0.00020290 |
| 1.050 | 3.580 | 0.00002597 | 3.465 | 0.00026903 |
| 1.087 | 3.466 | 0.00003373 | 3.347 | 0.00016225 |

For uniform $\pi$ flux, meaning transport $-I$ around each elementary square of an even cubic torus of side at least four, $\Lambda\le\sqrt{12}$. Indeed in $T^2$ the two turning paths cancel. The diagonal contributes six and the straight paths contribute operator norm at most six. The bound persists for **any principal restriction**, including arbitrary holes, by the norm of a compression. Consequently the heat-bath gap is at least **0.00058131 through $g=1.087$ on the full torus** and **0.00051646 through $g=1.050$ on all punctured tori** by the more precise constants below.

Wave 50 used $g\Lambda<\sqrt{12}$, giving $g<1$ at this flux. At $g=0.94$ its spectral floor requirement on $6I-T$ was greater than $2.3147$. Here the corresponding sufficient floors are $2.030$ on a full seam and $2.128$ on a punctured seam. This leaves a large gap to the currently proved floor for typical unmarked regions. The improvement uses the actual random field strength inside the spin integral. Pointwise it may be zero. Under conditioning on the other color, its neighbors have unavoidable fluctuations.

## 2. A field-dependent one-spin estimate

Write $r$ for the length of a linear tilt and $p(r)=I_2(r)/(rI_1(r))$, with $p(0)=1/4$. The mean spin has length $rp(r)$. The three transverse covariance eigenvalues are $p(r)$ and the radial one is $p(r)+rp'(r)\le p(r)$. These facts follow by differentiating the normalizer as in [the one-spin proof](WILSON_STAR_GAP.md#2-a-variance-bound-for-the-linear-tilt). In particular the trace of covariance is $1-r^2p(r)^2$.

The tilted diffusion gap obeys
$$
   \lambda(r)\ge 3+5 k(r),\qquad
        k(r)=\frac{4r^2/25}{6+3r/5+2r^2/75}.                         \tag{1}
$$
To see this, use the radial and angular reduction in [the diffusion argument](WILSON_STAPLE_WALL.md#5-from-conditional-updates-to-diffusion). For $t$ the axial coordinate, $a=1-t^2$, $w_1=e^{rt}a^{3/2}$, the two operators in $L^2(w_1 dt)$ are
$$
              -a\partial_t^2+(5t-ra)\partial_t+3+jrt,
                        \qquad j=1,2.
$$
The first bounds the angular remainder after division by $\sqrt a$. The second acts on the derivative of a nonconstant radial eigenfunction. Apply the operators to the positive function $\psi=\exp(-crt+kt^2/2)$ with $c=j/5$ and $k=k(r)$. After division by $\psi$ the result is
$$
 3+5kt^2+a\{c(1-c)r^2-k+(2c-1)rkt-k^2t^2\}\ \ge\ 3+5k .
$$
Indeed $c(1-c)\ge4/25$, $|2c-1|\le3/5$, and $k(6+3r/5+k)\le 4r^2/25$ since $k\le2r^2/75$. Substitution of a test as $\psi$ times a quotient in the form proves the comparison, the remaining integral being the nonnegative derivative square with weight $a\psi^2 w_1$. The boundary term vanishes by the same pole regularity as in the cited argument.

Put $a_0=61/5$ and $b_0=11/10$. We obtain the scalar inequality
$$
      \frac{12p(r)}{\lambda(r)}\le
                    1-\frac{r^2}{a_0+b_0 r^2}.                     \tag{2}
$$
Use $4p(r)\le1-r^2/(24+3r^2/2)$ from [the two one-spin estimates](WILSON_SEAM_BIPARTITE.md#2-two-one-spin-estimates). With this upper bound and (1), the difference between right and left in (2) is bounded below by
$$
 \frac{4r^2 [r^2(11r^2-90r+200)+(852r^2-2655r+2730)]}
      {3(r^2+16)(11r^2+122)(22r^2+45r+450)} .
$$
Both quadratics have negative discriminant and positive leading coefficient.

## 3. Average over the other color before estimating the response

Freeze the color containing a specified site $i$ of degree $d\ge1$. The $d$ neighbors are now independent and, after transport to the frame of $i$, are unit vectors $Y_l$ with linear tilt lengths at most $6g\le6G$. Put $m_l=\mathbb E Y_l$, $s_l=1-|m_l|^2$, $\Gamma_l=\operatorname{Cov}(Y_l)$. Let $M<1$ be an upper bound on the mean length at tilt $6G$. This also bounds all $|m_l|$ since the derivative of the mean length is the radial variance. With an arbitrary fixed shift $z$ define
$$
   S=\sum_l s_l,\qquad x=\left|z+\sum_l m_l\right|,\qquad
   U=\left|z+\sum_l Y_l\right|^2,\qquad
   R=\mathbb E U=S+x^2 .
$$
In our application $z=h_i/g$ for $g>0$, and $g=0$ is immediate separately. For this whole conditional experiment
$$
  \mathbb E U^2\le R^2+
       S(4x^2/3+2Mx+M^2)+(2/3)(1-1/d)S^2.                          \tag{3}
$$
Indeed $\Gamma_l\preceq(s_l/3)I$ and $|\Gamma_l m_l|\le s_l|m_l|/4$ by the covariance eigenvalues above. For $W_l=Y_l-m_l$ one has $|W_l|^2=s_l-2m_l\cdot W_l$. If $u=z+\sum m_l$ then
$$
 U-R=2\sum_l (u-m_l)\cdot W_l+2\sum_{l<k}W_l\cdot W_k .
$$
All the summands shown are pairwise orthogonal by independence and centering. The linear terms give the first correction in (3) by the two covariance estimates, including $m_l^\top\Gamma_l m_l\le M^2s_l/4$. The pairs contribute $4\sum_{l<k}\operatorname{tr}(\Gamma_l\Gamma_k)\le(4/3)\sum_{l<k}s_l s_k$. This gives (3).

Write $H_i=h_i+g\sum_{j\sim i} O_{ij}X_j$ for the conditional field. We will certify rational numbers $c_d\in(0,1)$ such that
$$
  g^2\mathbb E\left[\frac{12p(|H_i|)}{\lambda(|H_i|)}
                        \ \middle|\ \text{color of }i\right]
                          \le G^2(1-c_d).                           \tag{4}
$$
The order is important. The expectation is taken over the neighbors and the gradient of a function of the frozen color will be constant during this averaging.

The function $y\mapsto y(1-y U/(a_0+b_0 yU))$ increases for $y\ge0$ since $b_0\ge1$. Thus in (2) after multiplying by $g^2$ one may increase the indicated scalar to $G^2$, keeping the distribution of $U$ unchanged. With $a=a_0/G^2$ it suffices to bound
$$
       \mathbb E\frac{U}{a+b_0U}
                    \ge\frac{R^2}{aR+b_0\mathbb E U^2}\ge c_d.       \tag{5}
$$
The first comparison is Cauchy–Schwarz. For the second set $S_0=d(1-M^2)>0$ and $K=1/c_d-b_0$. Check the rational inequalities
$$
 \begin{split}
    K&>0,\qquad u_0=2K-a/S_0-4b_0/3>0,\\
    v_0&=(K-(2b_0/3)(1-1/d))S_0-a-b_0M^2>0,\qquad
                                  u_0v_0>b_0^2 M^2.                 \tag{6}
 \end{split}
$$
To verify sufficiency, subtract $aR+b_0\mathbb E U^2$ from $R^2/c_d$ using (3) and divide by $S$. The lower bound is $(K/S)x^4+u x^2-2 b_0 M x+v$ with $u,v$ given by the two formulas at $S$ in place of $S_0$. Both coefficients increase with $S\ge S_0$. The quadratic is strictly positive by (6).

## 4. Keeping the operator norm through both colors

Write $A,B$ for the colors, $P_B f=\mathbb E[f\mid X_A]$ and $P_A f=\mathbb E[f\mid X_B]$. Discard isolated sites for the argument, since their independent product has heat-bath gap one. Use diagonal matrices
$$
       D_i=1-c_{d_i},\qquad w_i=\sqrt{D_i}
$$
on site vectors, repeated on each of the four coordinates. Write $\|\nabla f\|_w^2=\mathbb E\sum_i w_i|\nabla_i f|^2$. For $f=f(X_B)$ smooth and real, at fixed $X_A$ put
$$
              v_j(X_A)=\operatorname{Cov}(X_j,f\mid X_A),
                                  \qquad j\in B.
$$
Then by conditioning on the other $B$ spins in the product law, Cauchy–Schwarz and the one-site diffusion bound,
$$
         |v_j|^2\le\frac{p(|H_j|)}{\lambda(|H_j|)}
                              \mathbb E[|\nabla_j f|^2\mid X_A].
$$
More explicitly, the covariance is the average of the one-site covariances, since the conditional mean of $X_j$ is independent of the other $B$ spins. Test against a unit vector, use the variance of that linear component and the one-site inequality, then apply Jensen. After integrating and conditioning in the reverse direction, $|\nabla_j f|^2$ is fixed given $X_B$, so (4) yields
$$
                 g^2\mathbb E|v_j|^2\le
                    \frac{G^2 D_j}{12}\mathbb E|\nabla_j f|^2.       \tag{7}
$$

Differentiation gives the tangential projection of $g T_{AB}v$ for $\nabla_A P_B f$. Keeping this sum **before** bounding the norm and using (7) gives
$$
 \|\nabla P_B f\|_w\le\chi \|\nabla f\|_w,\qquad
       \chi=\frac G{\sqrt{12}}\| D^{1/4} T D^{1/4}\| .               \tag{8}
$$
Indeed insert $D_B^{1/4}D_B^{-1/4}$ before $v$, and multiply (7) by $D_j^{-1/2}$. The swapped estimate has the same factor because the off-diagonal blocks are transposes.

On degree six throughout, (8) gives $\chi=G\sqrt{1-c_6}\Lambda/\sqrt{12}$. For irregular graphs choose rational $l>0$, $m\ge0$ with $l+md\le(1-c_d)^{-1/2}$ at each $d=1,\ldots,6$. Then
$$
                   \chi\le\frac{G\Lambda}{\sqrt{12}(l+m\Lambda)} .   \tag{9}
$$
To see this, change variable in the Rayleigh quotient to a unit site-vector $u$ so the denominator is $\sum D_i^{-1/2}|u_i|^2\ge l+m\bar d$ with $\bar d=\sum d_i |u_i|^2$. The absolute numerator is at most both $\Lambda$ and $\bar d$, by the norm and by $2|u_i||u_j|\le|u_i|^2+|u_j|^2$ on each edge. Maximize $\min(\Lambda,\bar d)/(l+m\bar d)$.

## 5. Recovering the single-spin heat bath

If $\chi<1$, the maximal correlation of the two colors is at most $\chi$. Indeed $P_A P_B$ on functions of $B$ is a positive compact self-adjoint kernel, smooth because the finite spin density is strictly positive and smooth on the compact product. Any eigenfunction for a nonzero eigenvalue is smooth. On centered eigenfunctions the weighted gradient norm is nonzero, so two steps of (8) bound the eigenvalue by $\chi^2$. This is the squared maximal correlation estimate. There is no requirement of a volume-independent initial Poincaré constant here.

On the centered space the sum of the two conditional projections has norm at most $1+\chi$. One proof takes the addition map on the orthogonal direct sum of the two centered color spaces. The squared norm of this map is at most $1+\chi$ by the correlation estimate, and the map times its adjoint is $P_A+P_B$. Thus the two-block heat bath has gap at least $1-\chi$. The conditional law of one color given the other is a product, so its conditional variance is bounded by the sum of the expected one-site conditional variances by product variance tensorization. Adding the two colors proves the same bound for the single-spin heat bath. The one-site diffusion inequality proves the factor three in §1.

## 6. Exact replay

The [rational script](scripts/wilson_seam_average.py) and [certificate](data/wilson_seam_average.json) use $M$ from the positive continued fraction for the mean length at $6G$, ending at denominator 48. This is 23 levels starting at four, hence an upper bound by the alternating monotonicity of the recurrence $I_j(t)/I_{j-1}(t)=t/(2j+tI_{j+1}(t)/I_j(t))$. The recording rounds $M$ upwards and the six $c_d$ down to valid rational tests (6). For (9) take the line through the downward-rounded inverse square roots at degrees one and six and check each intervening degree. Each cutoff and gap is verified by the rational squared comparison in (8) or (9). Use $\Lambda\le3.464102$ for the two $\pi$-flux constants.

At general $\Lambda$ the [earlier row bound](WILSON_SEAM_BIPARTITE.md) remains useful at small $g$, since it requires no frustration or bound on the external fields. For fixed finite coupling and growing volume the entire unmarked seam need not satisfy (8). In particular [the lower-edge construction](WILSON_SEAM_EDGE.md) shows why a statement for a typical finite box would be insufficient.

[WilsonSeamAverage.lean](UnifiedTheory/Audit/WilsonSeamAverage.lean) and the [axiom list](scripts/CheckWilsonSeamAverage.lean) check 19 finite algebraic implications, including the tilted differential expression, rational majorant, moment comparison and weighted norm bound. The operator, integration and spectral arguments above require separate review.
