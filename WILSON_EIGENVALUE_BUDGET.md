# Using the eigenvalue in each direction of the two-slice test

25 December 2026 (New York) · Proof for review · [Verifier](scripts/wilson_eigenvalue_budget.py) · [Record](data/wilson_eigenvalue_budget.json) · [Scalar Lean file](UnifiedTheory/Audit/WilsonEigenvalueBudget.lean)

## 1. Result at one Wilson coefficient

Take $b=1.020$ and a spatial $6^3$ torus. Let $B$ be the remaining **uncentered** diagonal trace of $A=H^2/Z_2$ after selecting orthonormal electric features as specified below. For any one of the three rows, the indicated bound suffices for $U(4;6^3)<.01030$ and hence [a lattice gap at least $.0102$](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) on every spatial rectangle with sides at least six.

| Retained features | Sufficient $B$ without separating flux | Sufficient $B$ using flux |
|---|---:|---:|
| [Joint polygon list](WILSON_JOINT_POLYGONS.md#1-which-electric-features-have-been-included) | .03668 | .04418 |
| Also one adjoint rung with two three-link paths | .03612 | .04362 |
| Also a second contraction at a common vertex and every single simple cycle of spin at least one | .03368 | **.04118** |

Every additional family includes products with arbitrary compatible fundamental squares. In the last row the [bound above degree 199](WILSON_OCCUPIED_TAIL.md) reduces the required estimate to **$.04030$ on degrees below 200**. These hypotheses are open. In particular they still include the fully skew six-link loops, fundamental contractible simple cycles of length at least eight, many products and other intertwiners. No operator bound on the unestimated complement is assumed in this table.

This uses [Route D, Hunt 4G §4.2](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4G_CLOSE_196_EQ3_AT_1020.md) for the flux split and [Route C, Hunt 3I §§3–4](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3I_COUPLED_PAIR_AND_B_CLOSURE.md) for the deletion and recoupling ideas. We use a square column that would otherwise be wasted. The [Wave 113 estimate](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE113_OPENAI_211_212_MH1E_AND_THM_E113_1.md#4-target-4--game-winning-bonus-theorem-e113-1-thm-e112-1-inside-212) conditional on a separate bound on the remaining operator is a different test.

## 2. Scaling the actual compression

Use the [magnetic probability $\mu$ and positive transfer $T_\mu$](WILSON_MAGNETIC_ROWS.md#2-use-the-second-singular-value-once-more), with top eigenvalue $\ell_0$ and $\lambda=\ell_0^2/Z_2\ge1.67219$. In the feature representation $T_\mu=\sum_j d_j|\psi_j\rangle\langle\psi_j|$ with the functions orthonormal for product Haar. This gives the rank-one decomposition for $T_\mu^2$ with columns $\sqrt{d_j}T_\mu^{1/2}\psi_j$. Use the definitions
$$
 u=I_2(b)/I_1(b),\quad w=u^4,\quad a=2u,\quad t=2u^3,\quad c=1+t^2,\quad
 L=\prod_p(1+aw X_p)/\sqrt c,\quad Z_p=\sqrt w(X_p-a)/(1+awX_p),
$$
where the division by $\sqrt c$ is in each factor, $X_p$ is the fundamental trace, and $z_S=\prod_{p\in S} Z_p$. Write $P$ for projection away from $T_\mu^{1/2}L$. We take real vectors, as allowed by the real kernel.

Suppose $U(4;6^3)\ge .01030$. By codimension-one interlacing, the squared Hilbert–Schmidt norm of $P T_\mu^2P/\ell_0^2$ is at least $.01030$. Choose $\alpha\in(0,1]$ so the positive compact operator
$$
                  R=\alpha P T_\mu^2P/\ell_0^2
$$
has squared Hilbert–Schmidt norm exactly $.01030$. Use an orthonormal eigenbasis on its nonzero spectrum, respecting the electric sectors. For one such vector $h$ write $Rh=z^2 h$, so $0<z\le H_*=.31858$.

Use the rotation from [the enlarged square family](WILSON_SQUARE_OPERATOR.md#2-a-derivative-counts-all-the-square-factors). Define $x_i$ as the sum of squared readings on $h$ of $\sqrt{\alpha}P T_\mu^{1/2}(Lz_S)/\ell_0$ for $|S|=i$. Thus $x_0=0$. The two bounds we need are
$$
 \boxed{\displaystyle
 x_i\le z\,d_i^*,\quad d_i^*=\beta_i/.97796^2,\qquad
 \sum_h\sum_{i=1}^{648}i2^{i-1}x_i\le .191773.}                    \tag{1}
$$
Here $\beta_i$ is the norm of the magnetic Gram matrix of $z_S$ at degree $i$ in $\nu=L^2\mu/C_L$, $C_L=\int L^2d\mu$. We use only the first five caps. For the first inequality,
$$
 x_i\le\frac{\alpha C_L\beta_i}{\ell_0^2}
              \langle h,T_\mu h\rangle
 \le\frac{\sqrt\alpha C_L\beta_i}{\ell_0}z .
$$
The last step is Cauchy–Schwarz and $\alpha\|T_\mu h\|^2=\ell_0^2z^2$. The [coherent function estimate](WILSON_MAGNETIC_ROWS.md#6-controlling-the-missing-terms-of-the-coherent-function) gives $\ell_0 C_L\ge\langle L,T_\mu L\rangle\ge .97796^2 C_L^2$. This is why the denominator in (1) is squared. The second inequality uses the [unrounded derivative at two](WILSON_JOINT_POLYGONS.md#2-a-second-price-for-the-degree) and $\alpha\le1$. This argument uses the eigenvalue of the actual compression before any enlargement by additional columns.

## 3. A shared edge costs very little extra

For an adjacent pair $p,q$ let $U,V$ be their holonomies through the inverse common link as in [the path expansion](WILSON_RECTANGLE_PATHS.md#2-a-matrix-expansion-before-taking-absolute-values). Write $\chi=\operatorname{Tr}(UV^*)$ for the boundary trace and set
$$
 l=u(X_p+X_q)-2u^2,\qquad s=\tfrac12(X_p-2u)(X_q-2u),\qquad
 r=2\operatorname{Im}U\cdot\operatorname{Im}V .
$$
Then $\chi=l+s+r$, $X_p X_q=2l+2s$, and the normalized spin-one shared edge gives
$$
              \Psi=\frac{2X_p X_q-\chi}{\sqrt3}
                   =\frac{3l+3s-r}{\sqrt3}.
$$
Indeed Haar integration over the common link of $X_p X_q$ gives $\chi/2$. The other summand of the fundamental tensor square is the adjoint. Both $X_p X_q$ and $\chi$ have Haar norm one, by integrating the outer paths, which proves the normalization. Its electric weight is $u^6 v$ with $v=I_3(b)/I_1(b)$.

Include $\Psi X_S$ for edge-disjoint square families $S$ avoiding every link in $p,q$. Choose one per **degree vector**. For that same pair and $S$, the enlarged square family already counts $X_p X_q X_S$, with coefficient $u^8 w^{|S|}$. This column was never required as a physical edge-disjoint square product. Each such column is used at most once because $p,q$ are the unique two squares in its subset sharing a link. Enlarge the boundary family if necessary to include $\chi X_S$ for every compatible $S$, keeping those using the common edge where allowed. These positive additions cover any omitted duplicates of the boundary supports.

Use the corresponding lower-case letters also for readings by the same linear functional after multiplying every term by $X_S$ and normalizing by the common factor including $u^3 w^{|S|/2}$. Then
$$
 \chi^2+v\Psi^2-u^2(2l+2s)^2
 \le (1+\sigma)l^2+(1+1/\sigma)(s+r)^2+\epsilon(s-r)^2 .          \tag{2}
$$
Use $(\sigma,\epsilon)=(1.18,.011)$ for planar pairs and $(2.56,.013)$ for perpendicular ones. When there is no rung to include, simply use Young's inequality on $\chi^2$ without subtracting any column. The first row of §1 can set both $\epsilon$ to zero.

For (2) put $A_0=1+3v-4u^2,\ B_0=1-v,\ C_0=1+v/3,\ D=1+\sigma,\ E=1+1/\sigma$. The left side equals $A_0(l+s)^2+2B_0(l+s)r+C_0r^2$. Since $D>A_0$ the residual quadratic form after minimizing the difference over $l$ has matrix
$$
 \begin{pmatrix} E+\epsilon-A_0 & E-\epsilon-B_0\\
 E-\epsilon-B_0 & E+\epsilon-C_0\end{pmatrix}
 -\frac1{D-A_0}\binom{A_0}{B_0}(A_0\quad B_0).
$$
The verifier gives lower bounds $.3749,.2297$ on the respective first entries and $.000464,.000234$ on the determinants.

The two residuals $s+r$ and $s-r$ are the Hilbert–Schmidt contraction of $U-uI$ against $V-uI$ or its adjoint. Applying adjoint to one path in both layers preserves its matrix norm in the conditional integral. Thus [the planar](WILSON_DRESSED_RECTANGLES.md#3-the-product-of-a-rectangle-with-squares) and [the perpendicular estimates](WILSON_BENT_PATHS.md) apply to both with the same constants $C_4=.090177,\ C_8=.195089$. With $g=.967086$, their total projected trace in our units is bounded by
$$
  \frac{1296u^6\,1.080704}{c^2 g}
    \sum_{k=4,8}\frac k4(1+1/\sigma_k+\epsilon_k) C_k^2
 \ <\begin{cases}.037443477&\text{without the rungs},\\
                  .037777715&\text{with them}.\end{cases}           \tag{3}
$$

## 4. Other additions in the third row

The following deletion rule suffices. If the spatial faces deleted in both layers contain a common coordinate **direction**, the partially tilted deleted partition function is at most $T/c^d$ for $d$ deletions, in the notation of [the subset identity](WILSON_DRESSED_RECTANGLES.md#3-the-product-of-a-rectangle-with-squares). Here $T$ includes all extra factors $1+wX_pY_p$. First add all missing extra factors away from the deleted faces by the positive electric subset expansion. Then apply [the common-direction transfer comparison](WILSON_MAGNETIC_ROWS.md#3-deleting-two-magnetic-faces) to the joint spatial weight $v_b(X_p)v_b(Y_p)(1+wX_pY_p)$ on the two copies. It is positive, has nonnegative joint character coefficients and constant coefficient $c$. Replacing a crossing convolution by projection on both constants decreases it in positive order after division by $c$. Apply trace Hölder to the six cuts. This argument works in particular for any one or two faces in three dimensions. No symmetry of the original subset is required.

**Two squares touching at a vertex.** Fix one retained edge-disjoint square decomposition per support. For each pair touching in one vertex, base both holonomies there and replace their product by
$$
        -\frac4{\sqrt3}\operatorname{Im}U\cdot\operatorname{Im}V .
$$
The independent Haar holonomies give norm one, and Haar integration against the trace of either square gives zero. Thus all single replacements within that decomposition are mutually orthogonal and orthogonal to the original product. We include only single replacements.

Delete the two faces. Of their eight boundary links it is always possible to leave **one per square** fixed so the other six meet no retained face in pairs. The checker takes one reference square and tries all 16 choices on each of its 20 partners. Sixteen partners have one admissible choice and four have two. In every case each selected link has three spatial staples. No extra factor touches them, since only products with squares avoiding all eight links are needed. Thus each path has three independent matched pairs just as in the planar estimate, with an extra fixed unitary at the omitted link. The trace-free projection on both path outputs is contractive. The displayed function is $-2/\sqrt3$ times their Hilbert–Schmidt pairing. Applying the conditional path argument to both layers gives the following trace bound for all $648\cdot20/2=6480$ choices including their products,
$$
 \frac{1.080704}{g}\frac{6480u^8}{c^2}\frac43 C_4^2<.001004871.
$$

**Simple cycles in higher representations.** Use $\chi_j$ of dimension $j+1$ and $c_j(x)=I_{j+1}(x)/I_1(x)$. For a vertex-simple cycle of length $n$ in degree $j\ge2$, retain one product per degree vector with compatible squares. These vectors have unit Haar norm and the new degree vectors are disjoint from the preceding classes. The subset identity and $|\chi_j|\le j+1$ give a cost of at most $1.080704(j+1)^2 c_j(b)^n/g$ per cycle, including all its allowed products. At lengths $6,8,10$ the [directed nonreversing trace counts](WILSON_OCCUPIED_TAIL.md#6-checks-and-entire-tail) before division by $2n$ are $58320,1093824,24209280$. At even $n\ge12$ use $1296\cdot5^n/(2n)$ as an upper count. This is summable. For squares in degree at least three use the count 648. The verifier sums through $j=12$ and bounds the rest by twice the first majorant using $c_j(b)\le(b/2)^j/(j+1)!$.

For the adjoint square delete that face in both layers. With $a_i=(i+1)c_i(b)$ and negative indices zero, the coefficients of $\chi_2 v_b$ are
$$
              G_i=a_{i-2}+\mathbf1_{i\ge1}a_i+a_{i+2}.
$$
Apply Schatten Hölder on four independent matched pairs. For indices $i,j\in\{1,2\}$, let $D_{ij}=(i+1)(j+1)$ and $M_{ij}$ be the [three-staple bound](WILSON_RECTANGLE_PATHS.md#4-low-degrees-and-a-tail) for the expected sixth power, with [the tilted exterior moments](WILSON_DRESSED_RECTANGLES.md#3-the-product-of-a-rectangle-with-squares). The expected fourth power is bounded by $D_{ij}^{1/3} M_{ij}^{2/3}$ by Hölder, including in the outer probability. Else use $D_{ij} c_{\max(i,j)}(4b)^4$ by conditioning on the time partner. Sum against $G_iG_j$ through 12. The omitted dimension-weighted mass of the single series is at most three times the dimension-weighted Wilson tail from degree 11 by the tensor product rule. The bound for the joint sum is $.108207$. Multiply by $648 c_2(b)^4/c$ and the same factor $1.080704/g$. The cost for **all** the higher representations just listed is below $.000453944$.

Together with (3), using the unrounded comparisons, this gives an upper trace of $.039236529$ in the last row before the short windings and the unestimated remainder.

## 5. How a given square degree contributes

Use the rotation of the linear bracket $l$ from [the joint calculation](WILSON_JOINT_POLYGONS.md#3-linear-and-residual-operators) and keep the cardinality $m$ of the other subset fixed **after** rotating the remaining factors. Define a matrix $F$ with columns $1\le i\le648$ and rows $0\le m\le648$ by
$$
       F_{m,i} =
       \begin{cases}
         t\sqrt{3888} & i=m,\\
         2\sqrt{6i} & i=m+1,\\
         (2t+t^3)\sqrt{6i} & i=m+2,\\
         0 &\text{otherwise}.
       \end{cases}
$$
For the class $k=4,8$, the sum of the squared readings of the linear columns on $h$ is at most
$$
                    \frac{k}{12}\frac{w}{c^2}\|F\sqrt x\|_2^2 .
$$
Indeed enlarge to all subsets avoiding $p,q$, rotate on the remaining squares for each pair, and use the coefficient vector $(t,1,1,-2t-t^3)u^2/c$. In the first case a degree-$i$ column appears at most $324k$ times, in the middle two together at most $ki$ times with a factor two on the squared sum, and in the last case at most $ki/2$ times. Apply the triangle inequality within each row. The omitted degree zero has zero reading.

Take $\omega=(1,.55,.566,.51,.245,.03,.03,\ldots)$, constant from index six onwards. Cauchy–Schwarz in each row gives
$$
 \|F\sqrt x\|_2^2\le\sum_i \frac{(F^TF\omega)_i}{\omega_i}x_i,\qquad
 G_i^*=1+\left(1+\frac{\sigma_4+2\sigma_8}3\right)
         \frac{w}{c^2}\frac{(F^TF\omega)_i}{\omega_i}.
$$
For an upper bound the checker includes rows beyond the last actual occurrence and extends $\omega$ by the same positive constant. By (2) and the square enlargement,
$$
                  z^2\le\sum_i G_i^*x_i+r_h,                        \tag{4}
$$
where $r_h\ge0$ consists of the residual columns, other added families and the remaining features, with the trace costs of §§3–4. The winding terms may either be included in $r_h$ or treated separately. No diagonalization of the individual families is needed.


## 6. A cubic inequality and the flux split

Put $f_i=.00525\,i2^{i-1}$,
$$
 X=\min\{H_*,\sum_i G_i^*x_i/z\},\qquad Y=\sum_i f_i x_i/z .
$$
The ratios $f_i/G_i^*$ increase, checked over the entire range. The lower polygon for $Y$ at given $X$ starts at the origin and adds the pairs $(G_i^*d_i^*,f_i d_i^*)$ through $i=5$. Then use slope $.18$, between the fifth and sixth ratios, up to $H_*$. To verify a supporting line with slope $p$ subtract $pX$ from $Y$. Bound only the terms with negative coefficients using $x_i/z\le d_i^*$. All other terms are nonnegative. Clipping $X$ can only increase this difference.

At every vertex, including the origin, one has
$$
                   X^3\le Y,\qquad H_*^3\le Y+.1454(H_*-X).        \tag{5}
$$
Here are the upper abscissae and lower ordinates used in the scalar check.

| $X$ up | $Y$ down |
|---:|---:|
| .047062555 | .000177902 |
| .067596593 | .000388691 |
| .091504849 | .001062520 |
| .112746630 | .002500707 |
| .128956393 | .004806677 |
| .318580000 | .038938926 |

Convexity of the cube on nonnegative reals extends (5) along every segment and increasing $Y$ preserves it. When $z\le X$ we have $z^3\le Y$. For $X\le z\le H_*$ interpolate (5) at $z$ to get $z^3\le Y+.1454(z-X)$. Equation (4) still holds with the sum replaced by $zX$, since $z\le H_*$. This proves the per-eigenvalue bound
$$
                      z^4\le\sum_i f_i x_i+.1454 r_h.              \tag{6}
$$
Summation over the eigenvectors is justified by nonnegativity and the trace bounds. This is the step that uses the eigenvalue in each direction twice, once in (1) and again in the cubic interpolation.

Let $C$ denote the appropriate entry $.037443477,.037777715,.039236529$. With no flux split the right side summed in (6) is at most
$$
     .00525\cdot .191773+.1454(C+.004532+B/1.67219).
$$
This is strictly less than $.01030$ at each of the first-column thresholds, contradicting the chosen scaling.

For the sharper test use (6) only on the trivial sector. Denote the remaining raw trace in sectors with exactly $j$ odd axes by $B_j$, so $B=\sum_{j=0}^3 B_j$. All short winding terms in the list have exactly one odd axis, since two windings require at least twelve links. The other selected terms in §§3–4 are neutral except for possible higher-spin winding cycles. Keep the costs of all the latter from §4 as a separate trace $D_j$ in each nontrivial class, already in the normalized units. Reduce the neutral cost $C$ by $\sum_{j>0}D_j$. The nontrivial sectors are preserved by $P$, and the actual operator $R$ has equal traces within an axis-permutation class. Hence an upper bound on the full sum is
$$
 .00525\cdot.191773+
 .1454\left(C-\sum_{j>0}D_j+\frac{B_0}{1.67219}\right)
 +\sum_{j=1}^3\frac{\big(\mathbf1_{j=1}.004532+D_j+B_j/1.67219\big)^2}{\binom3j}.
                                                                    \tag{7}
$$
The equality of the actual traces holds even if the chosen subset of features breaks a tie asymmetrically. Equivalently one can bound the squared norm by the squared trace in each individual nontrivial sector. In the latter version the known short winding allowance is at most $.004532/3$ per one-axis sector by the symmetric cycle count. All other nontrivial contributions in any one sector are at most $.000454+.045/1.67219$. Since twice the known allowance plus this last number is below $.1454$, the total in (7) is at most
$$
         .00525\cdot.191773+.1454(C+B/1.67219)+.004532^2/3 .
$$
This proves the sharper tests. One can also keep (7) directly if the different $B_j$ are estimated separately and their total is larger.

~~~sh
python3 -B scripts/wilson_eigenvalue_budget.py
~~~

The two interval precisions are 160 and 256 bits. The Lean file checks the scalar identities, the matrix comparison given its minors, the rounded vertices, convex interpolation, per-direction charge and finite sum, and the final arithmetic. It does not check the analytical inputs or establish any of the open remainder bounds. All conclusions concern this fixed spacing.

