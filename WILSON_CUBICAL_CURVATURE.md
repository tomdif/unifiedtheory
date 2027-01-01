# A cubical interpolation with the Wilson energy coefficient

26 December 2026 · Geometric argument for review · [Sign lifts](WILSON_TWISTED_TRACE_LIMIT.md#2-a-lift-giving-one-flux-at-every-scale) · [The marked classical action](WILSON_EXTERIOR_MARKS.md) · [The stationary history](WILSON_ISOTROPIC_SADDLES.md)

## 1. A geometric bound without a blocking rule

Use unit lattice spacing on a rectangular four-torus. Let $\omega$ be a closed background of center signs in the conventions of the first link, recorded by its alternating matrix over $\mathbb F_2$. Let $\delta$ be the largest signed face chord, $S_\omega$ the sum of $1-\sigma_p\operatorname{Re}U_p$ on positive faces with $\operatorname{Re}$ the normalized trace of a unit quaternion. For $\delta$ below an absolute constant and any $0<\eta<1/4$ there is a smooth projective unitary connection of rank two with these center bits and
$$
     {\cal S}=\tfrac12\int \sum_{i<j}|F_{ij}|^2
                   \le (1+C\eta+C\delta)\, S_\omega .                 \tag{1}
$$
Here $F$ is the traceless curvature, in the imaginary quaternion norm. The coefficients are independent of the lengths. The construction uses the top line of a quaternionic matrix of size at most 16 at any point. The averaging in this matrix is chosen to get the coefficient **one** in (1).

For rank four the Chern number constraint gives
$$
                S_\omega\ \ge\ \pi^2/(1+C\delta).                    \tag{2}
$$
Sections 2–4 do not use any of the analytic renormalization arguments. Section 5 below gives a further application conditional on the two classical estimates in the header, covering arbitrary fields and marked configurations on sufficiently divisible periods.

## 2. A line over the cover

Use the lifted links on $\mathbb Z^4$ from the first link. Their ordinary face chords upstairs are the signed ones downstairs. Let $t\mapsto f(t)$ on $[0,1]$ be smooth nondecreasing, zero near zero and one near one, with $0\le f'\le1+\eta$, and with both square roots $\sqrt f,\sqrt{1-f}$ smooth. To construct $f$, first integrate a smooth cutoff between zero and one which vanishes near the endpoints and equals one except on short end intervals. Normalize to obtain a smooth step $f_1$ with derivative at most $1+\eta/3$. Next integrate a positive function on $(0,1)$ equal to a positive multiple of the distance to the nearer endpoint close to either end, smoothly rising to one and equal to one except on short end intervals. Normalize this integral to obtain $f_2$ with derivative at most $1+\eta/3$. Then $f_2$ and $1-f_2$ vanish exactly quadratically near the respective endpoints. Use $f=f_2\circ f_1$.

On a unit cube with coordinates $t_i$ write $x_i=f(t_i)$. Its vertices in local coordinates are $v\in\{0,1\}^4$. Put
$$
       \lambda_v(x)=\prod_{i:v_i=1} x_i\prod_{i:v_i=0}(1-x_i),
       \qquad r_v=\sqrt{\lambda_v}.
$$
Let $U_{vw}$ be the arithmetic quaternion average of the link products over all shortest coordinate paths from $v$ to $w$ in the cube, $U_{vv}=1$. These averages need not be unit. They satisfy $U_{wv}=\overline{U_{vw}}$. Define a Hermitian right-quaternionic matrix with vertex indices in the whole cover by
$$
                       H_{vw}=r_v U_{vw} r_w
$$
on this cube, zero outside its vertices. This is a single smooth family of finite-rank matrices. At a common face the active vertices and the paths joining them are in that face, and the weights are constant in the normal directions on sufficiently small one-sided collars.

For local estimates gauge the edges of the cube to identity on a coordinate tree. Let $\alpha$ be the largest face chord on this cube. Every remaining edge is $1+O(\alpha)$ by a bounded number of adjacent path exchanges. Thus $H$ differs by $O(\alpha)$ in norm from the projection $r r^*$ with real unit column $r$. Its eigenline near eigenvalue one is smooth, and the ambient flat derivative projected onto it defines a unitary quaternionic connection. Equivalently the orthogonal projection is the real spectral projection for the isolated cluster near one in the complex representation. Its quaternionic rank is one because this is true at zero error.

Under a lattice gauge transformation the matrix is conjugated by the constant diagonal operator of vertex gauges. In particular a period translation of the line is given by the signed shift of the vertex coordinates from the cover construction. The two orders of translating by periods $i,l$ differ by $(-1)^{\omega_{il}}$. The line with its connection therefore descends projectively. A rank-two complex lift and the numerical normalization are given in §4.

## 3. First derivative of the connection and its energy

Remain in the cube tree gauge, write $a_{vi}=\log U_{v,v+e_i}$ for $v_i=0$, so $|a_{vi}|\le C\alpha$. Let $b_{vw}$ be the average of the signed sums of these edge logs on the shortest paths from $v$ to $w$. In particular $b$ is imaginary and antisymmetric. We show that in a smooth local frame the connection one-form, in the variables $x_i$ before pullback, is
$$
             A=\sum_{v,w}\lambda_v b_{vw}\,d\lambda_w
                                              +O_{C^1}(\alpha^2).    \tag{3}
$$
There is no requirement to bound derivatives of square roots of vanishing weights.

To check this, use the auxiliary matrix $D_{vw}=U_{vw}\lambda_w$. At zero logs it is the idempotent $\mathbf1\lambda^T$ where $\mathbf1$ is the all-ones column. Its resolvent on a fixed small circle about one is uniformly bounded, including all derivatives of any fixed order with respect to the weights on the simplex. Apply the nearby spectral projection to $\mathbf1$ and normalize in the weighted norm $\sum_v\lambda_v|a_v|^2$ to obtain a column $a$. The column with entries $r_v a_v$ is a unit frame for the top line of $H$ since $H\operatorname{diag}(r)=\operatorname{diag}(r)D$. These constructions are smooth in $x$ and the edge logs up to the faces. At first order the variation of the projected column is $(I-\mathbf1\lambda^T)b\lambda=b\lambda$, because $\lambda^Tb\lambda=0$. Its weighted norm has zero first derivative. Thus
$$
             a_v=1+\sum_w b_{vw}\lambda_w+O_{C^2}(\alpha^2).
$$
The imaginary part of the inner product of the frame with its differential is $\sum_v\lambda_v\operatorname{Im}(\bar a_v\,d a_v)$. The terms from differentiating $r_v$ are real. This proves (3).

The leading form in (3) is exactly the tensor interpolation of the edge data,
$$
          \sum_i dx_i\sum_{v:v_i=0} a_{vi}
                  \prod_{k\ne i} x_k^{v_k}(1-x_k)^{1-v_k}.            \tag{4}
$$
For a direct proof pick independent random vertices $v,w$ with Bernoulli parameters $x,y$ respectively, and a uniform permutation of all four axes independent of them. Move from $v$ to $w$ in that order, omitting equal coordinates. This gives the same shortest-path average. The term for axis $i$ is $(w_i-v_i)$ times the log on an $i$-edge whose other coordinates are taken from $w$ on earlier axes and $v$ on later ones. Its expectation for this permutation is $y_i-x_i$ times the corresponding weighted average of the edge log. Differentiate in $y$ at $y=x$ to get (4). This is precisely $d_y\sum_{v,w}\lambda_v(x)b_{vw}\lambda_w(y)$ there.

Taking exterior derivative of (4), the $il$ component is the multilinear interpolation in the two other coordinates of the additive face curls. Each additive curl differs from the imaginary part of the actual ordered face product in this tree gauge by $O(\alpha^2)$. Also $A\wedge A=O(\alpha^2)$. Thus if $q_p$ is the chord on the face and $w_p$ its interpolation weight, we have pointwise
$$
       |F_{il}(x)|^2\le\sum_{p\parallel il} w_p(x)\,q_p^2+C\alpha^3 .
$$
We used convexity of the square and the bound of the imaginary part by the chord. In the physical cube coordinates multiply this inequality by $f'(t_i)^2 f'(t_l)^2$. The integral of $f'^2$ is at most $1+\eta$ and both $\int f$ and $\int(1-f)$ are $1/2+O(\eta)$ since $|f(t)-t|\le\eta$. Each parallel face therefore has coefficient at most $1/4+C\eta$ in its cube. Each face occurs in four cubes and $\sum_{\rm cubes}\alpha^3\le4\delta\sum_p q_p^2$. Since $q_p^2/2$ is the Wilson price, this proves (1).

## 4. Chern numbers in quaternion units

View the line as two complex dimensions by right multiplication by a fixed imaginary unit. Let $z_i$ be position divided by period on the cover. Multiply the signed shift in direction $i$ by the complex scalar
$$
                 \exp\left(\mathrm{i}\pi\sum_{l>i}\omega_{il}z_l\right).
$$
Its cocycle discrepancy is the same sign as for the signed shifts, so the new identifications give a complex rank-two bundle $E$. The projected connection descends in the traceless part. Supply a compatible scalar part by taking half the local determinant connection. Indeed the original shifts are constant quaternionic unitaries and the new scalar derivatives cancel in the traceless part. The determinant transitions are the displayed scalars squared since a quaternionic unitary on one line has complex determinant one. Thus $c_1(E)=\pm\sum_{i<l}\omega_{il}\,dz_i\wedge dz_l$ in integral cohomology, with sign depending on the shift convention. One can use the determinant potential $\mp2\pi\mathrm{i}\sum_{i<l}\omega_{il}z_i\,dz_l$ and integrate its curvature over the coordinate tori.

With anti-Hermitian curvature $F_E$ and $F=F_E-\tfrac12(\operatorname{tr} F_E)I$, expand the [Chern–Weil determinant](https://www.columbia.edu/~la2462/Riemann%20Surfaces%20II%20Notes.pdf#page=31) $\det(I+\mathrm{i}F_E/(2\pi))$. It gives
$$
 Q=\left\langle c_2(E)-\tfrac14 c_1(E)^2,[T^4]\right\rangle
              =\frac1{8\pi^2}\int\operatorname{tr}(F\wedge F).
$$
For an imaginary quaternion $v$ we have $\operatorname{tr}(v^2)=-2|v|^2$. Cauchy–Schwarz with the Hodge star gives
$$
        |Q|\le \frac{1}{4\pi^2}\int\sum_{i<l}|F_{il}|^2
                    ={\cal S}/(2\pi^2).                             \tag{5}
$$
Equality holds for self-dual or anti-self-dual curvature. The square of the integral lift of $\omega$ is twice its integral Pfaffian on the torus. In rank four the Pfaffian is odd, so $Q\in\mathbb Z+1/2$ for every such lift. Thus $\mathcal S\ge\pi^2$. Send $\eta\downarrow0$ in (1) to get (2), without taking a limit of connections.

## 5. Removing smallness for the marked classical problem

Assume the two **classical** estimates of the header and take $\omega$ of rank four. There is a fixed integer $H_0$ such that on periods divisible by $2^H$ with shortest period after division sufficiently large, $H\ge H_0$, every exterior state $(U,\Gamma)$ at index $j\ge0$ obeys
$$
       \boxed{\displaystyle
       \mathcal B_j(U,\Gamma)\ge\pi^2-C4^{-(j+H-H_0)} .}              \tag{6}
$$
Thus the bound is $\pi^2-o(1)$ already at a fixed amount of divisibility and $j\to\infty$. Here $\mathcal B_j$ is the nonnegative exterior action including the mark price in [the marked estimate (2)](WILSON_EXTERIOR_MARKS.md#1-result-and-which-transition-it-uses).

There is nothing to show if $\mathcal B_j\ge\pi^2$. For $H$ further deterministic steps choose the output on each link in the direction of its repaired observation mean, arbitrarily if the mean is zero. The pin price is exactly zero, including in the latter case. Choose on representatives and lift, so every new box has the **same** $\omega$ in its rescaled period basis. Use the prescribed forward marks. The one-step exterior inequality gives
$$
             \mathcal B_{i+1}+\epsilon_0(|\Gamma_i|+
                                    |\Gamma_{i+1}|)\le\mathcal B_i
$$
with a fixed $\epsilon_0>0$. It holds for arbitrary input and the repair and directional choice can be made equivariantly as in [the signed lift](WILSON_TWISTED_TRACE_LIMIT.md#2-a-lift-giving-one-flux-at-every-scale). Hence there are fewer than $\pi^2/\epsilon_0$ nonempty output levels. Take $H_0$ larger than this number. One of the last $H_0$ outputs has no marks, at $i\ge j+H-H_0+1$. All face chords there are at most the small regular threshold by [the forward allocation (9)](WILSON_EXTERIOR_MARKS.md#3-the-action-and-transition). The exterior action there is the regular value $A_i$.

Apply [the stationary history (1)–(2)](WILSON_ISOTROPIC_SADDLES.md#1-statement-and-scope) to this output. Its value includes a bare Wilson action plus nonnegative pin prices, and the bottom field has largest chord at most $C4^{-i}$. The history is built by covariant words and local gauge choices, so the same sign lift supplies a bottom field of the prescribed class. Equivalently construct on the doubled cover and use equivariance of the regular solution in the fixed cell gauges. For $i$ above a fixed threshold (2) gives
$$
            \mathcal B_j\ge\mathcal B_i=A_i
                 \ge S_\omega(\text{bottom})\ge\pi^2-C4^{-i}.
$$
Increase the constant for bounded remaining indices using nonnegativity. This proves (6). Only the small-chord bottom of a new regular history needs interpolation.

## 6. Undivided bare tori

Under the same classical hypotheses, if the shortest integer period is $D\to\infty$, the bare estimate extends to
$$
                        S_\omega\ge\pi^2-O(D^{-2/3})                 \tag{7}
$$
without divisibility. Choose $2^H\asymp D^{1/3}$ and increase each period to the next multiple of $2^H$. To insert one slice in direction $i$, copy the transverse links of a slice and use identity links to the copy, with the original forward links on the outgoing end. Move the sign seams off the inserted cut first. The additional $i$-faces are flat, and the transverse prices of the slice are repeated. The background represents the same bits. One can then move the stacks back by link signs. The extra price of repeating a chosen slice $q$ times is $q$ times its transverse action. Average to choose a slice of price at most the full current action divided by the current length. The four increases together cost a factor $1+O(2^H/D)$. On the enlarged lattice initialize the marks as in the exterior estimate, so $\mathcal B_0\le S_\omega$ there. Apply (6) at $j=0$ and divide by this factor. The errors are $O(2^H/D+4^{-H})$, as asserted.

These are action bounds. Even (6) cannot simply be exponentiated and compared with the quantum partition function without controlling the integration entropy and the common bulk term.


## 7. Checks

[Exact replay](scripts/wilson_cubical_curvature.py) · [Record](data/wilson_cubical_curvature.json) · [19 finite deductions](UnifiedTheory/Audit/WilsonCubicalCurvature.lean) · [Axiom replay](scripts/CheckWilsonCubicalCurvature.lean). These checks cover finite algebra and counting only.
