# What gravitational dynamics allow at a clock saddle

18 December 2026 · UnifiedTheory · [Previous matching construction](BOUNDARY_SMOOTH_DISCRIMINATION.md) · [Calculation](scripts/morse_null_energy.py) · [Results](data/morse_null_energy.json) · [Lean audit](UnifiedTheory/Audit/MorseNullEnergy.lean)

**Working result.** In the Morse metric class used for the previous construction, a saddle forces a logarithmically divergent integral of tidal curvature squared. The coefficient has a sharp lower bound fixed by the index. For the spheres covered by OpenAI's handle theorem the total coefficient is at least **1,959.39935** in the convention below. That gives a geometric obstruction even if a conformal factor is allowed to be singular. With round initial data and the project's conditional Einstein equations coupled to one free scalar, the incoming solution has zero Weyl curvature. It cannot reach even the first such saddle. The ordinary product does solve those equations with the same collars at a specific cosmological constant.

These are deductions under specified hypotheses. The full geometric argument is a research proposal open to review. The machine checks cover the algebra, a one-dimensional focusing theorem and numerical controls. No simulation of an exotic sphere is involved.

| Test | What it requires | What it excludes |
|---|---|---|
| Null Ricci at a regular point (§2) | Smooth positive metric multiplier at the tip, arbitrary nondegenerate saddle | Einstein gravity with any matter satisfying the null energy condition |
| Null focusing and volume (§3) | Exact round index-one or index-three model, any positive smooth multiplier on the puncture | Simultaneous finite volume and nonnegative null curvature |
| Weyl curvature (§§4–6) | General smooth Morse background, any such multiplier on the puncture | A finite absolute Weyl-square integral or a conformally flat incoming sector |
| Initial data (§7) | Round product collar, one free scalar and Einstein dynamics on the regular region | Any saddle of this form on a connected history from the collar |
| Pair probabilities (§8) | Fixed unit slab, uniform proper-volume sampling, specified dynamics or conformal class | The two earlier highly concentrated sample controls |

## 1 · Setup and the question that changed

The [finite matching construction, §5](BOUNDARY_SMOOTH_DISCRIMINATION.md) lets one choose a different ordinary and exotic history for each prescribed sampling budget. The histories can match all sampled order laws through that budget. It used freedom to select the geometry and redistribute volume. Here we impose an independent condition on the histories themselves.

Write $C_0=S^3\times[0,1]$ and $C_X=C_0\#X$ with two marked round collars. Use a smooth Morse function $f$ from the incoming level 0 to the outgoing level 1, equal to collar time there and temporal on the regular part. At a critical point $p$ the index $j$ counts the negative eigenvalues of the Hessian. Excise the critical points from the Lorentzian spacetime. Near each, take the [Morse metric of Dowker, Garcia and Surya](https://arxiv.org/pdf/gr-qc/9910034#page=2) with the following allowed variations

$$
 g=\Omega^2 g_*,\qquad g_*=|df|_h^2 h-(1+c^2)\,df\otimes df .
$$

Here $h$ is a smooth positive Riemannian metric and $c$ a smooth positive function through the critical point. Usually $\Omega$ need only be smooth and positive **off** the point. Section 2 states its stronger regularity assumption separately. There is no restriction to this metric far from the critical neighborhoods. We take signature $(-+++)$ and positive Ricci curvature on the unit round three-sphere. The volume element is $dV_g=\Omega^4 c |df|_h^4\,dV_h$.

We use [the project's continuum equation (13)](GRAVITY_FROM_CLOCK_CONSTRAINTS.md) as a conditional dynamical law. It requires the common matter metric, continuum fields and the specified constraint algebra. It is not a microscopic derivation. For every null $k$ it gives

$$
 \operatorname{Ric}_g(k,k)=8\pi G\,T(k,k).
$$

Both the trace and the cosmological term disappear. A real minimally coupled scalar with positive kinetic term gives $T(k,k)=(k\chi)^2$, even in the presence of a potential. Vacuum also passes the matter sign test. We take $G>0$. The **null energy condition** is $T(k,k)\ge0$. Its geometric counterpart is **null convergence**, $\operatorname{Ric}(k,k)\ge0$.

## 2 · A negative null component for every saddle with regular multiplier

In $h$-normal coordinates let $A=\operatorname{Hess}_p f$ be diagonal, with distinctness of its eigenvalues unnecessary. Under $\delta_r(x)=rx$ the metrics $r^{-4}\delta_r^*g_*$ converge in $C^2$ on compact annuli to

$$
 G_A=|Ax|^2 I-(1+C)(Ax)(Ax)^T,\qquad C=c(p)^2.
$$

Indeed $df(rx)=rAx+O(r^2)$ in coordinate components, and the pullback contributes two more powers of $r$. All scaled derivatives through order two have the corresponding Taylor limits. For smooth data the error is $O(r)$. If $\Omega$ extends smoothly and positively through $p$, divide the rescaled full metric also by $\Omega(p)^2$ for the same limit.

Choose axis 0 with **smallest absolute** eigenvalue $\lambda_0$. Of those with the opposite sign, choose one of smallest absolute value as axis 1. Divide $A$ by $\lambda_0$ and the limit metric by $\lambda_0^2$. Its diagonal data are now $(1,b,d,e)$ with $b\le-1$ and every remaining ratio $D$ either $\ge1$ or $\le b$. This works at indices 1, 2 and 3.

At $x=e_0$ the normalized metric is $\operatorname{diag}(-C,1,1,1)$. For either $K=e_0/\sqrt C\pm e_1$, calculation from the metric gives

$$
 \operatorname{Ric}(K,K)=L_C(b,d)+L_C(b,e),\qquad
 L_C(b,D)=-b^2+Q+\frac{Q+2}{C},\qquad Q=bD+b-D^2+D.
$$

For clarity, the two sections for the direction $D$ contribute $R_{0D0D}/C+R_{1D1D}$. Here $R_{0D0D}=1-D^2$ and $R_{1D1D}=-b^2+bD+b-D^2+D+(bD+b+D+1)/C$. The $01$ terms cancel and mixed Ricci vanishes by reflection. The [symbolic calculation](scripts/morse_null_energy.py) constructs these from first and second derivatives.

If $D\ge1$, then $Q\le-1-D^2$. If $D\le b$, then $Q=D(b-D)+b+D\le-2$. Thus each term is at most $-3$. Both attain $-3$ for equal absolute eigenvalues. For the actual metric let $k_r=n_r\pm s_r$ where $n_r$ is the unit clock normal and $s_r$ is the unit transverse direction obtained by projection of axis 1. A common reversal of time orientation is immaterial. Normalizing in the rescaled metric gives

$$
 \boxed{\displaystyle
 \lim_{r\downarrow0}\Omega(p)^2\lambda_0^2 r^4\,
       \operatorname{Ric}_g(k_r,k_r)\big|_{r e_0}\ \le -6 .}
$$

Ricci as a covariant two-tensor is unchanged by constant metric scaling. The factor in the limit comes from both normalized vector slots. The inequality persists on an open cone of regular points and nearby null directions by uniform convergence. A source supported **only** at $p$ cannot repair the equation there. Smooth positive changes of weights, of the auxiliary metric or of the cone width cannot remove it.

For this clock frame the integral of the squared negative part of the worst null component diverges logarithmically. The integrand is at least a constant times $r^{-8}$ on that cone and the volume scales as $r^7\,dr\,d\omega$. The same lower bound holds for the squared null residual of an Einstein equation with nonnegative null stress. In contrast, $|R|=O(r^{-4})$ makes the absolute Einstein-Hilbert scalar integral locally finite here. Section 4 removes the dependence on the observer and on the extension of $\Omega$ for the tidal-curvature test.

## 3 · Can a singular volume change rescue the original model?

Take the exact index-one quadratic model with Euclidean $h$ and constant $c$. Let $x$ be the signed negative coordinate and $\rho$ the radius in the other three. Put $v=\rho^2-x^2$, $u=2x\rho$ **with its sign**, $R=\sqrt{u^2+v^2}$ and $a^2=2R(R+v)$. In the region $\rho>0$,

$$
 g_*=du^2-c^2dv^2+a^2d\omega_2^2.
$$

Use null rays $u=cv-s$, $0<s<s_0<c\delta/2$, $-\delta\le v\le\delta$, at fixed angles, in a small chart. The only crossing of $u=0$ is at $v=s/c>0$, where $\rho>0$. Each ray avoids the deleted point and the collapsed angular axis. Its tangent $K=\partial_v+c\partial_u$ is affine for $g_*$.

The angular connection is $\Gamma^i_{Aj}=(\partial_A a/a)\delta^i_j$ for base indices $A$ and sphere indices $i,j$. Tracing gives $\operatorname{Ric}_*(K,K)=-2a''/a$ along the ray. With $w=1/\Omega$, the [null conformal transformation, equation (3.1)](https://arxiv.org/pdf/2106.09037#page=5) gives

$$
 \operatorname{Ric}_{g}(K,K)=2\left(\frac{w''}{w}-\frac{a''}{a}\right).
$$

This still works with arbitrary angle dependence of $\Omega$. Under null convergence, $F=aw'-wa'=a^2(w/a)'$ is nondecreasing. If $w/a$ rose above both endpoint values then the mean value theorem would first give positive $F$ and later negative $F$. Therefore $\Omega a$ is at least the lesser of its two endpoint values. Compactness of the two endpoint families, including their regular $s=0$ limits, gives a uniform strictly positive lower bound $m$.

For $|v|\le s$ and $s_0<\delta$, $a^2\le B s^2$ with $B=4((1+c)^2+1)$. Since $|du\,dv|=|ds\,dv|$ in the measure, the volume of this bundle for $\epsilon\le s\le s_0$ obeys

$$
 V_g\ \ge\int c\,\frac{m^4}{a^2}\,ds\,dv\,d\omega_2
 \ \ge\ \frac{8\pi c m^4}{B}\log\frac{s_0}{\epsilon}.
$$

Thus every finite-volume choice violates null convergence somewhere on the regular part, even if the multiplier has no limit. Reverse $f$ for index three. This proof uses the exact round cone, and its cutoff $s$ has the dimensions of a squared chart radius. It makes no general assertion about singular rescalings of anisotropic cones under null convergence alone.

## 4 · A conformally invariant integral at an arbitrary saddle

Define $\mathcal W=W_{abcd}W^{abcd}$ with the **full contraction** of the Weyl tensor. No factor of $1/4$ is included. This scalar can have either sign in Lorentzian signature. We examine $\int|\mathcal W|dV$ and also give the signed leading term. In dimension four $\mathcal W_{\Omega^2g_*}=\Omega^{-4}\mathcal W_{g_*}$ and $dV_{\Omega^2g_*}=\Omega^4 dV_{g_*}$ by the [conformal transformation of the Weyl tensor](https://assets.cambridge.org/97805215/14071/excerpt/9780521514071_excerpt.pdf#page=5). The densities agree **pointwise** on the puncture, even for angle-dependent growth or collapse.

Let $A^\circ=A-\tfrac14(\operatorname{tr} A)I$ and $c_0=c(p)$. With $r$ the local Euclidean radius in $h$-normal coordinates, the proposed local formula is

$$
 \begin{aligned}
 \int_{\epsilon<r<r_0}\!|\mathcal W|\,dV
 &=\kappa(A,c_0)\log(r_0/\epsilon)+O(1),\\
 \kappa(A,c_0)&=
 2\pi^2\,\frac{(1+c_0^2)^2}{c_0^3}\,
 \frac{\mathcal P(A)}{|\det A|},\\
 \mathcal P(A)&=\frac{26}{45}\big[\operatorname{tr}((A^\circ)^2)\big]^2
                  +\frac{8}{15}\operatorname{tr}((A^\circ)^4).
 \end{aligned}
$$

The same coefficient holds without the absolute value. It vanishes exactly for a scalar Hessian relative to $h(p)$, hence never at a saddle. This number is dimensionless and uses a logarithm of a **chart radius**. A smooth change of coordinates with nonsingular derivative changes the bounded term. Replacing the cutoff by a squared radius changes the logarithmic slope by a factor of two. Nothing here identifies the cutoff with a measured Planck length.

### 4.1 · Deriving the angular density

Use the homogeneous metric $G_A$ of §2 and change the integration variables to $y=Ax=\rho n$, $|n|=1$. Keep the tensor components in the original orthonormal coordinate frame. At $\rho=1$ rotate the first basis vector to $n$. Decompose $A$ in that frame as

$$
 A=\begin{pmatrix}a&t^T\\ t&B\end{pmatrix},
 \qquad B=B^T,\qquad
 L=2B^2-(\operatorname{tr}A)B-2tt^T,\quad L_0=L-\tfrac13(\operatorname{tr}L)I_3.
$$

A rotation of the spatial frame can diagonalize $B$ and leaves all three components of $t$ free. The electric components in these coordinates and the components with one time index are

$$
 W_{0i0j}=-\tfrac12(1+C)(L_0)_{ij},\qquad W_{0ijk}=0
 \quad (i,j,k\ \text{spatial}).
$$

Here is a direct way to reproduce the tensor algebra. At the evaluation point $u=Ax=e_0$, write $A_k$ for column $k$. Then

$$
 \begin{aligned}
 g_{,k}&=2(u\cdot A_k) I-(1+C)(A_ku^T+uA_k^T),\\
 g_{,kl}&=2(A_k\cdot A_l) I-(1+C)(A_k A_l^T+A_l A_k^T).
 \end{aligned}
$$

With $\Gamma_{ijk}=(g_{ij,k}+g_{ik,j}-g_{jk,i})/2$ form

$$
 R_{ijkl}=\tfrac12(g_{il,jk}+g_{jk,il}-g_{ik,jl}-g_{jl,ik})
 +g^{mn}(\Gamma_{mil}\Gamma_{njk}-\Gamma_{mik}\Gamma_{njl}).
$$

Subtract $g_{ik}P_{jl}+g_{jl}P_{ik}-g_{il}P_{jk}-g_{jk}P_{il}$, where $P=\tfrac12\operatorname{Ric}-\tfrac1{12}R g$. The [exact calculation](scripts/morse_null_energy.py) verifies every electric and mixed entry and the full contraction over both antisymmetric index pairs. Restoring the radial dependence gives

$$
 \mathcal W_{G_A}(x)
   =\rho^{-8}\,\frac{(1+C)^2}{C^2}\,
       2\left(\operatorname{tr}L^2-\frac{(\operatorname{tr}L)^2}{3}\right)
   \ \ge 0.
$$

By $dV_{G_A}=c_0\rho^4|\det A|^{-1}\rho^3d\rho\,d\omega_3$ the radial integral is logarithmic. The bounds on $\rho$ on each ray are both divided by $|A^{-1}n|$, so the logarithm of their ratio is unchanged. On a fixed annulus the scaled smooth metric differs from $G_A$ by $O(r)$ in $C^2$. Consequently the integral error on successive halved annuli is summable. The inequality $\big||x|-|y|\big|\le |x-y|$ gives the same conclusion at angular zeros.

### 4.2 · Angular average and the incoming side

For a direct verification of the average write $s_i=\operatorname{tr} A^i$, $m_i=n^TA^i n$, $a=m_1$ and $p=m_2-a^2$. Block multiplication gives

$$
\begin{aligned}
 \operatorname{tr}B&=s_1-a,& \operatorname{tr}B^2&=s_2-2m_2+a^2,\\
 \operatorname{tr}B^3&=s_3-3m_3+3a m_2-a^3,\\
 \operatorname{tr}B^4&=s_4-4m_4+4a m_3+2m_2^2-4a^2m_2+a^4,\\
 t^Tt&=p,\qquad t^TBt=m_3-2a m_2+a^3,\\
 t^TB^2t&=m_4-2a m_3+a^2m_2-p^2.
\end{aligned}
$$

Insert these into $2(\operatorname{tr}L^2-(\operatorname{tr}L)^2/3)$. In the eigenbasis of $A$, put $z_i=n_i^2$. Normalizing four independent standard Gaussians gives the uniform sphere law, with moments $\mathbb E\prod_i z_i^{k_i}=\prod_i(1/2)_{k_i}/(2)_{\sum k_i}$ using rising factorials. The exact expansion has 70 monomials. Their mean is $\mathcal P(A)$ above. Equivalently one can first center $A$, since adding a scalar matrix changes $L$ only by a scalar matrix. The area of $S^3$ is $2\pi^2$.

**Every open set of angular directions carries positive leading weight at a saddle.** The angular density is nonnegative, real analytic on the connected unit sphere and has positive average. It cannot vanish on an open set. In particular, each incoming local component contains a strict open sector where $x^TAx<0$ and the limiting density is positive on a smaller open patch. The Taylor approximation of $f$ preserves that strict sign. Thus even just this incoming component has infinite absolute integral near the point. Vanishing along a special ray would miss this fact. For example, in the two-plus-two equal-magnitude case all four eigenaxes give zero Weyl tensor, yet $\mathcal P=512/45$ for eigenvalues $\pm1$.

## 5 · Optimizing over the auxiliary metric and cone width

Let $K_o$ denote the minimum for either odd index, and $K_m$ the minimum for index two.

* For eigenvalues $(-x,b,d,e)$, all four magnitudes positive, let $y=(b+d+e)/3$. Averaging the three positives preserves the trace, decreases both centered power sums by convexity and increases the determinant magnitude. The new quartic is $(x+y)^4/2$. Hence $\mathcal P/|\det A|\ge (x+y)^4/(2xy^3)\ge128/27$. The optimum has $b=d=e=3x$. Reversing signs proves the index-three version.
* With two of each sign, average the two negative magnitudes to $x$ and the two positive magnitudes to $y$. The resulting quartic is $32(x+y)^4/45$. Division by $x^2 y^2$ gives a minimum of $512/45$ at $x=y$.
* For every $c_0>0$, $(1+c_0^2)^2/c_0^3\ge16/(3\sqrt3)$ with equality at $c_0=\sqrt3$. Squaring the comparison reduces it to $(c_0^2-3)^2(27c_0^4+14c_0^2+3)\ge0$.

Thus the sharp **local** bounds per unit natural logarithm are

$$
 K_o=2\pi^2\frac{16}{3\sqrt3}\frac{128}{27}=288.146963\ldots,\qquad
 K_m=2\pi^2\frac{16}{3\sqrt3}\frac{512}{45}=691.552712\ldots .
$$

These equalities concern the local metric class. They give no existence theorem for a solution of a field equation. At an extremum one can take $A=\pm I$, giving zero coefficient.

## 6 · The contribution forced by the four-sphere theorem

Use the handle statement of [OpenAI, *Exotic four-spheres detected by Khovanov homology*, Theorem 1.1(2)](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf) as an input. For the stated family $X=Z\#S$, with $S$ a homotopy four-sphere, every handle decomposition requires a one-handle and a three-handle. [Independent verification of exotic existence](https://math.mit.edu/~drew/exotic4sphere/) is a separate matter. The handle conclusion is stronger than existence alone.

Let $n_j$ count the **interior** critical points of $f$. Cap the two collars by balls with one new minimum and maximum. Since $\chi(X)=2$,

$$
 n_0+n_2+n_4=n_1+n_3.
$$

The $n_0+1$ zero-handles are connected by the one-handles because higher handles cannot join components. A spanning tree combines them into one ball and uses $n_0$ one-handles. The remaining decomposition must still have at least one. Reverse the argument for four-handles. This is [ordinary handle cancellation](https://www.manuelbaerenz.de/files/Thesis.pdf#page=30). Thus

$$
 n_1\ge n_0+1,\qquad n_3\ge n_4+1,\qquad n_2\ge2.
$$

The two middle saddles matter even when extra minima and maxima were inserted. Sum the coefficients over disjoint charts. With the same logarithmic cutoff rate in each,

$$
 \boxed{\displaystyle
 \kappa_{\rm total}\ \ge\ K_o(n_1+n_3)+K_m n_2
 \ \ge\ 2(K_o+K_m)=1959.3993508\ldots .}
$$

The limiting contribution from simultaneously halving those radii is at least $1358.15213\ldots$. This is an asymptotic statement. There is no uniform claim for the very first finite shell, and no claim that the particular spheres achieve equality. The standard cylinder admits a clock with no critical points. A standard cylinder deliberately given canceling handles can also have large coefficients. Large curvature alone cannot identify the smoothing.

### A variational interpretation

Allow all capped Morse presentations of a homotopy sphere and freely choose the local auxiliary metrics and widths, before imposing any dynamics. Write $\mu(X)$ for the least total number of critical points of a Morse function on closed $X$. Removing extra extrema by the tree cancellations leaves exactly one minimum and maximum and changes no middle count. In a reduced presentation the sum of odd counts equals the middle count $m$ and the total is $2+2m$. Thus the least possible $m$ equals $(\mu(X)-2)/2$.

Conversely, remove caps at the extrema of a minimizing function. At disjoint critical points choose $h(p)$ so that the Hessian has the optimal magnitudes of §5, and choose $c(p)=\sqrt3$. These choices extend by smooth interpolation through positive metrics and widths, with $h=df^2+\gamma$ and $c=1$ on the collars. The gradient remains temporal wherever regular. It follows that in this unrestricted presentation problem

$$
 \min \kappa_{\rm total}=(K_o+K_m)\frac{\mu(X)-2}{2}.
$$

This minimization allows the caps to be selected with the presentation. The preceding lower bound still applies for fixed marked collars. The formula reduces the optimization to a Morse number whose exact value for the OpenAI examples has not been computed here. Only the local singular coefficients enter the objective.

## 7 · Applying the field equation before the first singularity

Take the [project's scalar normalization](CLOSED_UNIVERSE_VACUUM_CLOCK.md) $16\pi G=1$ and a single free canonical scalar. Keep $\Lambda$ free as in [the general equation](GRAVITY_FROM_CLOCK_CONSTRAINTS.md). The equations in trace-reversed form are

$$
 \operatorname{Ric}=\Lambda g+\tfrac12 d\chi\otimes d\chi,\qquad \Box_g\chi=0.
$$

The Morse time $f$ is a geometric slicing function. We do not assume it is the scalar field $\chi$.

**Control with the original collars.** In a unit round static collar $g=-dt^2+\gamma_{S^3}$ one has $\operatorname{Ric}_{tt}=0$, $\operatorname{Ric}_{ij}=2\gamma_{ij}$. The spatial equation has left side $(2-\Lambda)\gamma$ and right side of rank at most one. Thus $\Lambda=2$, the spatial derivatives of $\chi$ vanish, and $\partial_t\chi=\pm2$. This solves the wave equation. The entire ordinary product with $\chi=2t$ is an exact solution. Vacuum alone cannot support these collars for any $\Lambda$. Selecting this scalar sector is an explicit modeling decision. Within it the collar forces the constants.

**Rigidity up to the first obstruction.** In a smooth compact slab with temporal $f$, each interior level is Cauchy on the regular product. On every compact interior time interval the spatial speed per unit $f$ of causal curves is bounded in a background metric. An inextendible causal curve cannot end partway through such an interval. Use [uniqueness of the maximal globally hyperbolic development for Einstein and a scalar field](https://people.kth.se/~hansr/mghd.pdf). A constant potential absorbs $\Lambda$ and a constant field rescaling gives the conventional coupling. The data in the collar have the explicit static development on $\mathbb R\times S^3$. This product is geodesically complete and inextendible. For example, geodesic segments in a hypothetical smooth extension leaving the embedded image would violate completeness by uniqueness of the geodesic initial-value problem. The regular Cauchy development of these data therefore embeds into the static product. In particular its Weyl tensor is zero.

For rigor when there are competing components or critical values, take the auxiliary flow $V=\nabla_h f/|df|_h^2$ starting from the whole incoming boundary. It suffices to use any smooth positive auxiliary metric globally. Until the first common stopping level $b$ the image of the open strip $(0,b)\times S^3$ is open and closed **within** $f^{-1}((0,b))$. Openness follows from the flow, closedness from compactness over closed subintervals. Each of its slices is a connected component of the level. The strip itself has compact slices and the Cauchy property just proved. Critical points in disjoint components cannot change its development.

If $b<1$, some sequence from this strip must accumulate on a critical point at level $b$, by compactness and local continuation of the flow. It cannot be a minimum. If it is a maximum, the whole small sphere just below it is a level component. Once the strip meets it, that sphere is the entire arriving slice. Nearby such slices fill the punctured neighborhood of the maximum, and shrink to it. The strip together with its starting boundary and this point is then an open and closed component with no outgoing end, contradicting connectedness. One can use the same argument with a sequence of approaching slices, since the punctured small sublevel neighborhood of a maximum is connected.

At a saddle the strip contains an incoming component of a small Morse neighborhood, by its open and closed property. Section 4.2 forces a nonzero Weyl tensor in an open patch of that very component. This contradicts the zero tensor on the strip. Thus the incoming evolution cannot end at any of the allowed critical points. If it reaches level 1, compactness and the regular final collar extend the flow to the whole closed interval. Its image is open and closed in the connected slab, hence exhausts it. We obtain a product without saddles.

This argument uses no prescription for evolution *through* a critical point. It works with an arbitrary singular $\Omega$ in the metric class of §1. The same incoming contradiction would follow whenever a prescribed development had finite absolute Weyl-square integral in the prospective incoming patch. For general inhomogeneous initial data, finiteness is an additional hypothesis. The field equation alone does not stipulate that integral.

**What is fixed on the regular solution?** In the static development both collar slices are entire constant static-time spheres, since the scalar is constant on each and the spatial image is open and compact. The embedding is defined across the boundary slices by attaching short static collar extensions. The interior image between the two static times is open and relatively closed there by compactness. It fills the entire intervening slab. Its duration is the volume divided by $2\pi^2$. Fixing that volume fixes the duration. The sampled order law then follows without a conformal ansatz.

**A check at zero cosmological constant.** The separate [closed homogeneous constraint](CLOSED_UNIVERSE_VACUUM_CLOCK.md) has no cosmological term. Its classical counterpart admits a regular comparison with different collars. With $-1/2\le\eta\le1/2$, let

$$
 g=a^2(-d\eta^2+\gamma),\qquad
 a^2=\frac{\cos(2\eta)}{\cos(1)},\qquad \chi'=\sqrt{12}\sec(2\eta).
$$

Here $\mathcal H=a'/a=-\tan(2\eta)$ gives $-3\mathcal H'=(\chi')^2/2$, $\mathcal H'+2\mathcal H^2+2=0$ and $(a^2\chi')'=0$. Substitution of $p_\alpha=-12V_0a^2\mathcal H$, $p_\chi=V_0a^2\chi'$ into the homogeneous constraint gives zero. Both boundary radii equal one, but the extrinsic curvatures differ from those of the static collars. This [Robertson-Walker spacetime is conformally flat](https://link.springer.com/article/10.12942/lrr-2004-9). The first-saddle contradiction applies to its Cauchy evolution while regular. This example does not hold fixed the static collar data or the static four-volume.

## 8 · A test using only event pairs

The following probabilities are model predictions under independent sampling with density proportional to proper four-volume. The [ordering fraction](https://link.springer.com/article/10.1007/s41114-019-0023-1) is the chance that either event is strictly in the other's causal future, with null pairs of measure zero.

### Exact scalar prediction

For a static unit sphere the probability of spatial separation less than a time gap $x\le\pi$ equals the spherical cap fraction $F(x)=(x-\tfrac12\sin(2x))/\pi$. Thus at duration $T\le\pi$,

$$
 q_0(T)=\frac{2}{T^2}\int_0^T(T-x)F(x)\,dx
       =\frac{T^3/3-T/2+\sin(2T)/4}{\pi T^2}.
$$

For the original unit slab with $V=2\pi^2$, §7 gives **$q_0(1)=0.0193079424$**. A seeded independent simulation found 19,575 comparable pairs in one million trials. For the $\Lambda=0$ comparison the conformal-time density is proportional to $\cos^2(2\eta)$. Integrating $F(|\eta-\eta'|)$ against two normalized draws gives $0.0124746174$. These probabilities describe different boundary preparations.

### Allow any null-convergent source in the static conformal class

Write $\tilde g=w^{-2}g_0$, with $g_0=-dt^2+\gamma$ and $w=1$ in both collars. Along every unit-speed static null ray, $\operatorname{Ric}_0(k,k)=2$. Null convergence requires $w''+w\ge0$ by the same conformal identity as §3. For $0<T<\pi$ let $H=w''+w$ along the ray. Solving from the nearest end, where $w=1,w'=0$, gives $w(t)\ge\cos(\min(t,T-t))$ since the sine kernel is positive. For the other direction, the solution with the two endpoint values is

$$
 w(t)=\frac{\cos(t-T/2)}{\cos(T/2)}
  -\int_0^T \frac{\sin(\min(t,u))\sin(T-\max(t,u))}{\sin T}\,H(u)\,du .
$$

Every interior point lies on such a crossing ray. Consequently for the volume density $D=w^{-4}$,

$$
 \cos^4(T/2)\le D\le \sec^4(T/2).
$$

If total volume is also unchanged, the probability of any two-event pattern is bounded relative to the static probability by the squares of these density bounds. At $T=1$ this gives

| Quantity | Lower | Upper |
|---|---:|---:|
| Pointwise volume density relative to the round product | 0.5931328 | 1.6859631 |
| Probability of a comparable pair | 0.00679266 | 0.05488228 |

A further rigidity holds for two conformally related Einstein solutions with **identical scalar fields**. The null source term is identical, so $w''=0$ along each background affine null ray. A ray starting in an unchanged collar has $w=1$ throughout. This argument requires ray coverage to constrain a full region.

### Adversarial controls and a finite decision rule

[The previous synthetic controls A and B](BOUNDARY_SMOOTH_DISCRIMINATION.md) use $D=0.001$ outside narrow bumps on the time plateau. Both violate the pointwise bound. They can also be rejected without measuring $D$. The plateau has length $0.996$, each bump has radius $0.005$, its mixture has mass fraction $0.999$ there, and the chance that two independently chosen sites coincide is $1/2$. Two draws from that same site at time distance exceeding the bump diameter must be comparable. The area of these times within the plateau is $(0.996-0.010)^2$. Hence in both controls

$$
 q_{A,B}\ \ge\ \tfrac12 [0.999(0.996-0.010)]^2
  =0.485126290098 .
$$

For a concrete rule, take **64 disjoint independent pairs** from 128 independent events, pairing uniformly without looking at the order. Reject the conformal null-convergent family at 14 or more comparable pairs. The binomial upper tail at $p=0.056$ is below $9.93\times10^{-6}$. The probability of missing A or B is below $4.20\times10^{-6}$ using $p=0.48$. These are model-conditional sampling bounds, with the rule chosen from the analytic separation. The $\binom{128}{2}$ overlapping comparisons are dependent. Treating them as independent would overstate the evidence.

This test addresses the two specific ordinary controls and a specified dynamical class. No two-event threshold is claimed for all ordinary versus exotic geometries. Rejection could reflect different matter, geometry, collars, volume, sampling bias or a failure of the assumed continuum equations.

## 9 · Verification and remaining limits

* [Lean](UnifiedTheory/Audit/MorseNullEnergy.lean) checks 21 results including the eigenaxis selection, conditional curvature bounds, the one-dimensional differential maximum principle and focusing implication, minimization of the angular quotient for both index types, and the final count inequality given the handle inputs. [The audit commands](scripts/CheckMorseNullEnergy.lean) report only the standard axioms of propositional extensionality, classical choice and quotient soundness. Lean does not formalize the geometry, Khovanov theorem, Einstein evolution, manifold integration or sampling law here.
* [Python](scripts/morse_null_energy.py) constructs the full symbolic tensor at an arbitrary direction, reduces the angular polynomial exactly and checks 26,880 exact axis and width choices over 3,584 ordered indefinite integer spectra. The largest normalized null component is $-6$. A separate numerical connection calculation uses complex first derivatives and a fourth-order stencil. On five saddle cases the largest relative error in the integrated coefficient was about $2.11\times10^{-12}$. The isotropic definite control has coefficient zero.
* In a curved auxiliary metric with cubic corrections to $f$, varying width and multiplier, and Hessian $(1,-1.5,2,-2.5)$ the predicted limit is $-22.82544379$. At radius $6.4\times10^{-6}$ the two normalized contractions were $-22.82535782$ and $-22.82534306$. The same independent routine checks static and recollapsing scalar equations. See the [machine-readable output](data/morse_null_energy.json).

The original geometric matching theorem remains a kinematic result. The new obstruction falls on the **chosen clock geometry**, including any ordinary rival decorated with the same saddles. The link to smooth structure is that the stated exotic examples force such saddles for every capped Morse clock, while a regular choice is available on the standard product.

There is no derived quantum weight here. An explicit positive weight penalty for the absolute Weyl-square integral would suppress these cones as the cutoff is removed. Neither a Lorentzian phase nor the Einstein-Hilbert action alone supplies that penalty. The [project's treatment of curvature terms](INDUCED_TENSOR_DYNAMICS.md) concerns specified regulators and includes subtraction ambiguities. One cannot import a sign or probability rule from it.

The direct unresolved question is whether a microscopic clock regularization must approach a Morse cone at all. The Weyl calculation is stable under rescaled $C^2$ convergence on annuli to the stated tangent metric up to conformal changes. Mere convergence without an integrable rate suffices for the limiting shell cost and the logarithmic slope, though the bounded error in §4 may then grow sublogarithmically. A different limiting cone, a non-Morse clock, a cutoff core of fixed size, or a change of the effective field equations requires its own analysis.
