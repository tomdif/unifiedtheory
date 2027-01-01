# What a clock can measure when a spatial slice changes topology

18 December 2026 · UnifiedTheory working note · [Previous Weyl calculation](WEYL_CLOCK_SADDLE.md) · [Numerical checks](scripts/scalar_clock_volume.py) · [Data](data/scalar_clock_volume.json) · [Lean reductions](UnifiedTheory/Audit/ScalarClockVolume.lean)

**Question.** The earlier fermion calculation found two geometries with identical normalized propagation but different volumes. Which consequences of a forced saddle survive that ambiguity? Which additional measurement could decide between the two?

**Result.** In a fixed smooth chart, the turning of the cone alone has a sharp lower bound around a Morse point. A local rescaling of the whole wave operator cannot remove it. If the full kinetic coefficient also extends with two continuous derivatives, two physical requirements follow in the chosen units. The inverse scalar susceptibility grows at least as $r^{-2}$ and the smallest proper area of a unit tangent square falls at least as fast as $r^2$. The latter forces an increasing oscillator cutoff on the project's metric screen, including for a non-Gaussian implementation with the same second moments.

**Scope.** These are proposed deductions for review. The turning integral measures a property of a cone in a specified chart. The model has yet to assign a dynamical cost to it. The matter probes below realize distinct conditional calibrations. Their agreement on data generated from a shared metric tests reconstruction. Establishing a common metric from one microscopic phase is an open problem.

## 1 · What the four-sphere result contributes

Use [item 2 of the OpenAI preprint's main theorem](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/build/X-head.tex#L32-L49) as an input for the family it specifies. Every handle presentation of those smooth homotopy four-spheres requires a one-handle and a three-handle. This stronger statement is what matters here. Exotic existence alone would leave this particular count open.

Remove two ball interiors, take the marked incoming and outgoing collars, and require a smooth real Morse clock $f$ agreeing with time on both collars. Cap them with one new minimum and maximum. Write $n_j$ for the **interior** counts. A spanning tree joins the extra zero-handles using $n_0$ one-handles. Combining the tree into one ball must still leave a one-handle. Turn the picture upside down and use the Euler characteristic of the capped sphere, as in [the earlier handle argument](MORSE_NULL_ENERGY.md). Thus

$$
 n_1\ge n_0+1,\quad n_3\ge n_4+1,\quad
 n_2=n_1+n_3-n_0-n_4\ge2.
$$

At least four distinct saddle neighborhoods are unavoidable for this clock. The standard cylinder permits a clock without them. A standard history deliberately given the same saddles also incurs every local bound below. A different clock class or a region where the propagation law ceases to be Lorentzian changes the problem.

## 2 · A sharp test using just the cone

Choose a smooth chart centered at a nondegenerate critical point, with a fixed Euclidean norm for comparing components. Unless expressly specified, the Euclidean metric is a measurement reference. Use any $C^1$ symmetric representative $D$ of the Lorentzian quadratic form on covectors on the punctured ball. Its signature is $(-+++)$. Require $df$ timelike throughout this ball. Set

$$
 n=\frac{df}{|df|},\quad \chi=-n^TDn>0,\quad
 \rho=(\chi\sqrt{-\det D})^{1/3}.
$$

For the canonical scalar $D=\sqrt{-\det g}\,g^{-1}$, $\chi=V/N$ and $\rho=V^{2/3}$, with $N$ the lapse and $V$ the spatial volume density in an orthonormal chart frame adapted to $n$. This follows from $\det D=\det g$ in four dimensions and $-g^{-1}(n,n)=N^{-2}$, including with shift. The normal is a **unit chart conormal**. Using $f$ itself as time while leaving the tangent coordinates fixed would multiply the time kinetic coefficient by $|df|$.

Let $T$ be the unit negative eigenvector of $D$, oriented by $T\cdot n>0$. This sign is well defined because a timelike covector cannot be orthogonal to the negative eigenspace. Write $P=I-TT^t$. Measure just the derivative mixing this line with its three perpendicular directions,

$$
 \mathcal T^2=\frac{2}{\rho^2}\sum_{\mu=0}^3
 \left|P(\partial_\mu D)T\right|^2 .
 \tag{1}
$$

Under $D\mapsto s(x)D$ for any positive differentiable $s$, $\rho\mapsto s\rho$ and $PDT=0$ kills every derivative of $s$. **The reading is exactly unchanged.** It also obeys $\mathcal T\le |\nabla(D/\rho)|_F$ by orthogonal decomposition, since the off-diagonal block occurs twice. A cone readout requires all directions, the relative tilt and a common smooth chart. Three speeds on coordinate axes are inadequate. This is a comparison in a chosen chart, without invariance under arbitrary chart changes.

### The bound and its proof

On every sufficiently small annulus,

$$
 \boxed{\displaystyle
 \int_{\epsilon<|x|<R}\mathcal T^4\,d^4x
       \ \ge\ 1152\pi^2\log(R/\epsilon).}
 \tag{2}
$$

1. The negative eigenvalue is simple. Homotope $T$ to $n$ by normalized straight segments and $n$ to $Hx/|Hx|$ using $df_x=Hx+O(|x|^2)$ for the nonsingular Hessian $H$. The degree on each small sphere is $(-1)^j$ at index $j$, by the [local index calculation](https://web.math.ucsb.edu/~bigelow/books/MilnorDiff.pdf#page=21). All five Morse indices have absolute degree one. Related causal questions for special Morse metrics appear in [Borde, Dowker, Garcia, Sorkin and Surya](https://arxiv.org/abs/gr-qc/9901063).
2. Write the eigenvalues as $-a,\lambda_1,\lambda_2,\lambda_3$ with all four magnitudes positive. Rayleigh's bound gives $a\ge\chi$. Differentiate $DT=-aT$ and project. In an orthonormal positive frame, $P(\partial D)T=-(D+aI)\partial T$. Thus the derivative of $T$ is weighted by the three positive gaps. Put
$$
 \Gamma=\frac{\prod_i(a+\lambda_i)}{8\rho^3}
 =\frac{a}{\chi}\prod_i
 \cosh\left(\tfrac12\log(\lambda_i/a)\right)\ge1 .
 \tag{3}
$$
This uses $\sqrt{-\det D}=\sqrt{a\lambda_1\lambda_2\lambda_3}$. Equality requires $T=n$ and $\lambda_i=a$ for every $i$.
3. On the angular unit sphere write $J$ for the absolute Jacobian of $T(r\,\cdot)$. Drop the radial derivative and apply the arithmetic-geometric mean inequality to the three squared singular values of $(D+aI)D_\omega T/\rho$ between tangent spaces. Their unsquared product is $8\Gamma J$. Hence
$$
 r^4\mathcal T^4\ \ge\ 36(8\Gamma J)^{4/3}
 =576(\Gamma J)^{4/3}.
$$
The degree implies $\int_{S^3}J\ge 2\pi^2$. Hölder gives $\int J^{4/3}\ge 2\pi^2$, so integration in $dr/r$ proves (2). A stronger shell coefficient is $1152\pi^2(\min_{S_r}\Gamma)^{4/3}$. No global spatial tetrad or smooth extension through the tip was used.
4. In a Morse chart with $f=f(0)+x^tHx/2$ and $H$ diagonal with entries $\pm1$, $n=Hx/r$. The form $D=s(x)(I-2nn^t)$ realizes equality for any smooth positive $s$ on the puncture. Indeed $\rho=s$, $|\nabla n|_F^2=3/r^2$ and $\mathcal T^2=24/r^2$. Conversely, equality on the whole annulus forces $J=1$ and $\Gamma=1$ by equality in the preceding inequalities and continuity. In that chart this fixes exactly this cone, leaving $s$ entirely free.

The four required neighborhoods therefore give a **combined coefficient at least $4608\pi^2$** with disjoint balls and a common radius ratio. This coefficient belongs to (1) alone. It cannot be added to the earlier curvature or unit-vector integrals. The result implies no suppression in a path integral without an independent law weighting this quantity.

### A version for a calibrated response

If $D$ has its absolute scalar normalization, put $B=1/\chi$. From (1) and $a+\lambda_i\ge\chi$,

$$
 \int |\nabla D|_F^4\,d^4x
 \ge 72\pi^2 \int_\epsilon^R
      [\max_{S_r} B]^{-4}\,\frac{dr}{r}.
 \tag{4}
$$

Here the same annulus is understood. Use $|\nabla D|_F^2\ge 2\chi^2|\nabla T|_F^2$ and the angular degree bound $\int_{S^3}|D_\omega T|_F^4\ge18\pi^2$. Alternatively (2) shell by shell gives the bound with integrand $1152\pi^2\min_{S_r}V^{8/3}$ in place of $72\pi^2 [\max B]^{-4}$. A uniform upper bound on the inverse susceptibility or a uniform lower bound on spatial volume therefore obstructs a finite fourth-power gradient integral of the raw coefficient.

## 3 · Opposite points put a bound on proper area

Work now with an absolutely calibrated $D=\sqrt{-\det g}\,g^{-1}$. First, if $D$ extends continuously to zero, **$D(0)=0$**. For every fixed Euclidean unit covector $v$, the degree of $T$ supplies points on each shell where $T=v$ and points where $T\perp v$. The signs of $v^tDv$ are respectively negative and positive. Taking both limits gives zero for every $v$ and polarization proves the assertion. In fact the operator-norm oscillation on a shell is at least $\min_{S_r}\chi$.

Use exact Morse coordinates $f=f(0)+x^tHx/2$ with $H$ diagonal with entries $\pm1$. At $x$ and $-x$ the unit conormals are opposite. Compare both matrices in the same chart basis with first axis along $n(x)$. Define

$$
 \Delta=\|D(x)+D(-x)\|_{\rm op},\qquad
 \alpha_\pm=\sqrt{\lambda_1(q_\pm)\lambda_2(q_\pm)}
$$

where $q$ is the spatial metric on the common tangent hyperplane and $0<\lambda_1\le\lambda_2\le\lambda_3$. The quantity $\alpha$ is the smallest proper area of a Euclidean unit tangent square. Then

$$
 \boxed{\chi_++\chi_-\le\Delta,\qquad
        \alpha_++\alpha_-\le\Delta.}
 \tag{5}
$$

To prove the second inequality while permitting arbitrary shift, write each matrix as

$$
 D=\begin{pmatrix}-\chi& b^t\\ b&C\end{pmatrix},
 \qquad S=C+bb^t/\chi=NV q^{-1}.
$$

The Schur complement follows by block inversion. Its smallest eigenvalue is $s=NV/\lambda_3$ so $\alpha^2=\chi s$. A single unit tangent vector perpendicular to **both** $b_+$ and $b_-$ exists in three dimensions. On it the two rank-one terms vanish. Its Rayleigh quotient gives $s_++s_-\le\Delta$. The normal quotient gives the first inequality of (5). Cauchy-Schwarz applied to $\sum\sqrt{\chi_\pm s_\pm}$ proves the second. The isotropic form $D=r^2(I-2nn^t)$ attains both bounds.

If $D$ extends $C^2$, its linear terms cancel between opposite points. Since $D(0)=0$, $\Delta\le Cr^2$ uniformly. Consequently

$$
 B_\pm\ge 1/(Cr^2),\qquad \alpha_\pm\le Cr^2 .
$$

This is a constraint on response in a regular chart at fixed field normalization. A different time parameter with singular Jacobian, or a physical prefactor in the scalar action, changes the interpretation. Continuity alone makes both $\chi$ and $\alpha$ vanish without this rate.

### How many oscillator levels would the screen need?

Use the [metric screen's moments](VOLUME_SCREEN_INDUCED_CURVATURE.md) with normalized profile $\psi=f_s/\|f_s\|_2$ and $2\int yy^t|\psi|^2=q^{-1}$. In fixed internal oscillator units the mean total excitation is

$$
 \bar n=\tfrac12\int(|\nabla_y\psi|^2+|y|^2|\psi|^2)dy-\tfrac32
 \ \ge\ \tfrac14(\operatorname{tr}q+\operatorname{tr}q^{-1}-6)
 \ \ge\ \tfrac12(\alpha+\alpha^{-1}-2).
 \tag{6}
$$

For the first inequality, integrate the derivative of $y_i|\psi|^2$ in a principal direction and use Cauchy-Schwarz to get $\int|\partial_i\psi|^2\ge\lambda_i/2$. This holds for finite-energy profiles, with equality for the centered Gaussian of precision $q$. Pair the two smallest eigenvalues and then their inverses by arithmetic-geometric mean. The last eigenvalue and its inverse sum to at least two.

A cutoff at total Hermite number $L$ implies $\bar n\le L$. Therefore at each endpoint $L\ge 1/(2\Delta)-1$ and **at one endpoint** $L\ge 1/\Delta-1$. At fixed finite cutoff the prescribed moments cannot persist to the tip of a $C^2$ response. The lower bound concerns a normalized shape. It does not imply that the unnormalized energy $V\bar n$ diverges. An adaptive change of oscillator units must be accounted for independently.

## 4 · How the previous three controls separate

Use the [earlier quaternion currents](WEYL_CLOCK_SADDLE.md), $y=Hx$, $Q_y\xi=\bar y\xi$ and $O=Q_y/r$. The regular frame $O$ takes $n$ to the first axis. Compare $M_A=Q_y$, $M_C=r^2Q_y$ and $M_B=\operatorname{diag}(1,E)Q_y$ where

$$
 E=\begin{pmatrix}1&0&\cos r^2\\0&1&0\\0&0&\sin r^2\end{pmatrix}.
$$

For the **conditional** raw densitized tetrad calibration $D=|\det M|^{-1/3}M^t\eta M$, $\eta=\operatorname{diag}(-1,1,1,1)$, all three have $T=n$. Their inverse susceptibilities and the mean oscillator numbers of the exact Gaussian at $r=1/64$ are as follows.

| Model | $\chi(r)$ | $B$ | $\bar n$ | Cone turning relative to (2) |
|---|---|---:|---:|---:|
| A | $r^{2/3}$ | 16 | 10.5469 | 1 |
| B | $(r^2/\sin r^2)^{1/3}$ | 1.0000 | 5,118.5001 | 89,201.7774 |
| C | $r^2$ | 4,096 | 3,070.5002 | 1 |

A extends continuously but lacks a first derivative at zero. B retains a finite kick by giving up continuity of the full coefficient. C has $D=r^2 I-2(Hx)(Hx)^t$, a smooth polynomial. At this radius the four-volume densities of A and C are $1/256$ and $1/16{,}777{,}216$. They differ by a factor of **65,536** while all normalized cone measurements agree. The comparison uses $r^{4/3}$ and $r^4$ respectively.

For B choose any convenient positive scale and write $D=O^t\operatorname{diag}(-1,E^tE)O$. Then $\rho=(\sin r^2)^{1/3}$. Since $T=n$ is independent of radius and its angular derivative is an isometry, (1) gives the exact shell ratio

$$
 \frac{r^4\mathcal T^4}{576}
 =\frac{(1+\cos^2(r^2)/6)^2}{(\sin r^2)^{4/3}}.
$$

It grows as $(49/36)r^{-8/3}$. This is stronger than a logarithmic lower bound. The [numerical test](scripts/scalar_clock_volume.py) reads the Gram matrix from chiral energies and differentiates the reconstructed representative on great circles. Across seven radii, all five index signs and an angular rescaling, the largest relative error was below $1.7\times10^{-8}$. At the same time 2,048 independent pairs of skew metrics with nonzero shifts passed (5) and the gap-product test. These examples are local model data. They need not solve any gravitational equation.

The [film comparison](ONE_BUTTON_SPHERE.md) gives an additional check on angular calibration and a separate obstruction to combining two independently variable directions.

## 5 · Four ways to read the missing scale in a regular patch

Take local time and space coordinates with zero shift for the stationary experiments. For a full cone with a common tilt, the tilt must also be measured and removed. Use unit coordinate cells and $\hbar=1$. Let $F=N e_s$, $e_s^te_s=q^{-1}$. The aligned chiral bands at six momenta determine the Gram matrix $A=F^tF$ by polarization of the three axis lengths and three pair-sum lengths. A common scalar energy shift disappears in a band difference. Write

$$
 d=\sqrt{\det A}=N^3/V,\quad \chi=V/N,\quad
 N=\sqrt{d\chi},\quad q=d\chi A^{-1},\quad
 \boxed{\mathcal V=NV=d\chi^2.}
 \tag{7}
$$

This is the usual reconstruction from an absolutely normalized wave action in four dimensions. For the analogue-metric setting see [Visser on acoustic propagation](https://arxiv.org/abs/gr-qc/9311028). The issue here is how a regulated detector would get the extra quantity.

**1. Symmetry and a local perturbation.** Take a canonical scalar with Hamiltonian $\mathcal H=\tfrac12\sum P_i^2/\chi_i+\tfrac12 Q^tKQ$. Let $\mathcal J=\sum_i P_i$ generate the known constant shift of every $Q_i$. For an arbitrary nonzero scalar gain $g_i$, $Y_i=g_i Q_i$. On the canonical quadratic domain,

$$
 R_i=i[\mathcal J,Y_i]=g_i,\quad
 C_i=[Y_i,[\mathcal H,Y_i]]=g_i^2/\chi_i,\quad
 B_i=C_i/R_i^2 .
$$

Here $i$ as an index denotes a site and the prefactor in $R$ is the imaginary unit. Potential terms commute with $Q$. Terms linear in momenta from a prescribed shift do not survive the double commutator. The measurement is instantaneous, so a clamped external gain can vary between measurements. The strength of a unit symmetry shift must be known. If geometry fluctuates quantum mechanically, an expectation of the inverse coefficient need not equal the inverse of its mean.

**2. The constant mode of a stationary wave.** Let $K$ be symmetric positive semidefinite with kernel exactly the constant vectors, $X=\operatorname{diag}\chi$, $G=\operatorname{diag}g$, $L=X^{-1/2}KX^{-1/2}$. The graph Laplacian is a standard example with [one zero mode per connected component](https://www.cis.upenn.edu/~jean/math-deep.pdf#page=715). The displacement response at zero initial velocity, in sensor units, is

$$
 G X^{-1/2}\cos(t\sqrt L) X^{1/2}G^{-1}.
$$

Both the input and output use the same stationary gains. Its diagonal is unchanged by this similarity. Average with weight $2(1-t/T)/T$ on $[0,T]$. Each mode gets multiplier $(\sin(\sqrt\lambda T/2)/(\sqrt\lambda T/2))^2$, with value one at zero. The unit null vector is proportional to $X^{1/2}\mathbf{1}$. Thus the limiting diagonal is $p_i=\chi_i/\sum\chi_j$. One reference site fixes the scale. If $\lambda_1$ is the first positive eigenvalue and $\delta=4/(\lambda_1T^2)$ then

$$
 p_i\le\widehat p_i\le p_i+(1-p_i)\delta,\quad
 \widehat\chi_i=\chi_0\widehat p_i/\widehat p_0,\quad
 \max_i|\widehat{\mathcal V}_i/\mathcal V_i-1|
 \le (1+\delta/\min p_i)^2-1.
$$

Removing the zero mode, pinning the field or allowing independent disconnected sectors breaks this inference. A changing background cannot simply be assumed frozen for arbitrarily long.

**3. The independent spatial screen.** With the [Gaussian and fourth-moment locks](VOLUME_SCREEN_INDUCED_CURVATURE.md) one reads $V_s=\int f_s^2$, $q_s^{-1}=2\int yy^t f_s^2/V_s$ and $(2\pi)^{3/2}\int f_s^4=V_s^3$. Then $N_s=(dV_s)^{1/3}$, $\mathcal V_s=N_sV_s$. Test the full tensor $A=N_s^2 q_s^{-1}$. The determinant alone misses a compensating shear.

**4. A controlled mass change.** In the [aligned chiral model](HODGE_CHIRAL_CONE_SELECTION.md) choose $\beta$ exchanging the two two-component blocks. Vary only a known proper mass, with fixed lapse and all other terms held constant. Read the same on-site block of the generator twice. If $H(m)=H_0+\bigoplus_i m N_i\beta$, then

$$
 N_i=\frac{\operatorname{tr}\{\beta[H(m_2)-H(m_1)]_{ii}\}}{4(m_2-m_1)},
 \qquad \mathcal V_i=N_i^4/d_i .
$$

The Wilson term and arbitrary fixed hopping cancel. This requires access to a local generator difference. A global spectral gap is a different measurement. Relative lapses and shifts remain real concerns in the [project's temporal calculation](CHIRAL_CLOCK_TEMPORAL_RESPONSE.md).

In a $5^3$ periodic control with random skew frames, the ratio of largest to smallest sensor gain was about 870,260. Maximum relative errors in $\mathcal V$ were $1.34\times10^{-15}$ or smaller for the kick, $3.47\times10^{-14}$ for the limiting return, $1.67\times10^{-15}$ for the screen and $2.00\times10^{-15}$ for the mass comparison. A finite average reduced the largest error from 43.2% at $T=10$ to 0.128% at $T=250$ and 0.000246% at $T=6250$. These are noise-free simulations with inputs chosen to share a metric.

### Two exact ambiguities

* A physical wave-function factor $Z$ multiplying both the derivative terms measures $Z\chi$. In four dimensions $g\mapsto s^2 g$ and $Z\mapsto Z/s^2$ leave $Z\sqrt{-\det g}\,g^{-1}$ unchanged. A static reference then yields a volume ratio biased by $(Z_i/Z_0)^2$, with an 86.5% maximum discrepancy in the control. The cancellation of detector gain cannot cancel this physical coupling.
* For displacement measurements with unknown time-dependent gains, take a positive solution $u$ of $\frac{d}{dt}(X\dot u)+Ku=0$. Put $U=\operatorname{diag}u$, $\widetilde X=U^2 X$, $\widetilde K=UKU-\operatorname{diag}(u\odot Ku)$, $\widetilde Q=U^{-1}Q$, $\widetilde G=GU$. Substitution gives the transformed massless wave equation and exactly the same measured displacement $\widetilde G\widetilde Q=GQ$, including derivatives when the initial velocities are mapped accordingly. On a spring graph the new weight is $w_{ij}u_iu_j$. A scalar $u=1+bt$ for static $X$ already changes the volume inferred at fixed cone by $u^4$. Prescribing the physical velocity as well as displacement, or independently tracking the symmetry shift, gives more data. Known $u=1,\dot u=0$ on a full initial slice excludes this particular freedom by uniqueness. See also [Liimatainen and Oksanen's continuum inverse problem](https://arxiv.org/abs/2101.10740).

The nine-site control independently integrates two systems for all 18 basis displacement and velocity inputs. With $u_j=1+0.08t+0.35\sin(2t\sin(\pi/9))\cos(2\pi j/9)$, all 151 sampled times matched to $3\times10^{-12}$. The largest $u_j^4$ was 5.8233. This is a lattice test of signal ambiguity. A sitewise four-dimensional geometric interpretation of the varying edge weights would require a continuum or discretization argument.

## 6 · What the actual spin model supplies

Use the graph-diagonal spin interaction of [the collective wave derivation](COLLECTIVE_WAVE_SPACETIME.md). Let $X_i,Y_i,Z_i$ now denote spin components, $A_{ij}$ the commuting edge indicators and $d_g=6$ the degree on every graph sector. Write

$$
 \mathcal H=\Lambda G_{\rm geom}
 -(\kappa/S)\sum_{i<j} A_{ij}(X_i X_j+Y_i Y_j),\quad
 y_i=g_i Y_i/\sqrt S,\quad \mathcal J=\sum Z_i/\sqrt S .
$$

The geometry Hamiltonian commutes with $y_i$ even when it changes the graph. The spin brackets give

$$
 R_i=i[\mathcal J,y_i]=g_i X_i/S,\quad
 C_i=[y_i,[\mathcal H,y_i]]
 =g_i^2\kappa\sum_j A_{ij}(X_i/S)(X_j/S).
$$

In the fully $+X$ polarized product, $\langle C_i\rangle/\langle R_i\rangle^2=d_g\kappa$. With the state supported on $0\le S-X_j\le m<S$ at all relevant sites, $\ell=1-m/S$ gives the interval $[d_g\kappa\ell^2,d_g\kappa/\ell^2]$. The factors commute in the common spin and edge basis.

**Failure after evolution.** For spin one-half on the complete graph of seven sites, the symmetric-sector Hamiltonian is $\kappa J_z^2$ plus a constant, with $J_z=\sum Z_i$. In the initial polarized product, summing the independent spectator spins in the $Z$ basis gives $\langle X_i/S\rangle=\cos^6(\kappa t)$ and the pair moment $(1+\cos^5(2\kappa t))/2$. At $\kappa t=\pi/4$ these are $1/8$ and $1/2$. The ratio rises by **32**. Direct 128-dimensional evolution confirms it at three detector gains. This control shares the degree of the project graph but lacks its spatial continuum.

**State-independent coupling measurement.** At spin one-half, apply local half-turns about spin $Z$ to reverse the signs of selected neighbors' $X$. Choose orthogonal sign columns indexed by all possible neighbors. Average the conjugates of the operator $C_i^2$. Cross terms vanish, $(X_i/S)^2=I$, $A_{ij}^2=A_{ij}$ and $\sum_jA_{ij}=d_g I$. Hence

$$
 \overline{C_i^2}=g_i^4\kappa^2d_g I,\qquad
 R_i^2=g_i^2 I,\qquad
 d_g\kappa=\frac{\sqrt{d_g\langle\overline{C_i^2}\rangle}}
                  {\langle R_i^2\rangle} \quad(\kappa>0).
$$

It is essential to measure a second moment. Squaring each mean response would fail. The numerical example uses two different perfect matchings removed from the complete eight-site graph, an off-diagonal flag Hamiltonian, and eight Walsh patterns $(-1)^{p\cdot j}$ for three-bit labels. The whole 512-dimensional operator matched to $2.85\times10^{-14}$ at two gains. For higher spins one can independently average full rotations of the center and each neighbor. The mean of each normalized component vanishes and the rotation average of its square is $uI$, $u=(S+1)/(3S)$ by rotational symmetry and the Casimir. The first numerator observable picks up $u^2$ and the denominator $u$, so the ratio persists.

**Remaining physics.** This procedure recovers the microscopic coupling. Identifying it with the inverse susceptibility of a propagating mode uses the ordered large-spin limit, large gap to geometry excitations and long-wavelength cell limit in the collective-wave note. With $t=a t_{\rm micro}$, $q_i=a\phi_i$, $\pi_i=a^2\Pi_i$, the physical field's cell double commutator is $a^{-3}$ times the microscopic reading. Equation (7) uses the density after that cell normalization.

An independent assembly of the $12^3$ switch cell at $\kappa=1/4$ gives effective stiffness $\operatorname{diag}(0.250224884717,0.25,0.25)$ and $\chi=2/3$. Its acoustic squared speeds are $(0.375337327076,0.375,0.375)$. In the canonical scalar units of (7), this yields $N=0.391359106253$, $V=0.260906070835$ and $\mathcal V=0.102107966698$. This fixes a representative for the controlled acoustic model. It does not show that the spin-half phase, the chiral pair and the oscillator screen experience one physical metric.

The fixed degree and coupling provide a sharp consistency test. They cannot supply the divergence in (5) while the identification with the calibrated inverse susceptibility stays valid in a fixed regular frame. At least one of the hypotheses must fail on the way in. A useful experiment would compare the squared spin response to the long-time scalar return and a calibrated mass difference at successively smaller radii, keeping the dynamical state and reference units documented. No such experiment on a dynamically generated saddle has been supplied.

## 7 · Verification boundary

The [34 Lean results](UnifiedTheory/Audit/ScalarClockVolume.lean) cover the spin and scalar commutators, gain and calibration identities, sign cancellation, finite-spin interval, spectral filter algebra, edge reweighting, two-sided bounds, area and cutoff inequalities and the gap product. [Axiom report command](scripts/CheckScalarClockVolume.lean). The degree, angular integral, dimension argument, differentiable extension, operator domains and connection to physical rods remain written arguments. The [program](scripts/scalar_clock_volume.py) imports the existing chiral symbols, implements the finite matrices, quadratures and time evolution, and regenerates [the data](data/scalar_clock_volume.json). The calculations use supplied local frames. They do not simulate evolution through a change of topology.
