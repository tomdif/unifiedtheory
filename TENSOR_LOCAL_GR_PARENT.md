# A flat-shear test and a local positive parent for weak-field vacuum gravity

The polynomial spin energy has two distinct characteristic speeds on a
single flat background. An invertible field transformation or an extension
of the gauge symmetry preserving the reduced flow cannot remove the
splitting. It also gives an [explicit nonzero five-graviton amplitude](#an-independent-five-graviton-test)
in an Einstein-forbidden helicity channel. A different positive energy using the same six metric coordinates
gives exactly the ADM boundary Hamiltonian on a regular weak-field maximal
slice. Its rows are spatially local before constraint reduction. The
geometric constraints and the choice of spatial covariance in the
replacement are physical inputs.

The [fifth-order reconstruction](#which-fifth-order-terms-the-soft-spin-amplitude-selects)
uses the original spin amplitudes as data. The [continuum selection theorem](#selecting-the-entire-vacuum-action-from-a-frame-symmetry-and-one-spin-vertex)
states the additional frame symmetry under which the entire two-derivative
action follows. The [classical evolution theorem](#continuum-classical-propagation-from-a-local-canonical-spin-family)
gives an ordered spin and mesh limit on smooth vacuum developments.
The [signed-interval construction](#a-lorentzian-curvature-action-from-shared-interval-measurements)
derives the variational response using shared local distances, and
[three clock choices](#recovering-all-ten-equations-from-spatial-strains)
suffice to read all ten Einstein equations from spatial strains.
The [integer clock construction](#one-scalar-law-on-ten-clocks-of-the-same-lattice)
implements distinct clocks on one event lattice and selects their
common scalar equation using two bent slices of flat spacetime.
The [quantum spectrum test](#removing-extra-thermal-gravitons-from-the-centered-canonical-regulator)
fixes a spatial discretization error. The [Yang–Mills source calculation](#what-the-yangmills-construction-adds-to-the-gravity-test)
uses the published Wilson stress tensor to predict a curvature correlation
and reconstruct the linear response at timelike momenta.
The [dynamical soft-strain test](TENSOR_WAVE_VOLUME_LIMIT.md#the-soft-insertion-can-be-a-quantum-spin-coordinate)
recovers the geometric derivative of a hard bond from a joint quantum
energy and gives a load test for every component of a supplied static cubic.

## Wave speeds in the specified polynomial

Use the [positive squares and real rows](TENSOR_WAVE_INTERACTIONS.md#a-local-positive-energy-and-its-spin-realization)
with their stated Frobenius derivatives. Set $\lambda Q_0=t\,E_+$,
$E_+=\operatorname{diag}(1,-1,0)$, with zero background momenta and
$\varphi=0$. All derivatives, constraints and slow squares vanish on this
constant background. In particular its slow energy has zero first variation.
Use a patch with the background fixed at its boundary and read the spatial
principal symbol at nonzero wave vector $k\,dz$. This local test avoids any
homogeneous scalar solvability condition on a closed torus.

For $|t|<1$ the linear rows leave two canonical pairs. Transversality gives
$\delta Q_{i3}=0$, the scalar gives $\delta\varphi=0$, and the linear
momentum row gives
$[1-\lambda((Q_0)_{33}-(Q_0)_{ii})]\delta Y_{i3}=0$. The trace conditions
remove the remaining scalar pair. The two polarizations are $E_+$ and
$E_\times=e_1e_2^T+e_2e_1^T$, each of squared norm two. Normal corrections
to the constraint surface start at second order in the disturbance and
cannot change the Hessian since the background has zero first variation.

In this basis the inverse mass matrix and the spatial stiffness divided by
$k^2$ are diagonal. The following entries include the contributions from
*all* components of each squared row, including components orthogonal to
its incident polarization.

| Polarization | Inverse mass | Stiffness |
| --- | ---: | ---: |
| $+$ | $1$ | $1+2t^4/9$ |
| $\times$ | $(1-2t^2/3)^2$ | $1+4t^2/3+4t^4/3$ |

For a short direct check, write $S_{ij}=e_ie_j^T+e_je_i^T$ for $i\ne j$.
The order-$t$ strain correction is zero for both columns. For the plus
column the order-$t^2$ correction in the three derivative rows is
$(-S_{13}/3,S_{23}/3,0)$. For the cross column it is
$(-2S_{23}/3,-2S_{13}/3,2S_{12}/3)$. Squaring and dividing by two
gives the table. The double commutator in the kinetic square vanishes for
the plus column and acts by $4t^2$ on the cross column before its $-1/6$
coefficient. Products of the two entries in each row are the squared speeds.
Thus

$$
 c_+^2-c_\times^2=\frac{2t^4}{27}(3+16t^2-8t^4)>0
 \qquad (0<|t|<1).
$$

At $t=1/4$ the squared speeds are $1153/1152$ and $110561/110592$.
The split first occurs at the order of four background legs and two probe
legs, consistently with the successful four-point tests. A common change
of clock or coordinates preserves distinct characteristics. An invertible
regular change of canonical coordinates conjugates the linearized evolution.
Even if the precise map from shear to metric is changed, a single metric
cannot assign these two cones to its vacuum tensor waves. This is an
on-shell linear propagation test about an exact background, distinct from
the earlier energy comparison at matched initial data.
[Exact extraction and rotated controls](scripts/tensor_shear_characteristics.py) ·
[Lean proof of strict splitting](UnifiedTheory/Audit/KFTensorShearCone.lean)

For comparison, a constant frame change gives a precise common-cone
condition. In the metric $\gamma=e^h$, the orthonormal components of a
logarithmic variation are
$L_h v=e^{-h/2}(d\exp_h v)e^{-h/2}$. For diagonal $h$ this multiplies
component $ij$ by $\sinh((h_i-h_j)/2)/((h_i-h_j)/2)$, with diagonal value
one. The momentum transforms by its inverse transpose. For
$h=2tE_+$ the conversion factor of the cross polarization is
$f=\sinh(2t)/(2t)$ and the $z$ coordinate is proper distance. Transporting
the free quadratic wave Hamiltonian from the orthonormal frame gives
inverse mass $f^{-2}$ and stiffness $f^2$ for the cross wave. Both plus
coefficients are one. This argument assumes covariance under a constant
change of physical frame and only determines this background symbol.

## Which symmetry the original gauge slice determines

On a fixed regular finite spatial truncation use the mutually commuting
gauge coordinates $u=(\operatorname{tr}\Pi,\operatorname{div}Q)$, removing
any redundant zero rows. Complete them linearly to canonical pairs
$(u^a,p_a)$ and transverse variables $z$. The trace partner is
$-\varphi$ with the conjugate normalization of the model. At the vacuum
the scalar Laplacian and longitudinal vector operator are invertible for
the chosen flux boundary conditions. The implicit function theorem thus
writes the constraint surface locally as $u=0,\ p_a=f_a(z)$. Its
symplectic form is precisely the transverse form. The functions $f_a$
usually involve spatial elliptic inverses.

Define $W=u^a f_a(z)$ and let $T$ denote the time-one Hamiltonian flow of
$W$ on a sufficiently small neighborhood, with $\dot F=\{F,W\}$. Take
$C_a=T^*p_a$. On $u=0$ the transverse variables are stationary along
this flow and $\dot p_a=-f_a(z)$, so $C_a=p_a-f_a$. Canonicity gives
$\{C_a,C_b\}=0$ everywhere in the chart and $\{u^a,C_b\}=\delta^a_b$.
For any reduced Hamiltonian $E(z)$, $T^*E$ commutes with every $C_a$ and
has the original reduced dynamics. This explicitly constructs a first-class
extension of the spin slice. Applying it to the supplied energy preserves
the two different tensor speeds. It therefore cannot yield Einstein vacuum
propagation. Promotion of gauge-fixed rows to first-class constraints alone
leaves the physical Hamiltonian undetermined.
[Exact canonical example](scripts/tensor_shear_characteristics.py) ·
[Parametrized field theory as a continuum comparison](https://arxiv.org/abs/gr-qc/0607068)

## A local sum of squares to every order in weak strain

Work on a complete asymptotically flat maximal slice in a regular
log-transverse chart. Use compactly supported seed metric or falloff
making its own surface flux vanish, with $\psi-1=O(r^{-1})$. Set
$\kappa=16\pi G$, $\gamma=e^h$, $\operatorname{tr}h=0$,
$\partial_jh_{ij}=0$, and physical metric $q=\psi^4\gamma$.
With logarithmic momentum $p$ let $t=(d\exp_h)^{-1}p$ and
$S=\operatorname{tr}(\gamma t\gamma t)\ge0$. The physical momentum is
$\psi^{-4}t/\kappa$ in the chart's density convention. The local geometric
constraints are the momentum equation $\nabla^\gamma_jt^{ij}=0$ and
$-8\Delta_\gamma\psi+R_\gamma\psi-S\psi^{-7}=0$. There are five log-shape
pairs and one conformal pair. The momentum of the conformal factor
vanishes in maximal gauge. The scalar equation and the three momentum
equations pair with that gauge condition and $\operatorname{div}h=0$.
[Canonical metric and boundary energy](REDUCED_TENSOR_HAMILTONIAN.md#1-precise-input-and-expansion)

Multiply the scalar equation by $\psi^{-1}$ before evaluating the boundary
flux. Since $\det\gamma=1$ and $\psi^{-1}\to1$, integration by parts gives
exactly

$$
 \kappa E_{\rm ADM}
 =\int \big[\psi^{-8}S+8|\nabla\log\psi|_\gamma^2-R_\gamma\big]\,d^3x .
$$

In particular the derivative of the weight supplies a positive conformal
gradient term, and the curvature now has a constant coefficient.
For $D_{aij}=\partial_a h_{ij}$ set
$B=\gamma^{ij}\Gamma^k_{i\ell}\Gamma^\ell_{jk}$ and
$J(D)=D_{\ell ik}D_{ki\ell}$. The unit determinant identity
$R_\gamma=B+\partial_k(\gamma^{ij}\Gamma^k_{ij})$ removes a surface term.
Two flat integrations by parts give
$\int J(D)=\int|\operatorname{div}h|^2=0$ on the chosen gauge. Therefore
the following *local* density integrates to exactly the boundary energy:

$$
 \kappa {\cal E}_+
 =\|\psi^{-4}\gamma^{1/2}t\gamma^{1/2}\|_F^2+
 8\|\gamma^{-1/2}\partial\log\psi\|^2+
 D^T G(h)D,\qquad D^TG(h)D=-B+\tfrac12 J(D).
$$

Here $G(h)$ acts on the 15-dimensional space of three traceless symmetric
first derivatives. The cancellation at zero strain is pointwise on this
entire jet space: $G(0)=I/4$. It follows by expanding the linear
Christoffel symbols, $B(0,D)=-|D|^2/4+J(D)/2$.

There is a quantitative neighborhood of positivity. If
$r=\|h\|_{\rm op}$ then $\|d\exp_h\|_{F\to F}\le e^r$ and
$\|d\exp_h-I\|\le e^r-1$ by its power series. The flat Christoffel map
is a sum of three index permutations divided by two. With $C$ its value
at zero strain,

$$
 \|\Gamma\|\le\tfrac32 e^{2r}|D|,\qquad
 \|\Gamma-C\|\le\tfrac32(e^{2r}-1)|D| .
$$

Cauchy–Schwarz in the contraction for $B$, using
$\|\gamma^{-1}-I\|\le e^r-1$, gives
$|B(h,D)-B(0,D)|\le(9/4)(e^{5r}-1)|D|^2$. Consequently

$$
 \|h\|_{\rm op}\le\tfrac15\log(19/18)
 \quad\Longrightarrow\quad G(h)\succeq I/8 .
$$

This is a sufficient radius. Within it the smooth matrix square root
$G(h)^{1/2}$ makes the last term $\|G(h)^{1/2}D\|^2$. All three rows use
only the existing metric coordinates, momenta and first differences. The
scalar and momentum constraints are local through second and first
derivatives, respectively. Smooth cutoff extensions of the rows define
positive squares outside the chart if required for spin quantization.
Their exact Einstein interpretation is on the chart. Equality of the
reduced Hamiltonians as functions, together with equality of the canonical
symplectic form, gives equality of their Hamiltonian vector fields.
This proves the all-order classical statement on intervals of existence
in that regular chart. Local weak-field positivity has earlier variational
antecedents. [Brill and Deser](https://doi.org/10.1103/PhysRevLett.20.75)

Two controls test the full formula. On the flat shear the curvature Gram
computed from the exponential metric gives exactly the reciprocal of the
orthonormal inverse inertia on both transverse polarizations. On a slab
take $\gamma=\operatorname{diag}(e^{u(z)},e^{-u(z)},1)$ and
$t^{xy}=t^{yx}=s(z)$ as its only nonzero momentum. Then
$R_\gamma=-u'^2/2$, $S=2s^2$ and the vector equation holds identically.
The scalar solve $-8\psi''=2s^2\psi^{-7}+u'^2\psi/2$, $\psi=1$ at the
ends, supplies an independent comparison of the new three positive terms
with $-8[\psi']$ at the boundary.
[Metric Gram, curved slab and stiff dynamics](scripts/tensor_local_gr_parent.py)

## Propagation with finite constraint penalties

Fix a spatial mesh and boundary convention for which the four gauge
conditions and four geometric constraints form a regular second-class
system near the reference solution. At zero fields the scalar–trace
block is a Laplacian and the longitudinal vector block is the vector
elliptic operator. These ranks depend on the stencil. For example a
centered periodic difference has additional zero modes on an even mesh.
Use a regular discretization or prove the needed rank for the selected
carrier. In the following finite-dimensional estimate the rank is a
hypothesis.

Let $F$ be the local slow energy above and let $D$ be a sum of squared
real constraint rows with positive weights. Use the canonical chart
constructed above for the new geometric constraints. Its coordinates
$(z,y)$ split canonically into tangent and normal pairs. The constrained
surface becomes $y=0$. The function $D$ vanishes there with first
derivative zero, and $D_{yy}(z,0)$ is uniformly positive on each compact
regular subchart. This follows from the independent differentials of the
defining rows. Put $K_b=F+bD$.

For large $b$ the implicit function theorem applied to
$D_y+b^{-1}F_y=0$ gives a normal minimizer $y_b(z)=O(b^{-1})$ with the
same bound on its first $z$ derivative. Put $f_b(z)=K_b(z,y_b(z))$, and
$e=K_b(z,y)-f_b(z)$. In a uniform tube about the compact subchart,
$e$ is comparable to $b|y-y_b|^2$ and
$f_b=F(z,0)+O(b^{-1})$ in $C^1$. Taylor expansion at the minimizer gives

$$
 |\partial_z K_b(z,y)-\partial_z f_b(z)|
 \le C\big(|y-y_b|+b|y-y_b|^2\big).
$$

Indeed $D_{zy}(z,0)=0$, since $D_y(z,0)=0$ throughout the surface, and
$\partial_{zy}K_b(z,y_b)=O(1)$. Along the full motion $K_b$ is conserved.
Hence $\dot e=-df_b\,J_z\partial_z K_b$, and $df_b\,J_z df_b=0$.
The last inequality yields $|\dot e|\le C(e+\sqrt{e/b})\le C'(e+1/b)$.
If the packet center starts on the surface, $e(0)=O(b^{-1})$. Grönwall
gives $e=O_T(b^{-1})$ and $y=O_T(b^{-1})$. Comparing the tangent equation
with $\dot z=J_z\partial_z F(z,0)$ gives an $O_T(b^{-1})$ difference in
the tangent trajectories as well. These estimates hold until the reduced
solution leaves the compact chart and keep the full solution in its tube
on each smaller interval. Initial normal excitations with positive limiting
energy fall outside this statement.

For the finite-spin realization, replace each cutoff local row by its
Hermitian spin Weyl quantization in the six collective canonical pairs.
Square each real component and sum, with factor $b$ for the constraint
rows. The generator in microscopic time is $m\widehat K_b$. Its unitary
acts on the full symmetric spin blocks. At fixed mesh, $b$ and $T$ the
[spin and oscillator comparison](TENSOR_WAVE_INTERACTIONS.md#ordered-semiclassical-realization-of-the-full-bracket)
applies to these bounded stencil symbols. In the canonical Weyl product
of a real row with itself the first-order term is zero, so replacing the
row squares by the Weyl quantization of their scalar squares gives an
$O_b(m^{-2})$ bounded operator error in the oscillator theory.
The finite-time error in coherent observables relative to the classical
penalty flow is $O_{b,T,\rm mesh}(m^{-1}+m^2/R)$ on bounded prepared
centers. Taking $m\to\infty$, $R/m^2\to\infty$ and then $b\to\infty$
therefore yields the *interacting reduced classical lattice evolution*
from the unrestricted spin unitary on these states. The rows are local
before taking either limit. This estimate has mesh-dependent constants.
Convergence of the nonlinear time evolution under spatial refinement needs
its own stability estimate. A continuum energy or bracket identity alone
does not give one.

## How much spacetime symmetry has to be assumed

There is a shorter continuum route to the new local constraints than
postulating their mutual spacetime bracket. Suppose the following are
available before gauge fixing:

* A canonical positive spatial metric and density momentum, spatial
  coordinate invariance, and a shift generating their ordinary Lie derivatives.
* A position-dependent lapse multiplying a local scalar constraint, with
  no independent lapse derivatives or extra fields. The potential is a
  natural metric scalar of total derivative order at most two. The kinetic
  term is ultralocal, quadratic and even in the momenta, with constant
  invariant coefficients and no curvature–momentum terms.
* Asymptotic flatness, positive lapse tending to one, and a regular maximal
  development. Set the physical wave speed to one.

At a point choose Riemann normal coordinates. First derivatives of the
metric vanish there and the invariant part of its second jet is the
Riemann tensor. Its only metric scalar linear contraction is the scalar
curvature. A constant potential is excluded by the flat vacuum. The
two independent quadratic momentum contractions give the exact ansatz

$$
 H[N]=\int N\left[\frac{a}{\sqrt q}
  (\pi^{ij}\pi_{ij}-\eta\pi^2)-b_0\sqrt q\,R_q\right],
 \qquad D[\xi]=\int\pi^{ij}{\cal L}_\xi q_{ij}.
$$

The nonzero TT kinetic and gradient normalization sets $a b_0=1$. The
trace coefficient $\eta$ remains free. Work in the nondegenerate kinetic
case $\eta\ne1/3$. For $\eta=1/2$ this is already ADM. For the other
values consistency of *time evolution* supplies the next condition.
Set $\tau=\pi/\sqrt q$ and $W_i=N\partial_iM-M\partial_iN$. The
previous [bracket calculation](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#4-computing-the-constraint-bracket-fixes-the-gravity-coefficients)
gives, on the momentum surface,
$\{H[N],H[M]\}=2(1-2\eta)\int\sqrt q\,W^i\partial_i\tau$.
Take $N$ to be the evolution lapse and require the constraint to propagate
for all compact tests $M$. Integration by parts gives
$\nabla_i(N^2\nabla^i\tau)=0$. Multiply by $\tau$ and use the
asymptotically flat decay to obtain
$\int\sqrt q N^2|\nabla\tau|^2=0$. Thus $\pi=0$ everywhere.

The difference of this Hamiltonian from ADM is proportional to $\pi^2$.
Both its value and its full first variation vanish when $\pi=0$. Preservation
of $\pi=0$ then gives $\Delta_q N=R_q N$, the maximal lapse equation on
the vacuum scalar surface. The reduced vacuum equations are the ADM
equations in maximal slicing with the same boundary time. This is the
known asymptotically flat $\lambda$–$R$ result. It explains how one can
derive the reduced classical dynamics without assuming a first-class
arbitrary-lapse algebra at the outset. The argument uses a local lapse
constraint and spatial coordinate invariance. The original spin energy
has neither supplied as an exact microscopic symmetry, and its measured
polarization split obstructs their above common-cone consequence.
[Bellorín and Restuccia](https://arxiv.org/abs/1004.0055)

## What the microscopic cubic determines on the mass shell

There is an independent scattering derivation starting from the actual
spin strain. Continue the external null momenta to complex values. On the
branch with proportional dotted spinors, little-group rescaling and a
complex spatial rotation set all dotted spinors to $(1,0)$. Write the
undotted spinors as $(a_i,b_i)$ with $\sum_i a_i=\sum_i b_i=0$.
Then $\langle12\rangle=\langle23\rangle=\langle31\rangle=w$.
Let $u=(1,-i,0)/\sqrt2$, $\bar u=(1,i,0)/\sqrt2$, $z=(0,0,1)$.
The spatial momentum and temporal-gauge helicity vectors, up to an
irrelevant sign when squared into a graviton polarization, are

$$
 k_i=b_i u/\sqrt2+a_i z/2,\qquad
 e_i^+=u/a_i,\qquad
 e_i^-=a_i\bar u-\sqrt2 b_i z-(b_i^2/a_i)u .
$$

Each is transverse to its leg, and $(e_i^\pm)^2=0$ for the bilinear
spatial dot product. Use $e_i e_i^T$ as the normalized rank-two
polarization. With the common Fourier sign and coupling stripped, the
polarization of the cubic $D:K$ is the sum over permutations $(a,b,c)$ of

$$
 -(k_b\cdot e_a)(k_c\cdot e_a)(e_b\cdot e_c)^2
 +2(k_c\cdot e_a)(e_a\cdot e_b)(k_b\cdot e_c)(e_b\cdot e_c).
$$

Use $k_i\cdot e_j^+=0$, $k_i\cdot e_j^-=-\langle ij\rangle/\sqrt2$,
$e_i^-\cdot e_j^-=-\langle ij\rangle^2/(a_i a_j)$ and
$e_i^+\cdot e_j^-=a_j/a_i$. The sum is $w^2$ for precisely the three
assignments with two negative helicities and vanishes for all other
assignments on this branch. This is an identity in the free $a_i$ and
$w$. Restoring the external little-group weights gives, up to the common
phase convention,

$$
 {\cal M}_3(1^-,2^-,3^+)=
 \lambda\,\frac{\langle12\rangle^6}{\langle23\rangle^2\langle31\rangle^2}.
$$

Parity gives the conjugate branch. The result on this chart extends as a
rational identity to generic complex on-shell kinematics. The coupling here
is the classical canonically normalized cubic. For the original
unit-occupation spin fluctuations one must replace it by $\lambda/\sqrt m$.
[Symbolic contraction and direct tensor check](scripts/tensor_shear_characteristics.py)

This seed determines an entire tree S matrix under explicit hypotheses.
Assume four-dimensional Lorentz helicity covariance, just the two massless
graviton helicities in the exchanged channels, tree factorization on all
complex physical poles, and locality in the on-shell sense that a
pole-free contact ambiguity at four or more points is a polynomial in
spinor brackets. Restrict to the homogeneous two-derivative amplitude
at each multiplicity, after extracting its coupling. Given equality at
lower multiplicities, factorization makes every pole residue in the
difference from the Einstein amplitude zero. The remaining contact
polynomial must supply helicity weight $+4$ or $-4$ independently on
each leg. Hence each leg occurs at least four times among its spinors.
Each angle or square bracket uses two spinors and has momentum degree
one, so every nonzero such polynomial has degree at least $2n$. For
$n\ge4$ this exceeds two. The difference vanishes, and induction from
the verified cubic fixes all the leading tree amplitudes. The hypotheses
exclude higher-derivative contact interactions and unphysical poles.
This derivation does not assume an ADM action. Establishing its Lorentz
and pole hypotheses for the microscopic interacting dynamics remains a
separate question. The flat-shear test gives a direct obstruction to a
universal tensor cone in the specified polynomial completion.
[Gravity tree recursion](https://arxiv.org/abs/hep-th/0502146) ·
[Locality, gauge invariance and minimal power counting](https://doi.org/10.1103/PhysRevLett.120.231602)

## Tree kernels of the positive replacement at fixed quantum normalization

The replacement also admits a single finite-spin family whose *leading
connected perturbative coefficient at each multiplicity* has a controlled
Einstein limit. Here the coupling $g$ belongs to the occupation-normalized
fields. This is a different choice from keeping the classical $\lambda$
fixed while taking $m\to\infty$ in the original spin normalization.
The following statement concerns amputated tree kernels at generic
momenta. It does not assert existence of a nonperturbative S matrix.

1. **One local family for all Taylor orders.** Set $h=2gQ$, $p=gY$,
   $\psi=\exp(g\varphi/2)$ and $\kappa=2g^2$ in the classical parent.
   Thus the physical TT one-form is $Y:dQ$. Extend the six coordinates by
   the trace momentum as above. Normalize each constraint row to have a
   finite nonzero linearization in occupation variables. On a fixed mesh
   each slow or penalty row has the form $g^{-1}r(gV)$, with $r(0)=0$
   and $V$ the stencil quadratures. Constant factors can be included in
   $r$. For example the conformal slow row is
   $\gamma^{-1/2}\partial\varphi$ with the normalizations above. Extend
   $r$ smoothly with compact support and unchanged Taylor series near zero.
   Use the actual unscaled collective quadratures $V_R$ and define the
   Hermitian row by $g^{-1}\int\widehat r(k)e^{igk\cdot V_R}\,dk$, using
   the derivative at $g=0$ for its continuous value. Squaring all rows
   gives a positive Hamiltonian on each finite spin space. A row's
   coefficient of $g^j$ is a symmetric word polynomial of degree $j+1$.
   The coefficient of $g^j$ in the energy therefore consists of words
   of length $j+2$ before any canonical contractions.

2. **Fixed-order unitary perturbation theory survives the spin limit.**
   At zero coupling the generator changes occupation by at most two
   and its block on occupation $n$ is $O_{b,\rm box}(n+2)$. It propagates
   all fixed occupation moments uniformly in $R$ for finite times by
   the [weighted commutator estimate](TENSOR_WAVE_INTERACTIONS.md#keeping-the-coupling-of-individual-quanta-fixed).
   At any fixed Taylor order the differentiated unitary consists of a
   finite sum of time-ordered terms with finitely many polynomial
   insertions. Replacing a word of length $d$ by its canonical oscillator
   word costs $O_d((n+d)^{d/2+1}/R)$ on occupation $n$. Telescoping
   over every insertion and free propagator therefore gives convergence
   of each finite-time matrix element on number-Schwartz packets with
   error $O_{j,b,T,\rm box,v}(1/R)$. The argument includes external field
   insertions and their connected combinations. At order $g^{n-2}$, a
   connected $n$-leg oscillator contraction is a tree: the number of
   loops adds $2L$ to $\sum_v(d_v-2)=n-2+2L$. An ordering contraction
   already uses two legs and cannot alter this leading coefficient.
   A free homogeneous mode in a box may be given an infrared oscillator
   regulator for the Gaussian reference. The coefficient stated here
   has no internal homogeneous line.

3. **No large-penalty contribution is hidden at higher valence.**
   At fixed nonzero transfers, use the canonical chart straightening
   the constraint graph, with tangent coordinates $z$ and normal pairs
   $y$. Its Taylor coefficients need only the inverses of the regular
   linear constraint symbols. Then $D_y(z,0)=0$, $D(z,0)=0$ exactly.
   The slow quadratic Hamiltonian splits at flat space. At normal
   frequency $\omega$ the inverse of the free normal equation
   $bD_{yy}(0,0)+A(\omega)$ costs $O(b^{-1})$. Eliminate $y$ recursively
   in the classical tree equations. Every term in the nonlinear fast
   *normal* force has a factor $y$ besides its coefficient $b$.
   Inductively each normal response is $O(b^{-1})$: the lower-order
   fast forces are at most $O(1)$ and the slow forces are bounded.
   In the tangent equation the fast force is $bO(y^2)=O(b^{-1})$.
   Equivalently, substituting in the phase-space action yields the
   action with $y=0$ plus $O_n(b^{-1})$ at every fixed coefficient.
   The canonical change of variables preserves the phase-space action up
   to an endpoint term. Its linear action on the external TT variables is
   the identity. Higher composite external insertions have no external
   one-particle pole at generic momenta and disappear on amputation.
   Thus the fixed-frequency tree kernels tend to those of the reduced
   spatially discrete Hamiltonian. This is a coefficientwise frequency
   argument, independent of a uniform-in-time scattering estimate.

4. **Spatial refinement at tree level.** Use consistent local differences
   in the rows, including the metric divergence and the second-derivative
   curvature. In an odd periodic regulator, centered differences have
   nonzero linear constraint rank at each nonzero momentum. One can use
   the nonzero Fourier rows for the algebraic reduction, with the flat
   homogeneous data fixed. In the full local squared-row expansion any
   term from a homogeneous nonlinear row carries zero spatial momentum
   through one side of that square. Cutting there splits a tree into two
   nonempty subsets of external legs. The same is true of a homogeneous
   internal line. Thus neither occurs for external configurations for
   which all proper nonempty spatial subset sums are nonzero. This
   observation concerns perturbative kernels. A periodic nonlinear scalar
   equation with positive total energy still needs a background equation
   for an actual solution. Equivalently use the infinite-lattice Fourier
   symbols at generic transfers and the decaying continuum Green symbols.
   At fixed $n$ each internal tree momentum is a sum of external momenta,
   so there are finitely many symbol evaluations and no loop-momentum
   integration. Taylor coefficients of the elliptic graph follow by
   finite recursion in the same sums. Local difference symbols converge to
   derivatives, and inverses converge wherever the limiting symbols are
   nonsingular. Choose momenta away from intermediate mass shells before
   taking residues or limits at poles. Box momenta can approach these
   values, using external frequency variables before the final mass-shell
   restriction. Consequently the reduced lattice tree kernels converge
   at each such configuration to the continuum reduced tree kernels.

The continuum Hamiltonian proved above agrees with ADM as a function of
the same canonical TT variables on the whole regular chart. Its Taylor
series yields the Einstein tree kernels at every fixed valence. In the
ordered perturbative sense of steps 1–4 this gives the all-multiplicity
result for the *new* local positive spin realization, with nonzero
coefficient $g^{n-2}$. The limits establish neither bounds uniform in
valence nor convergence at a fixed nonzero coupling after summing quantum
corrections. The geometric rows are still supplied in this construction.

## An independent five-graviton test

The first scattering test beyond the earlier quartic distinguishes the
two Hamiltonians on the flat vacuum. Label five external plane waves by
commuting variables $\epsilon_i$ with $\epsilon_i^2=0$. A field coefficient
on a subset carries the sum of its spacetime momenta. Products are sums
over disjoint subset partitions, so every indicated coefficient below
includes every permutation of its labels. Set the unit coupling to one.

Solve the transverse evolution equation through order two. For two waves
with summed frequency $\omega$ and spatial momentum $k$, the response is
$Q_{ij}=-(|k|^2-\omega^2)^{-1}\operatorname{TT}_k\,\delta H_3/\delta Q$,
with $P_{ij}=-i\omega Q_{ij}$. The subscripts here are wave labels.
Both Hamiltonians have the same cubic. For each Hamiltonian separately,
solve its scalar and longitudinal constraints on every proper subset,
using its own local rows. For the geometric energy the exact exponential,
logarithm and inverse differential reduce to finite series in the nilpotent
variables. For the original energy the fifth-order term involving the
spatial row $M$ is $K:M$. It can be evaluated by polarizing the quadratic
form $-8B_4(D)-|K(D)|^2/2$ on $D$ and $K(D)$.

Evaluate the coefficient of $\epsilon_1\cdots\epsilon_5$ in the reduced
phase-space action on this second-order transverse solution. A missing
third-order correction to that solution changes the action first at
degree six, because the stationary equations already hold through degree
two. The Berry term is at most fourth order here. Hence the negative
fifth-order energy coefficient includes both contact and exchange trees.
At fourth order the analogous check retains the Berry term and reproduces
the Einstein amplitude, including its complex phase relative to the other
Hamiltonian.

For an exact all-outgoing, all-positive-helicity example, take the five
null vectors $(E,x,y,z)=(-6,0,0,-6),(-6,0,0,6),(3,3,0,0),(4,0,4,0),
(5,-3,-4,0)$ and send each to $(5E+3x,3E+5x,4y,4z)$. This is a common
rational boost and rescaling. With the *transformed* components define
$d=(k_x-i k_y)/(E+k_z)$ and use
$v=(1,-i,-d)-d\,k/E$, $e=vv^T$ on each leg. These are nonzero transverse
helicity tensors with rational real and imaginary components. Their
normalization is held fixed between the two models. The original
polynomial gives

$$
 {\cal M}_{5,\mathrm{old}}(+,+,+,+,+)
 =\frac{1866142502766602720009216}{348985450338987109375}
   \left(1+\frac{24}{7}i\right).
$$

Einstein's tree amplitude is zero in this channel. Direct arithmetic in
two finite fields gives residues $444\bmod1009$ with $i\mapsto469$ and
$599\bmod1013$ with $i\mapsto45$ for the old polynomial. All required
divisors are invertible. Either residue independently certifies that the
Gaussian rational number is nonzero. The geometric replacement gives zero
exactly in $\mathbb Q(i)$ and in both finite-field computations. No invertible change of field variables preserving
the asymptotic particle states can turn the original on-shell result into
the Einstein value.

As a separate test, compare to the five-point Kawai–Lewellen–Tye relation
in two boosted frames using standard helicity normalization and unit
coupling. For the first frame the magnitudes are

| Outgoing helicities | Original polynomial | Local geometric energy | Independent Einstein value |
| --- | ---: | ---: | ---: |
| $--+++$ | 247.352737 | 243 | 243 |
| $+-+-+$ | 2.865333 | 3 | 3 |
| $-++++$ | 0.106002 | below $2\times10^{-14}$ | 0 |
| $+++++$ | 20.668149 | below $4\times10^{-14}$ | 0 |

The maximum absolute complex-amplitude error for the geometric energy
over the eight frame and helicity combinations was below $2\times10^{-12}$.
The comparison uses identical external momenta and polarizations for each
entry. Evaluating the difference of the two fifth-order energies on the
linear external waves alone also gives the entire amplitude shift in all
eight cases. Their common lower-order exchange contributions cancel in
this difference. The nonzero exact example above uses different external data.
[Five-graviton calculation](scripts/tensor_five_graviton.py) ·
[Independent tree-amplitude formulas](https://arxiv.org/abs/hep-th/9811140)

## A quantum contribution invisible to the tree amplitudes

The real squared constraints of the local replacement give a specific
test at the next order. Keep the flat background $h=\operatorname{diag}
(2t,-2t,0)$ fixed. For one real spatial Fourier harmonic along $z$ the
two vector gauge coordinates have entries proportional to $k\,\delta h_{i3}$,
$i=1,2$. Their momentum rows are proportional to
$k\,\delta t^{i3}$, where $t^{ij}=(d\exp_h)^{-1}p$ in the conformal
notation. Normalize the two row weights so the flat normal frequency is
$bk^2$. The divided differences of the matrix exponential give

$$
 d_1=\frac{2t}{e^{2t}-1},\qquad d_2=\frac{-2t}{e^{-2t}-1},\qquad
 H_{\rm vec}=\frac{bk^2}{2}\sum_{i=1,2}(x_i^2+d_i^2p_i^2).
$$

Here $x_i,p_i$ are unit canonical oscillators. In this direction the two
other normal pairs involve the diagonal $33$ component, its conjugate
and the conformal pair. The linearized curvature is
$\partial_z^2\delta h_{33}$ and $(d\exp_h)^{-1}$ acts as one on the $33$
entry. Their fast quadratic form is independent of $t$. Subtracting the
vacuum at $t=0$ therefore leaves, on this harmonic, the exact leading
normal zero-point shift

$$
 \Delta E_{\rm vac}=bk^2(t\coth t-1)
 =bk^2(t^2/3-t^4/45+O(t^6)).
$$

This depends on the background even after subtracting a constant. It
concerns one specified momentum sector and choice of row weights. Summing
all regulated modes, renormalizing and proving quantum Ward identities
requires more information. At $t=1/4$ the two-mode shift is about
$0.02075\,bk^2$. The executable also evaluates it on entire finite spin
blocks and tests the commutator term in a complex row. [Quantum normal-mode check](scripts/tensor_local_gr_parent.py)

There is an exact cancellation mechanism for the *linearized* constraint
system. Replacing a pair of real squares by
$(x+i d p)^\dagger(x+i d p)/2$ supplies the compensating
$i d[x,p]/2=-d/2$. For independent linear real constraints
$C_\mu$ with nonsingular commutator matrix $[C_\mu,C_\nu]=i\Omega_{\mu\nu}$,
one can do this for all pairs without choosing an oscillator polarization
in advance. Introduce Hermitian Clifford matrices with
$\{\Gamma_\mu,\Gamma_\nu\}=2\delta_{\mu\nu}$. The positive operator
$b(\sum_\mu\Gamma_\mu C_\mu)^2/2$ has vanishing normal ground energy
for every such $\Omega$. Indeed an orthogonal change of row basis
puts $\Omega$ into canonical two-by-two skew blocks with strengths
$\nu_j>0$. In the regular oscillator representation the square is then

$$
 \frac b2\sum_j\nu_j
 (2n_j+1+i\Gamma'_{2j-1}\Gamma'_{2j}).
$$

The Clifford factors commute across pairs and have eigenvalues $\pm1$.
Choosing their common $-1$ eigenspace and $n_j=0$ cancels all zero-point
terms. The normal gap is $b\min_j\nu_j$. This construction introduces
a Clifford module. The [nonlinear quantum analysis](TENSOR_NONLINEAR_QUANTUM_BAND.md)
proves an exact fixed-mesh kernel for regularized weak-field rows, gives
a spatial spin encoding, and computes a residual shear-dependent term in
the compressed slow motion. It also derives a positive energy in physical
harmonic coordinates and identifies a finite-shear failure of the
log-transverse coordinate condition.
In inverse-metric coordinates the new energy and constraints are
algebraic. A [quartic positive spin construction](TENSOR_NONLINEAR_QUANTUM_BAND.md#a-finite-quartic-spin-polynomial-for-all-classical-orders)
then generates their complete weak-field classical expansion with auxiliary
pairs. A [separate fixed-mesh quantum realization](TENSOR_NONLINEAR_QUANTUM_BAND.md#recovering-the-entire-regulated-weyl-hamiltonian-with-auxiliary-number-states)
uses number-state auxiliaries and a programmed geometric solve for the
chosen Weyl ordering.

## Which fifth-order terms the soft spin amplitude selects

Keep the original Hamiltonian and its constraints through reduced order
four. Use unit coupling to display homogeneous terms. On the external
TT data write $D=\partial Q, T=P:P, V=D:D, N=(-\Delta)^{-1}$,
$u=N(T+V)/8$ and $s=N(V-3T)/8$. Denote the common quadratic
longitudinal momentum response by $Y_2$; it has no TT component and
obeys $\partial_j(Y_2)_{ij}=P:D_i-\partial_j[Q,P]_{ij}$. Let $K(D)$
and $M(D)$ be the strain corrections in the
[original square](TENSOR_WAVE_INTERACTIONS.md#a-local-positive-energy-and-its-spin-realization).
For the conformal metric $e^{2Q}$ use the homogeneous components
$B_j,R_j$ of the Christoffel bulk and scalar curvature, respectively.
The required change in the integrated fifth-order energy in this chart is

$$
\begin{aligned}
\Delta H_5=\int\big[&
 -B_5/2-K:M-\tfrac13 Y_2:[Q,[Q,P]]
 -sR_3-\tfrac12u\,D:K\\
 &+16 Q^{ij}\partial_i u\,\partial_j s
 -8 Q^{ij}\partial_i u\,\partial_j u\big].
\end{aligned}
$$

**Derivation.** In the conformal metric the mixed momentum entering the
translation generator is
$e^Q([\mathrm{ad}_Q/\sinh(\mathrm{ad}_Q)]Y)e^{-Q}
=Y+[Q,Y]+[Q,[Q,Y]]/3+\cdots$. Here the bracket is a matrix
commutator and the ratio has its continuous value at zero. Thus the
difference of the two third-order longitudinal momenta is the negative
longitudinal projection of $[Q,[Q,P]]/3$. Pairing it with $Y_2$
removes the projector. Write $S_3=2P:Y_2$. In the geometrical scalar
solution $\psi-1=u+u_3+\cdots$ one has
$8u_3=N[S_3-R_3-16\partial_i(Q^{ij}\partial_j u)]$.
In the original scalar row $\varphi_2=2u, \varphi_3=NS_3/4$.
The geometrical energy contributes
$(V-3T)u_3-4u S_3-8Q^{ij}\partial_i u\partial_j u$ in its scalar
part, after using $8\int\nabla u\nabla u_3=\int(T+V)u_3$.
The original contributes
$(V-7T)\varphi_3/4+\varphi_2(D:K-7S_3)/4$.
Self-adjointness of $N$ cancels every $S_3$ term in the difference.
The bulk and longitudinal pieces then give the displayed expression.
This derivation applies on arbitrary reduced TT inputs in the regular
chart. The equality of the two lower-order Hamiltonians makes its value
on the five linear external waves the entire change in the tree kernel.

**Independent selection by long-wavelength waves.** Allow independent
coefficients for these 15 shapes. Write $A_j=(-2Q)^j/j!$, $C_j$
for the order-$j$ Christoffel symbol of $e^{2Q}$, and
$B_A(C,E)=A^{ij}C^k{}_{i\ell}E^\ell{}_{jk}$. In the row order below
the first six entries $ijk$ stand for $B_{A_i}(C_j,C_k)$.

| Shapes | Coefficients of one representative of the repair |
| --- | --- |
| $014,023,113,122,212,311$ | $-1,-1,-1,-1/2,-1,-1/2$ |
| $K:M,\quad Y_2:[Q,[Q,P]]$ | $-1,-1/3$ |
| $(NT)R_3,\ (NV)R_3,\ (NT)D:K,\ (NV)D:K$ | $3/8,-1/8,-1/16,-1/16$ |
| $Q\nabla NT\nabla NT,\ Q\nabla NT\nabla NV,\ Q\nabla NV\nabla NV$ | $-7/8,-3/4,1/8$ |

One can determine this physical combination using just the finite
single-soft limit. Choose hard external helicities for which the entire
four-graviton amplitude vanishes and soft paths for which all five helicities
contain at most one minus sign. The four-point function and its tangent
derivatives in these helicities vanish. The leading and subleading
Einstein soft identities require the pole and the constant soft term to
vanish. This is an imposed long-wavelength response. The original spin
amplitude supplies the inhomogeneous side of the equations.
[Soft-graviton identities](https://arxiv.org/abs/1404.4091)

For each of three rational complex momentum configurations, scale one
null ray by $t$ and solve for two hard undotted spinors to preserve
momentum. Keep the soft transverse polarization finite. Compute
$t\mathcal M_{\rm old}(t)$ directly in the original spin expansion. In a hard–soft pair cancel the prefactor $t$ against the exact
propagator denominator $2t(k_s\cdot k_i-E_sE_i)$. A fourth-order
longitudinal correction only meets a transverse external field, so
no inverse at the unused hard four-leg transfer is needed. For
$p=1009$, lift $i^2=-1$ to integers modulo $p^2$. The difference
of the regular expression at $t=p$ and $t=0$, divided by $p$
modulo $p$, is its exact derivative in this field. All needed
denominators are units after the indicated cancellation. These
derivatives measure the finite part of the original amplitude, before
adding any candidate repair.

The 18 soft tests have **rank 14** modulo 1009. This proves rank at
least 14 over Gaussian rationals on the lifted kinematics. The exact
upper bound follows from a pointwise identity for traceless symmetric
three-dimensional strain and tracefree symmetric jets,
$2B_I(C_2,C_3)+B_{A_1}(C_2,C_2)=0$. To verify it diagonalize the
strain and use homogeneity to set its eigenvalues to $(1,x,-1-x)$.
Both sides have degree at most three in $x$. The arbitrary jet has
15 independent components and the expression is quadratic in them.
Evaluating the 15 basis vectors and their 105 distinct pair sums at
$x=0,1,2,3$ exhausts the coefficients. All 480 integer evaluations
give zero. Rotational covariance and continuity cover the excluded
diagonalization charts. Thus the undetermined direction is identically
zero as a local density. The analytic energy expansion gives a solution
in characteristic zero, and the minor and identity prove uniqueness of
its physical combination in this ansatz. Additional finite-frequency
null channels and three nonvanishing-helicity field comparisons test
the signs. [Exact soft selection and interpolation](scripts/tensor_quintic_selection.py)

**Realization on the same six letters.** Add $\partial_j[Q,[Q,Y]]_{ij}/3$
to the left side of the original vector constraint. Add
$-R_3/4-2\partial_i(Q^{ij}\partial_j\varphi)$ to the right side of
its scalar equation written as $-\Delta\varphi=\cdots$. Write
$R_3=B_3+\partial_k V_3^k$, and set $J_5=-B_5/2-K:M$. Add to
the original real spatial row the term

$$
 L_i=\tfrac12\partial_{D_i}J_5
     -\tfrac18\varphi\,\partial_{D_i}(B_3+D:K)
     +\tfrac14(\partial_k\varphi)\partial_{D_i}V_3^k .
$$

The first two differentiated polynomials are quadratic in $D$, and
$V_3^k$ is linear in $D$. Euler's identity and integration by parts
give $\int D:L=\int[J_5-\varphi(B_3+\partial V_3+D:K)/4]$.
The scalar-row change enters the original slow energy with the weight
$N(V-7T)/4$. Substitution reproduces every term of $\Delta H_5$.
The auxiliary scalar and its derivative start at order two on the
reduced slice. Hence these local changes preserve the lower vertices and
positivity of the full sums of squares. The selection is conditional
on the 15 candidate shapes and the soft identities. It does not fix
arbitrary higher terms in the original six-letter spin Hamiltonian.

## Selecting the entire vacuum action from a frame symmetry and one spin vertex

There is a continuum selection argument which does not start by writing
the Einstein constraints, postulating their algebra, or computing the
fifth-order Einstein vertex. Its hypotheses concern what the microscopic
system makes into a spacetime field.

1. At two derivatives the only gravitational field in a local action is
   a Lorentzian symmetric spacetime metric $g_{\mu\nu}$. A constant flat
   vacuum exists. The parity-even density depends on the metric and its
   first derivatives, quadratically and homogeneously in those derivatives.
   There is no independent clock covector, background metric, reference
   density, or other fixed tensor in the density. This is a restriction
   on the leading derivative sector.
2. The density, including its dependence on the metric away from the
   vacuum, transforms as a weight-one density under constant Lorentz
   frame transformations and constant spatial dilations
   $\operatorname{diag}(1,e^s,e^s,e^s)$. These act on every coordinate
   index, including the derivative index. On-shell Lorentz covariance
   of a measured free wave is a weaker condition.
3. At the flat vacuum the four velocities $\dot g_{0\mu}$ are null
   directions of the velocity Hessian. The tensor kinetic term is nonzero.
   The forbidden chiral three-wave amplitude is the one already derived
   from the microscopic cubic above.

**From these assumptions the two-derivative vacuum action is the
Einstein–Hilbert action up to normalization and a boundary term.** In
particular nonlinear coordinate invariance of the resulting equations
follows without imposing arbitrary coordinate transformations as a
symmetry of the starting density.

To prove the frame statement, let $E_{\mu\nu}$ denote elementary real
four-by-four matrices, let $D=\sum_i E_{ii}$ with spatial $i$, and take
boosts $K_i=E_{0i}+E_{i0}$. The commutators $[D,K_i]=E_{i0}-E_{0i}$
separate all six mixed elementary matrices. Their commutators produce
the spatial off-diagonals and $E_{ii}-E_{00}$. These generate all
traceless matrices, and $\operatorname{tr}D=3$ supplies the missing
trace generator. Thus the specified symmetry gives the full connected
affine frame group $GL^+(4)$ on the jets. This algebraic use of boosts
relates spatial and temporal metric responses.

For any metric value choose a constant matrix $E$ with $g=E^T\eta E$.
At that point covariance determines the density from its value at $\eta$,
with the metric derivative pulled back on each of its three indices
and the volume factor $|\det E|$. Different choices of $E$ are related
by a Lorentz transformation. Consequently no independent functions of
the metric multiply the different Taylor orders. At $\eta$, pair all
six indices of the two copies of $Q_{\alpha\mu\nu}=\partial_\alpha
g_{\mu\nu}$ with the metric, using symmetry of the last pair. There are
two pairings with no internal traces and three pairings of trace vectors.
Double epsilon contractions reduce to metric pairings. Writing
$Q_\alpha=g^{\mu\nu}Q_{\alpha\mu\nu}$ and
$T_\nu=g^{\alpha\mu}Q_{\alpha\mu\nu}$, the resulting five scalars are

$$
 I_1=Q_{\alpha\mu\nu}Q^{\alpha\mu\nu},\quad
 I_2=Q_{\alpha\mu\nu}Q^{\mu\alpha\nu},\quad
 I_3=Q_\mu Q^\mu,\quad I_4=T_\mu T^\mu,\quad I_5=Q_\mu T^\mu .
$$

Thus the full density is $\sqrt{-g}\sum c_j I_j$ with constant
coefficients. A derivative-free density would be a constant times
$\sqrt{-g}$, excluded here by the flat vacuum field equation. These are
the five quadratic nonmetricity contractions in an affine chart with
vanishing reference connection. [Beltrán Jiménez, Heisenberg and Koivisto](https://arxiv.org/abs/1710.03116)

At $\eta=\operatorname{diag}(-1,1,1,1)$ keep only time derivatives
and write $A=\dot g_{00}$, $B_i=\dot g_{0i}$ and $S=\sum_i\dot g_{ii}$.
The coefficients of $|B|^2,A^2,AS$ are

$$
 2c_1+c_2+c_4,\qquad -c_1-c_2-c_3-c_4-c_5,\qquad 2c_3+c_5 .
$$

They must all vanish. This leaves a normalization and an admixture of
$I_2-I_4$. Indeed its integrated quadratic part is a boundary term by
two integrations by parts. The two contractions even coincide
pointwise on every jet of the form $Q_{\alpha\mu\nu}=k_\alpha h_{\mu\nu}$,
so a velocity Hessian cannot measure this admixture.

The chiral cubic does measure it. On the complex three-particle branch
choose $(a_i,b_i)=(1,0),(1,1),(-2,-1)$. In contravariant components
use the following null wave covectors after raising their index, and
the indicated all-minus polarization vectors:

$$
 k_i^\mu=(a_i,b_i,-i b_i,a_i)/2,\qquad
 e_i^\mu=(0,a_i-b_i^2/a_i,\ i(a_i+b_i^2/a_i),-2b_i).
$$

They obey $\sum k_i=0$ and $e_i^2=e_i\cdot k_i=k_i^2=0$. The microscopic
cubic gives zero in this channel. To evaluate the five candidate densities,
take $h_i=e_i e_i^T$ with metric indices lowered as required, and sum the
coefficient trilinear in the three external waves. The linearized volume
factor has zero trace. In each contraction of two differentiated fields
replace one inverse-metric pairing $u\cdot v$ by
$-(u\cdot e_a)(e_a\cdot v)$ from the third wave. The minus cancels the
two Fourier factors $i$. Summing the three choices and six label
permutations gives exactly

$$
 (\mathcal V_{I_1},\mathcal V_{I_2},\mathcal V_{I_3},
   \mathcal V_{I_4},\mathcal V_{I_5})=(-12,-6,0,0,0).
$$

A quadratic field redefinition between linear and logarithmic strain
adds a free field-equation term and a boundary term to this on-shell
test once the Hessian conditions hold. The four linear equations now
have rank four. Fixing $c_1=-1/4$ selects

$$
 (c_1,c_2,c_3,c_4,c_5)=(-1/4,\ 1/2,\ 1/4,\ 0,\ -1/2).
$$

To identify the equations, substitute the Levi-Civita Christoffel
symbol directly. Its contracted bulk
$g^{\mu\nu}(\Gamma^\alpha_{\mu\beta}\Gamma^\beta_{\nu\alpha}
-\Gamma^\alpha_{\mu\nu}\Gamma^\beta_{\alpha\beta})$
is precisely $\sum c_j I_j$. The two contractions separately give
$-I_1/4+I_2/2$ and $I_5/2-I_3/4$. Restoring the derivative terms gives

$$
 \sqrt{-g}R=\sqrt{-g}\sum c_j I_j+
    \partial_\mu[\sqrt{-g}(T^\mu-Q^\mu)] .
$$

Compactly supported metric variations therefore give $G_{\mu\nu}=0$.
The free tensor normalization and the measured nonzero cubic fix the
relative field/coupling convention; an overall vacuum action factor
does not affect these classical equations. The derivation selects the
full metric dependence at two derivatives. The same symmetry permits
higher-derivative curvature interactions. [Exact chiral contraction and coefficient solve](scripts/tensor_affine_bootstrap.py) · [Lean certificate for the contractions and linear selection](UnifiedTheory/Audit/KFTensorAffineSelection.lean)

For a single abelian gauge field with local dependence on its field
strength $F$ and the same metric, the same derivative and parity
conditions leave only $\sqrt{-g}F_{\mu\nu}F^{\mu\nu}$ up to normalization.
A term with one $F$ and one $\partial g$ has five indices and cannot be
contracted. Two $F$'s have one parity-even contraction. Similarly a
shift-symmetric, reflection-symmetric scalar admits just its ordinary
metric kinetic term at this order. These specified test fields then share
the Einstein characteristic cone and their metric variation gives the
usual stress-energy coupling. The matter symmetries and the absence of
other microscopic backgrounds are additional hypotheses.

The [onsite spin representation](AFFINE_SPIN_METRIC.md) implements
changes of the three-dimensional metric frame kinematically. It does
not prove covariance of a spacetime *density* under boosts and spatial
dilations. In fact the two wave speeds of the original polynomial on a
flat shear disprove that combination of hypotheses for that Hamiltonian
under the stated metric identification. This identifies an independent
selection principle and a specific microscopic obligation.

### An exactly flat real test for the last coefficient

The coefficient of $I_2-I_4$ can also be selected without complex
momenta. On a spatial torus of period $2\pi$, leave time unchanged
and pull back the flat metric by

$$
 X=x+a\sin x,\qquad Y=y,\qquad Z=z+b\sin y-c\sin(x+y),\qquad |a|<1 .
$$

This is a nonsingular periodic relabeling. Put $w=1+a\cos x$. In the
instantaneous orthonormal frame let $H^k{}_{ij}$ be the coordinate-map
Hessian with its two lower indices multiplied by the inverse Jacobian.
Its only potentially nonzero components are
$H^1{}_{11}=w'/w^2$, $H^3{}_{11}=r=c\sin(x+y)/w^2$,
$H^3{}_{12}=H^3{}_{21}=s=c\sin(x+y)/w$ and
$H^3{}_{22}=v=-b\sin y+c\sin(x+y)$. The metric jet is then
$Q_{ijk}=H^k{}_{ij}+H^j{}_{ik}$. Direct contraction gives
$I_2-I_4=2(s^2-rv)$. Since the volume density is $w$, its average
over coordinate volume, per unit time, is

$$
 \big\langle\sqrt{-g}(I_2-I_4)\big\rangle
 =\left\langle\frac{2bc\sin y\sin(x+y)}{1+a\cos x}\right\rangle
 =\frac{bc}{a}\left(1-\frac1{\sqrt{1-a^2}}\right).
$$

At $(a,b,c)=(3/5,1/3,2/5)$ this is exactly $-1/18$. The Einstein
combination integrates to zero because $R=0$ and the flux is periodic.
Requiring that the integrated vacuum action have its Cartesian value
on this *one family* therefore selects the same coefficient as the
forbidden spin cubic, once the frame and Hessian conditions hold.
The action difference begins at $-abc/2$, explaining why a flat
quadratic fluctuation measurement cannot decide it.

A spacetime simplex version evaluates the flat quadratic jet form in
an orthonormal frame of the barycentric interpolated metric, multiplies
by its volume density, and uses the derivative of the affine metric
interpolant on that simplex. For a simultaneous affine change of all
vertex tensors and coordinate edges this rule is exactly covariant.
On shape-regular simplices a smooth metric has interpolation error
$O(h^2)$ and derivative error $O(h)$. On a compact nonsingular patch
the weak action and its first variations on sampled smooth tests
converge at order two with periodic boundaries or variations and
interpolation errors supported in the interior. Indeed the first
variation against the interpolation error can be integrated by parts
onto smooth coefficients; the quadratic derivative remainder is
$O(h^2)$. For the first variation comparison apply the same argument
to the smooth metric family $g+\epsilon v$ and its interpolant: both
the Taylor remainder and its first $\epsilon$ derivative contain two
interpolation errors of at least order $h$. Barycentric quadrature also
costs $O(h^2)$ since the interpolated jet is constant and the metric
varies affinely on a cell. For the displayed static orbit two-dimensional
triangles suffice. At 128 cells per periodic direction their normalized
Einstein action is $-0.00006484$, and the alternate integral is
$-0.05520840$. [Flat-orbit contraction and lattice calculation](scripts/tensor_affine_bootstrap.py)

### Why bounded-degree polynomials in log strain eventually fail

There is an obstruction applying to a whole microscopic ansatz, even if
its fifth-order coefficients have all been repaired. Take a homogeneous
log strain with spatial metric $\operatorname{diag}(e^{2t},e^{-2t},1)$
and zero shift. Assume the classical canonical symbol and constraints
are polynomial in the log letters, with a fixed finite number of
canonical fields and bounded degree and stencil. The background letters
are algebraic functions of $t$; this includes any additional variables
determined by a regular finite algebraic solve. Linearizing at one
nonzero Fourier momentum gives a finite matrix or matrix pencil with
entries algebraic in $t$. Eliminating independent linear constraints
uses matrix inverses on the regular branch. The characteristic frequencies
and a ratio of squared speeds for two fixed directions are therefore
algebraic in $t$. This is about the classical symbol on homogeneous
data, without quantum integration over an increasing number of modes.

For a single metric light cone the two directions $k\parallel x$ and
$k\parallel y$ instead require $c_x^2/c_y^2=e^{-4t}$; the common
homogeneous lapse cancels. No nonzero polynomial $P(t,z)$ can satisfy
$P(t,e^{-4t})=0$ on an open interval. Expanding in powers of $z$
gives a linear combination of different exponentials with polynomial
coefficients. Analytic continuation along the real line and successive
large-$t$ limits starting with the smallest exponent force each
coefficient to vanish. More quantitatively, if the two degrees of $P$
are at most $M,D$, the defect satisfies a constant-coefficient ODE
of order $(M+1)(D+1)$, with operator
$\prod_{j=0}^D(\partial_t+4j)^{M+1}$. Vanishing to that order at zero
would already imply the impossible identity. This bounds how many
successive constant-shear Taylor tests a fixed algebraic relation can
pass. For a sequence with uniformly bounded bidegrees and pointwise
convergent speed ratios the obstruction persists: normalize the relation
coefficients to unit norm and take a convergent subsequence. The limiting
nonzero polynomial must still annihilate the limiting ratio.

This argument depends on the *logarithmic* physical metric readout and
uniform complexity. In inverse-metric coordinates the required ratio is
algebraic, precisely the option used in the preceding quartic construction.
Another option is a genuinely nonpolynomial metric-frame operation, or
degrees increasing in the limit. The no-go does not constrain such
families or the full many-body quantum dispersion.

## Continuum classical propagation from a local canonical spin family

The affine-selected density gives a second realization with a useful
spatial refinement theorem. It uses ten independent spacetime metric
components per site and ordinary continuous Hamiltonian time. It has
no computational clock or elliptic constraint solver in its evolution.
Start with the selected density and add the harmonic gauge-fixing term
$-\sqrt{-g}\,\Gamma_\mu\Gamma^\mu/2$, with
$\Gamma^\mu=T^\mu-Q^\mu/2$. The result is

$$
 L=\sqrt{-g}\,[-I_1/4+I_3/8+(I_2-I_4)/2].
$$

This choice is made *after* selecting the unfixed action. The difference
$I_2-I_4$ vanishes on every single-direction jet, also for the
polarization in the two metric-field slots. Therefore its principal
Hessian has zero contraction with any symmetric pair of derivative
directions. The wave part has Hessian $g^{\mu\nu}\mathcal G$
in these symmetrized directions, where the field-space map
$\mathcal G[V]=-\sqrt{-g}(g^{-1}Vg^{-1}-
\operatorname{tr}(g^{-1}V)g^{-1}/2)/2$ is invertible in four dimensions.
The principal equations are ten wave equations with the same metric.
The time Hessian $A=g^{00}\mathcal G$ is invertible in a regular
spacelike slicing. For $v=\partial_t g$ and $d_i=\partial_i g$, put
$P_0=L_v(g,0,d)$ and $\pi=L_v(g,v,d)$. The local canonical Hamiltonian
density is

$$
 {\cal H}(g,\pi,d)
   =\tfrac12(\pi-P_0):A^{-1}(\pi-P_0)-L(g,0,d).
$$

The constraints are imposed on initial data. The variation of the
gauge-fixing term adds
$-\nabla_{(\mu}\Gamma_{\nu)}+g_{\mu\nu}\nabla_\alpha\Gamma^\alpha/2$
to the Einstein equation, with further terms containing undifferentiated
$\Gamma$. This follows by varying the contracted connection; the terms
with derivatives of the metric variation produce the displayed principal
terms after integration by parts. Taking the covariant divergence and
using the Bianchi identity yields a homogeneous wave equation for
$\Gamma$ with lower-order terms in $\Gamma,\nabla\Gamma$. If initially
$\Gamma=0$ and $G_{n\mu}=0$, tangential derivatives of $\Gamma$ vanish,
and the four normal projections of the gauge-fixed equations then force
$\nabla_n\Gamma=0$. Uniqueness of the homogeneous wave equation preserves
the gauge; the solution solves the full vacuum Einstein equations.
Equivalently a smooth harmonic-coordinate Einstein solution satisfies
the gauge-fixed Euler equations and has unique local wave evolution on
regular data. [Generalized harmonic Einstein evolution](https://arxiv.org/abs/gr-qc/0512093)

**Discrete evolution theorem.** Fix a smooth solution on a finite time
interval and a periodic three-dimensional spatial box. Assume a compact
chart on which $g^{00}<0$ and the matrix $-g^{ij}/g^{00}$ is uniformly
positive. Use centered, skew-adjoint commuting Cartesian differences
$D_i$ of order six and spacing $h$. Use the local Hamiltonian
$h^3\sum_x{\cal H}(g_x,\pi_x,D_i g_x)$ with site momentum $h^3\pi_x$.
Start at the nodal samples of the continuum canonical data. Then in the
normalized grid $L^2$ norm the errors of $g,\pi,Dg$ relative to the
sampled smooth solution and its first derivatives are $O_T(h^5)$.
The constant depends on smooth derivative bounds and the metric chart.

Here is a stability proof; consistency of the spatial stencil alone
would be insufficient. Use the equivalent first-order equations
$\dot g={\cal H}_\pi,\ \dot\pi=-{\cal H}_g+D_i{\cal H}_{d_i}$.
For variations $(e,\delta\pi)$ around the sampled smooth trajectory
use $d_i'=D_i e$ and $w=\delta{\cal H}_\pi$. This is a uniformly
bounded invertible pointwise change from $(e,\delta\pi,d')$. Linearizing
the Legendre relation introduces the coefficients $A=L_{vv}$,
$B^i=L_{v d_i}$ and $C^{ij}=L_{d_i d_j}$. In the differentiated Euler
equation the principal terms are

$$
 A\dot w+(B^i+B^{i\,T})D_iw+C^{ij}D_i d'_j .
$$

The matrices and their time derivatives on the reference path are
uniformly smooth in space. Moving any such coefficient through $D_i$
costs a bounded operator on grid $L^2$ uniformly in $h$: every shifted
coefficient difference in the commutator is $O(h)$ and cancels the
factor $1/h$ of the fixed stencil. Antisymmetric spatial pieces of
$C^{ij}$ multiply $D_iD_j e$ and cancel. The null jet term also
cancels from $B^i+B^{i\,T}$. The leading equation after dividing by
$A$ is consequently

$$
 \dot w=b^iD_i w+a^{ij}D_i d'_j,\qquad
 \dot d'_i=D_iw,\qquad \dot e=w,\quad
 b^i=-2g^{0i}/g^{00},\quad a^{ij}=-g^{ij}/g^{00},
$$

up to uniformly bounded terms in the three variation variables.
For the time-dependent change of variables off an exact discrete
solution, its reference time derivative also contributes only bounded
terms. Skew summation by parts in the positive norm
$h^3\sum(|e|^2+|w|^2+a^{ij}d'_i:d'_j)$ gives a uniform linear
energy estimate. The mixed terms cancel in pairs and only bounded
coefficient commutators survive. No estimate asserting control of all
grid gradients by the centered gradient is used.

Write $E$ for the square root of this energy for the finite solution
minus the reference. Smooth Taylor consistency bounds the first-order
canonical residuals by $O(h^5)$, including a gradient of the
configuration residual. For example replacing $\partial g$ by $Dg$
costs $O(h^6)$ and one outer stencil costs at worst $O(h^{-1})$;
stencils directly on a sampled smooth flux are sixth-order consistent.
The pointwise nonlinear Taylor remainders are quadratic in
$(e,\delta\pi,D e)$ locally. The grid inverse bound
$\|u\|_\infty\le h^{-3/2}\|u\|_{2,h}$ and at most one outer difference
give a remainder bound $Ch^{-5/2}E^2$ in the graph norm. Thus
$\dot E\le CE+Ch^{-5/2}E^2+C h^5$. Starting at zero, a bootstrap on
$E\le h^{5/2}$ and Grönwall yield $E\le C_T h^5$ throughout the fixed
interval for sufficiently fine meshes. The inverse bound keeps the
nonlinear fields in the chart. This proves the asserted refinement,
including nonlinear propagation and both tensor polarizations. The
bound presupposes a smooth continuum solution on the interval.

**Positive finite-spin dynamics.** The gauge-fixed canonical density
is indefinite off the physical initial data. Choose a smooth cutoff
$\chi(g,\pi,d)$ equal to one on a neighborhood of the reference tubes and
compactly supported in the regular chart. Use the positive local row
$\sqrt{C+\chi{\cal H}}$ with $C>\|\chi{\cal H}\|_\infty+1$, extended by
the constant outside. Its square has precisely the canonical vector
field above throughout the tube. Use ten collective canonical pairs
per site, for example two of the six-flavor blocks with the unused
flavors empty. At fixed spacing write the row in $(g_x,h^3\pi_x,Dg_x)$
with the inverse volume factor restored in its arguments. Quantize it
by its Fourier integral in the normalized collective letters and take
the Hermitian square; the constant part is a multiple of the identity.
Multiply the sum by $m h^3$ in the spin generator. The
[local semiclassical spin comparison](TENSOR_WAVE_INTERACTIONS.md#ordered-semiclassical-realization-of-the-full-bracket)
applies at fixed mesh and finite time: the smooth nonconstant row
symbol is compact in its stencil arguments and the square of a real
Weyl row has no first-order symbol correction. The spin and coherent
limits $m\to\infty$, $R/m^2\to\infty$ yield the full classical canonical
grid flow for prepared centers. Now the just-proved $h\to0$ limit gives
the curved nonlinear Einstein evolution in this sector, from the local
spin unitaries. Global identity shifts only change a phase. This result
does not require a mesh-uniform bound for the spin comparison in the
first, ordered limit.

The cutoff, extra metric components, physical initial-data restriction,
affine frame rule, and harmonic gauge fix are choices of this family.
The arbitrary positive energy shift on unphysical configurations does
not establish a physical quantum ground sector. The conclusion concerns
the classical vacuum development in the chart and does not remove the
quantum regulator at fixed $\hbar$.

**Curved check.** With Kasner exponents $(-2,3,6)/7$ in harmonic time
$t=\log(\text{proper time})$, the diagonal metric has entries
$(-e^{2t},e^{2p_x t},e^{2p_y t},e^{2p_z t})$ and nonzero Riemann
curvature. Set $x=X+0.16 f(t)\cos z$ with
$f=J_0(e^{(1-p_z)t}/(1-p_z))$. Its mode equation
$f''+e^{2(1-p_z)t}f=0$ keeps the new coordinate harmonic. Evolve the
full ten-component discrete Legendre Hamiltonian on these inhomogeneous
data. At $t=0.16$ the largest metric or momentum errors at 12, 24 and
48 nodes in the varying direction are $2.642\times10^{-6}$,
$5.600\times10^{-8}$ and $9.110\times10^{-10}$. This numerical
example has translational symmetries; the stability estimate above
uses all three spatial directions. [Canonical evolution check](scripts/tensor_harmonic_evolution.py)

## A finite quantum test of the harmonic gauge measure

Quantizing the ten gauge-fixed components requires specifying the
physical measure. At flat space the wave kinetic bilinear on a symmetric
variation $s$ is proportional to
$s_{\mu\nu}s^{\mu\nu}-(\operatorname{tr}_\eta s)^2/2$. Its signature is
$(6,4)$: the three $s_{0i}$ directions are negative, the five traceless
spatial directions are positive, and the remaining two-dimensional trace
block has negative determinant. Adding a constant to the cutoff
Hamiltonian leaves these signs intact. A classically prepared Einstein
trajectory in this realization does not identify a quantum ground sector.

There is a test independent of local renormalization constants. Work on
the Euclidean harmonic gauge slice, with residual coordinate zero modes
removed. Naturalness of the scalar Laplacian gives
$\delta_\xi(\Delta_g x^\mu)=\xi^\alpha\partial_\alpha(\Delta_g x^\mu)
-\Delta_g\xi^\mu$. Thus the orbit Jacobian there is four copies of
$\det'(-\Delta_g)$. Consider the two-pulse metric

$$
 ds^2=d\tau^2+e^{2u(\tau)}dx^2+e^{-2u(\tau)}dy^2+dz^2,\qquad
 u=a f+b g ,
$$

with smooth nonnegative pulses of compact, disjoint support. The metric
is harmonic and has determinant one for every $a,b$. It is an off-shell
probe of the measure in this specified gauge. At spatial momentum $k$
the positive scalar operator is
$L_k=-\partial_\tau^2+k_x^2 e^{-2u}+k_y^2e^{2u}+k_z^2$.
Its mixed variation is zero. The individual variations at zero shear
are $2(k_y^2-k_x^2)f$ and $2(k_y^2-k_x^2)g$. The mixed logarithmic
determinant derivative is therefore minus the trace of their product
with two Green functions. On the Euclidean time line the propagator is
$G_k(\tau,\sigma)=e^{-|k||\tau-\sigma|}/(2|k|)$. Taking infinite spatial
volume per unit volume gives the exact result

$$
 \frac1V\partial_a\partial_b\log\Delta_{\rm FP}\big|_0
 =-\frac{2}{5\pi^2}\int d\tau\,d\sigma\,
   \frac{f(\tau)g(\sigma)}{|\tau-\sigma|^5}.
$$

Indeed the integrand before spatial integration is
$-16(k_x^2-k_y^2)^2 f g\,G_k^2$; the angular average of
$(\hat k_x^2-\hat k_y^2)^2$ is $4/15$, and
$\int_0^\infty k^4 e^{-2dk}\,dk=3/(4d^5)$. Positive time separation
makes this calculation ultraviolet finite. Every spacetime-local
counterterm has zero mixed derivative on these disjoint test functions.
This factor can thus discriminate a missing orbit Jacobian even if all
local energy coefficients may be adjusted. It is one multiplicative
part of a gauge-fixed calculation, not the full graviton effective action.

In particular it cannot be supplied by a separate ordinary propagating
sector with an instantaneous Hermitian coupling $H(u)=H(0)+u O+O(u^2)$
to this homogeneous shear, a ground state and positive Hilbert norm.
Its connected separated response is a sum of
$|\langle n|O|0\rangle|^2 e^{-(E_n-E_0)|\tau-\sigma|}$, with the opposite
sign. This sign test uses a reflection-even shear source and excludes
contact terms. It does not exclude a physical-state projection or a
gauge-volume weight in a larger construction.

**Positive local spin weights for this determinant.** On a finite
Euclidean graph fix one root, or a set of Dirichlet vertices. Let $B$
be the incidence matrix with the rooted rows removed and let all
edge conductances $w_e$ be positive. The Dirichlet stiffness
$L=B\,\operatorname{diag}(w_e)B^T$ has determinant equal to the sum of
the conductance products of rooted spanning forests, each tree containing
exactly one root. Cauchy–Binet proves this: a set of columns with a cycle
is dependent, a rootless component gives a left null vector, and the
square incidence minor of a rooted forest has determinant $\pm1$ by
leaf removal. On a periodic connected graph the deleted-row cofactor
differs from the nonzero eigenvalue product by the known vertex-count
factor. A diagonal lumped vertex mass in a Laplacian adds a product of
local inverse mass factors on Dirichlet degrees of freedom. A general
consistent finite-element mass matrix requires its own determinant.

There is a literal local statistical realization. At each nonroot site
choose a neighboring parent and an integer height from 1 to the number
of vertices minus one. Roots have height zero. Impose
$h_v=1+h_{\mathrm{parent}(v)}$ on the chosen edge and give its local
state weight $w_{v,\mathrm{parent}(v)}$. Heights must strictly decrease
to a root. Conversely each admissible forest has exactly one height
assignment, its graph distances to the roots. Four independent copies
give the required fourth power with positive weights. The height range
grows with the regulator. These are constrained Euclidean spin states;
this representation does not turn the gauge factor into particles.

For diagonal metrics the nearest-neighbor stiffness uses positive
conductances. General weak Euclidean metrics admit a bounded-range
positive stencil as well. For $M^{ij}=\sqrt{\det g}\,g^{ij}$ in four
dimensions, choose directions $e_i$ and $e_i\pm e_j$ for $i<j$. Take
$w_{ij}^{\pm}=\epsilon\pm M^{ij}/2$ and $w_i=M^{ii}-6\epsilon$ with
a fixed small $\epsilon>0$. Then $\sum_r w_r rr^T=M$ and all weights
are positive in a neighborhood of the identity. Use midpoint values
and multiply by $h^{4-2}$ for spacing $h$. Centered edge fluxes give
a second-order approximation to $-\partial_i M^{ij}\partial_j$ on smooth
fields. This constructs the regularized scalar elliptic determinant;
the full discrete metric theory would also have to derive its orbit map.

For the diagonal two-pulse test the lattice symbol is explicit. Put
$K_i=2\sin(hk_i/2)/h$, $K^2=\sum_i K_i^2$ and
$\omega_h=2\operatorname{arsinh}(hK/2)/h$. The time-direction finite
difference Green function at nonzero separation $d$ is
$e^{-d\omega_h}/(2K\sqrt{1+(hK/2)^2})$. Substituting it and $K_i$ in
the trace gives the continuum result by dominated convergence:
$K\ge2|k|/\pi$ on the Brillouin zone, and $\omega_h/K$ is uniformly
bounded below. At unit separation the lattice response moves from
$-0.0447107$ at $h=1/4$ to $-0.0405779$ at $h=1/32$, approaching
$-2/(5\pi^2)$. A separate four-vertex calculation sums all local
parent states and checks the determinant and mixed derivative with
integer and rational arithmetic. [Orbit-measure tests](scripts/tensor_harmonic_measure.py)

### A curved finite mesh with an exact coordinate orbit

Take a Euclidean simplicial four-ball. Give each edge a shared squared
length, with positive Gram matrix $G_s$ on each four-simplex. Separately
assign four auxiliary coordinate labels $X_v$ to each vertex and keep
boundary labels fixed. For a nonfolding label assignment let $J_s$ have
columns $X_i-X_0$ in the simplex. The coordinate metric on it is
$g_s=J_s^{-T}G_sJ_s^{-1}$. Independent relabelings of interior vertices
change the coordinate metrics while preserving every intrinsic length.
In particular, arbitrary weights depending only on the lengths have this
redundancy exactly, including at nonzero intrinsic curvature.

Let $N_v$ be the barycentric basis functions and form the scalar stiffness
$L_{vw}=\sum_s\int_s\sqrt{\det g_s}\, g_s^{ij}\partial_i N_v\partial_j N_w$.
The inverse Jacobians of the gradients cancel the Jacobians in the
inverse metric, and $|\det J_s|\sqrt{\det g_s}=\sqrt{\det G_s}$.
Thus $L$ is exactly constant along the orbit. With $I,B$ the interior
and boundary vertices, the Dirichlet block $L_{II}$ is positive definite
by the gradient energy. Harmonic labels obey
$U^\mu=(LX^\mu)_I=0$. There is exactly one linear solution,
$X_I^\mu=-L_{II}^{-1}L_{IB}X_B^\mu$. In a coordinate chart containing
this solution, $dU^\mu=L_{II}\,dX_I^\mu$, hence

$$
 \Delta_{\mathrm{orbit}}=(\det L_{II})^4,\qquad
 \int dX_I\,\delta(U)\,(\det L_{II})^4=1 .
$$

This supplies an actual regulated orbit for the harmonic determinant.
For the forest representation the off-diagonal stiffness must give
nonnegative conductances. The orbit identity only uses positive
Dirichlet energy and also holds on obtuse meshes. In a nine-simplex
example with two interior vertices the largest interior deficit is
$0.000282911$ radians. A finite relabeling leaves the stiffness fixed,
and the determinant of the full eight-dimensional orbit derivative is
$6235.289$. The unit integral shows precisely what introducing the labels
does to any weight on physical lengths. It leaves the weight to be
determined by the dynamics. [Curved finite-orbit check](scripts/tensor_harmonic_measure.py)

## A sharp spin precision bound for the intrinsic curvature action

There is a separate intrinsic construction in which the continuum frame
rule follows from the microscopic variables. Give the edges of a closed
four-dimensional triangulation finite diagonal spins recording squared
lengths. Restrict to positive simplex Grams. At a generic triangle
hinge the local intrinsic geometry consists of a tangential plane and a
two-dimensional cone of deficit $\delta$. Assume a continuous local
weight additive in tangential area, with no dependence on the arrangement
of individual simplices around the cone. Its action is then
$S_f=\sum_t A_t f(\delta_t)$ for some common function $f$. The hypotheses
exclude additional volume weights, orientation tensors and
multi-hinge interactions. Suppose $f$ is $C^2$ near zero, $f(0)=0$ and
$f'(0)\ne0$. These inputs lead to the Einstein curvature action without
specifying the function $f$ away from zero.

On a closed smooth Riemannian four-manifold take uniformly fat,
quasiuniform geodesic triangulations of mesh $h$, in fixed length units,
with bounded incident valence and deficits $O(h^2)$. There are $O(h^{-4})$
triangles of area $O(h^2)$. Taylor's formula gives
$S_f=f'(0)\sum A_t\delta_t+O(h^2)$. For the smooth approximations covered
by the curvature-measure theorem the linear sum converges to
$\tfrac12\int\sqrt g\,R$. The factor of two comes from scalar curvature
on the normal two-plane being twice its Gaussian curvature.
[Cheeger, Müller and Schrader](https://doi.org/10.1007/BF01210729)

**Finite edge alphabets.** Let every spin approximate
$q_e=\ell_e^2/h^2$ with error at most $\epsilon_h$. Uniform fatness keeps
the reference normalized simplex Grams in a compact positive chart.
Straight interpolation in the squared lengths therefore gives angles
with error $O(\epsilon_h)$ and area derivatives along the interpolation
bounded by $O(h^2\epsilon_h)$. The Euclidean Schläfli identity on each
simplex is $\sum_{t\subset s}A_t\,d\theta_{t,s}=0$. Consequently the
derivative of the linear sum on the closed complex is
$dS_{\rm Regge}=\sum_t\delta_t\,dA_t$. The linear terms in the angle
errors cancel exactly. Integration bounds its total spin error by
$O(\epsilon_h+\epsilon_h^2/h^2)$. The quadratic Taylor remainder of $f$
on the rounded mesh is $O((h^2+\epsilon_h)^2/h^2)$. Thus

$$
 S_f(\text{spins})
 = f'(0) S_{\rm Regge}(\text{geodesic lengths})
    +O(h^2+\epsilon_h+\epsilon_h^2/h^2).
$$

Taking $\epsilon_h=o(h)$ suffices for convergence for **every** permitted
rounding. For example $O(\log(1/h))$ binary spins per edge suffice with
alphabet spacing $h^{1+\alpha}$ for fixed $\alpha>0$. A local diagonal
operator on the finite alphabets has the stated eigenvalues on prepared
length configurations. The result also holds for averages of states
supported in the same error tube. Taking mesh refinement first on each
of two smooth test metrics, then their directional difference quotient,
recovers the usual weak variation of the continuum curvature action.
This order makes no assertion about a derivative of a discontinuous
rounding map. [Schläfli variation in four-dimensional Regge calculus](https://doi.org/10.1088/1367-2630/12/3/033010)

**Sharpness already on the flat four-torus.** Divide a unit periodic box
into cubes of side $h=1/n$ and split each cube into its 24 ordered-axis
simplices. Increase just the squared lengths parallel to the first axis
by $h^2 t$, uniformly across the torus. All other edges keep their flat
values. Write $s(t)$ for the Regge sum per unit cube at unit spacing.
The actual action is $h^{-2}s(t)$. Flatness and the first variation give
$s(0)=s'(0)=0$. The second derivative is

$$
 s''(0)=-\sum_{s\ {\rm in\ cube}}\sum_{t'\subset s}
 A_{t'}'(0)\,\theta_{t',s}'(0)=-3/2.
$$

This finite sum can be evaluated from integer data. In a simplex ordered
along an axis permutation label its vertices $0,\ldots,4$. Its squared
edge lengths are $j-i$ for $i<j$, with derivative one only for the unit
step along the first axis. Form $G_{ij}=(q_{0i}+q_{0j}-q_{ij})/2$ and
the barycentric gradient matrix $D=(-\mathbf 1;I)$. Dihedral cosines are
$-K_{ij}/\sqrt{K_{ii}K_{jj}}$ for $K=DG^{-1}D^T$. For the complementary
triangle $(x,y,z)$ the successive legs are orthogonal at zero, so
$A'=A(q'_{xy}/q_{xy}+q'_{yz}/q_{yz})/2$. These expressions give the
displayed sum over the four possible axis positions with multiplicity six.
At $t=h$ the edge metrics converge uniformly to flat space, while
the curvature action tends to $-3/4$. At $n=8,16,32,64$ its values are
$-0.701151,-0.724204,-0.736727,-0.743265$. Thus an $O(h)$ bound alone
permits finite spurious curvature. This is a worst-case statement about
admissible length errors; particular rounding schemes can do better.
[Exact symbolic Hessian and torus sums](scripts/tensor_intrinsic_curvature.py)

This construction establishes a classical Euclidean action limit for the
specified intrinsic length spins. The label orbit and the curvature
action are individually defined at finite mesh size. Recovering those
physical lengths and weights from the original six-spin Hamiltonian, or
constructing a Lorentzian quantum evolution with this continuum limit,
requires additional dynamics.

## A Lorentzian curvature action from shared interval measurements

There is a local construction that works directly with signed spacetime
intervals. It includes a microscopic rule for making neighboring
measurements compatible. This permits a limit of the **field equations**
on smooth test metrics, including their lapse variation. It also gives a
small frame test that selects the relative weight of temporal and
spatial curvature.

**Measuring a sectional curvature.** In a convex normal chart write
$d^2(x,y)$ for the signed squared interval, negative for timelike
separation. At a grid point $p$ consider coordinate displacements
$h u,h v,h a,h b,h(u+v)$, where $u,v,a,b$ form a basis. Let $D$ be
the five-by-five matrix of measured scalar products

$$
 D_{ij}=\big[d^2(p,p_i)+d^2(p,p_j)-d^2(p_i,p_j)\big]/2 .
$$

Let $K$ be its first four rows and columns and $w=D_{1:4,5}$. For
exact flat intervals the *Gram defect* $d=D_{55}-w^TK^{-1}w$ vanishes
identically, including in nonlinear coordinates. Five tangent vectors
in four dimensions have a Gram matrix of rank at most four. The test
also works if an individual measured edge is null. It requires only the
full basis Gram to be nonsingular.

For a curved metric let $X_i=\exp_p^{-1}(p_i)$. In normal coordinates
the signed interval expansion is

$$
 d^2(p_i,p_j)=g(X_i-X_j,X_i-X_j)
       -R(X_i,X_j,X_i,X_j)/3+O(h^5).
$$

One obtains the quartic term by integrating the quadratic normal-metric
jet along the straight chord. The geodesic correction to the chord is
$O(h^3)$ and affects its stationary energy only at $O(h^6)$.
Thus $D$ is the true tangent Gram plus $R(X_i,X_j,X_i,X_j)/6+O(h^5)$.
The true Gram has identically zero defect. The differential of its
Schur complement is $c^T(dD)c$ with $c=(-K^{-1}w,1)$, evaluated at
the tangent Gram. To leading order $c=(-1,-1,0,0,1)$, because the
fifth displacement is the sum of the first two up to $O(h^2)$.
The three off-diagonal curvature insertions give $2(1-1-1)/6$ times
$h^4 R(u,v,u,v)$. Therefore $-3d/h^4$ measures that curvature up to
$O(h)$. Averaging opposite cell orientations $h,-h$ cancels the odd
Taylor coefficient and gives $O(h^2)$ on smooth metrics. This is a
local Lorentzian calculation with no signature continuation.
[Normal-coordinate interval expansion](https://arxiv.org/abs/0903.2087)

Take $u,v$ from the coordinate unit vectors and their pair sums. A
section has the form $b^TCb$ for $b_{ij}=u^iv^j-u^jv^i$, where
$C_{ij,kl}=R_{ijkl}$ is symmetric on six index pairs. Its 21 entries
obey $C_{01,23}-C_{02,13}+C_{03,12}=0$. The integer section matrix
has rank 20. The executable selects 20 independent rows and inverts
them together with this Bianchi equation over the rationals. This
recovers the entire curvature tensor with error $O(h^2)$. Let $g_h$
be the orientation-averaged Gram of the four coordinate steps divided
by $h^2$. It approximates the metric at the same order. Contracting
the recovered tensor gives

$$
 R_h=2\sum_{i<j,k<l}
       (g_h^{ik}g_h^{jl}-g_h^{il}g_h^{jk})C_{ij,kl}.
$$

The same local measurements supplied to this formula can also test its
frame assumption. Express the measured curvature in a local orthonormal
frame and suppose the leading response is linear in curvature, with
common coefficients on every cell. Invariance under sign flips and
permutations of the three spatial axes leaves precisely $aE+bB$ where
$E=\sum_iR_{0i0i}$ and $B=\sum_{i<j,\ i>0}R_{ijij}$. Each spatial
index must occur an even number of times. A single unit temporal
section $R_{0202}=1$ has $(E,B)=(1,0)$. A boost in the 01 plane with
$(\cosh\chi,\sinh\chi)=(5/3,4/3)$ changes these sums to $(25/9,16/9)$.
Equality for **this one real clock change** gives $b=-a$. The result
is proportional to $R=2(B-E)$ for *all* curvatures. It selects the
Einstein density when the weight integrates over metric volume. More
generally a smooth common function of dimensionless $h^2 C$ in that
frame, scaled by $h^{-2}$, has this limit whenever its zero-curvature
term vanishes and its linear response passes the test with nonzero
normalization. Higher powers are $O(h^2)$ on smooth backgrounds. The
single metric, the volume rule, the absence of background-dependent
coefficients in the orthonormal frame, and this frame response are
microscopic inputs. The original polynomial fails a related propagation
test already on flat shear.

**A compatible finite-spin action.** Independent interval registers
need not describe any metric. One way to provide compatibility uses
ten finite site registers for the metric entries on a fixed spacetime
stencil. Compute each unoriented signed edge interval once from those
registers. There is an explicit rule. For coordinate endpoints with
displacement $z$ and midpoint $m$, write
$c_\alpha=\partial_z g_{\alpha z}-\partial_\alpha g_{zz}/2$, with
$g_{zz}=z^\mu z^\nu g_{\mu\nu}$. All quantities below are evaluated at $m$:

$$
 \ell^2=g_{zz}+\tfrac1{24}\partial_z^2g_{zz}
                   -\tfrac1{12}c_\alpha g^{\alpha\beta}c_\beta .
$$

The straight-chord energy through fourth order is the first two terms.
Its leading geodesic displacement is
$s(1-s)g^{-1}c/2$, $0\le s\le1$. The first variation of the chord
energy on this displacement gives $-c^Tg^{-1}c/6$, and the quadratic
velocity change gives $+c^Tg^{-1}c/12$. Endpoint exchange eliminates
the odd powers. Hence the rule gives the signed interval to $O(h^6)$.
Tensor-product cubic interpolation of the site samples gives midpoint
metric, first and second derivatives to orders $4,3,2$, respectively,
preserving that error. The stencil has fixed extent in lattice units.
The same arguments apply after differentiating a smooth one-parameter
metric family on a compact nondegenerate chart. A normalized interval
perturbation $O(h^4)$ induces a curvature perturbation $O(h^2)$.

Define the discrete action by summing $h^4\sqrt{-\det g_h}\,R_h$.
On periodic smooth data the local density and its first smooth
variation converge with error $O(h^2)$, as does the integral by periodic
quadrature. Interior tests with compact support give the same variational
statement. In fact the normalized site Euler derivative on such data
satisfies, when varying the covariant metric entries as a symmetric form,

$$
 h^{-4}\frac{\partial S_h}{\partial g_{\mu\nu}(x)}
       =-\sqrt{-g}\,G^{\mu\nu}(x)+O(h^2).
$$

Here the gradient is defined using the full symmetric Frobenius
pairing, so an independent off-diagonal coordinate derivative is twice
its indicated component. To see the pointwise claim, the normalized
local density is $h^{-2}F$ of a fixed stencil of metric samples. All
interpolation factors $h^{-1}$ cancel against the factors of $z$ after
extracting $h^2$ from each interval. Inverse normalized Grams stay in
a compact regular chart. Thus $F$ and its derivatives are smooth and
bounded there. The normalized site derivative is a fixed sum of
$h^{-2}$ times shifted partial derivatives of $F$. On a smooth
background it has a uniform spatial Taylor expansion beginning at
power $h^{-2}$. Pair this expansion with any smooth compactly supported
test tensor and sum by parts in the variational sense. Smooth periodic
quadrature (or the compactly supported full-grid sum) has arbitrarily
high order on each Taylor coefficient. The smooth first-variation
estimate forces the coefficients of $h^{-2},h^{-1}$ to vanish, the
constant coefficient to be the stated Einstein tensor density, and
the coefficient of $h$ to vanish. The fundamental lemma of variations
gives these identities pointwise on each smooth background.

These equations also have a literal finite-alphabet version. Round
metric registers with spacing $\eta_h$ in the chart and take a central
one-step difference of the action in one register, divided by its
spacing and the cell volume. The bounded derivatives of $F$ and the
finite stencil bound the change in this normalized response from
rounding and differencing by $O(\eta_h/h^2)$. Choosing
$\eta_h=O(h^4)$ preserves second-order consistency of the **finite-spin
variational response**. This is a consistency theorem on every fixed
smooth metric. Existence and stability of unrestricted critical
configurations of this particular spacetime spin action, or a quantum
continuum measure on them, require separate arguments. The harmonic
evolution theorem above concerns a different time-evolution regulator.

**Independent Lorentzian checks.** In a skew nonlinear coordinate
system the exact flat signed intervals give a maximum spurious tensor
component of $1.6\times10^{-13}$ in double precision. For de Sitter
with $H=0.7$ the inferred scalar is $5.880764$ at $h=0.015$, versus
$12H^2=5.88$. For the product of a two-sphere of curvature $0.63$ with
a flat Minkowski plane it is $1.259966$, versus $1.26$. The test
compares all reconstructed tensor components in both cases. Independently,
feed *only site metric values* into the compatible interval rule on a
periodic spatially flat cosmology with $a=1+b\cos t$ and lapse
$N=1+u\cos(2t)$. The exact mean action is $-6\langle a\dot a^2/N\rangle$.
At $b=0.17,u=0$ its value and its two derivatives are
$(-0.086700,-1.020000,-0.043350)$. At 192 time nodes the computed
values are $(-0.086645,-1.019345,-0.043539)$; halving the spacing
reduces all three errors by about four. The nonzero lapse variation
tests the constraint on an off-shell metric. Rounding every register to
spacing $h^4$ and changing a single temporal register by one level at
$t=\pi/3$ gives $-0.070363$ at 192 nodes against $-0.070552$ from the
local continuum equation.
[Interval reconstruction and variational checks](scripts/tensor_interval_curvature.py)

### Recovering all ten equations from spatial strains

Suppose six independently variable spatial strains are available in a
clock frame. In Gaussian time one may set $g_{00}=-1,g_{0i}=0$ in its
chart, leaving exactly six metric histories. The missing variational
equations can be recovered from a finite collection of spatial
measurements if these describe the **same metric and response tensor**
in overlapping clock frames. At a point let $P_{\mu\nu}$ denote the
symmetric equation tensor after removing the volume factor and use an
orthonormal tetrad $e_\mu$. First measure its six spatial components.
Take two more clock frames with spatial axes
$e_1^\pm=c e_1\pm s e_0$, $e_2,e_3$, where $(c,s)=(5/3,4/3)$.
Writing $P^\pm_{ij}$ for the measured spatial components gives

$$
 P^\pm_{11}=c^2P_{11}+s^2P_{00}\pm2csP_{01},\qquad
 P^+_{1A}=cP_{1A}+sP_{0A}\quad(A=2,3).
$$

The sum and difference determine $P_{00},P_{01}$, and the two
cross strains determine $P_{02},P_{03}$. Thus six original strains,
three strains in the positive boost and **one** in the negative boost
determine all ten components. The reconstruction has fixed bounded
coefficients, preserving the $O(h^2)$ error of the interval regulator.
Two frame orientations cannot suffice for an arbitrary symmetric
tensor: for their clock covectors $n,m$, the nonzero tensor
$n_\mu m_\nu+m_\mu n_\nu$ vanishes on both spatial hyperplanes. This
also explains the residual one-dimensional ambiguity after two
distinct clocks. Its quadratic form vanishes on both hyperplanes and
is therefore a multiple of the product of their linear equations.
[Lean verification of the temporal and momentum components](UnifiedTheory/Audit/KFTensorAffineSelection.lean)

One clock really can miss a curved off-shell solution. The flat-slice
cosmology $a(t)=t^{2/3}$ has $G_{ij}=G_{0i}=0$ and
$G_{00}=4/(3t^2)$ throughout $t>0$. Its six synchronous spatial
equations all vanish, even in the absence of a matter action. At $t=1$
either boosted axial strain sees $64/27$. To check this on the actual
compatible lattice action, use a smooth periodic scale factor with the
same values of $a,\dot a,\ddot a$ at the test site. Vary the single
spatial axial strain there in each of the three frames, expressing all
three changes in one chart. The signed action derivatives at 192 time
nodes are $(-0.00438,-2.39098,-2.40004)$ and approach
$(0,-64/27,-64/27)$ on refinement. This tests the physical distinction
between the missing constraint and a spatial equation.
[Three-frame variation of the regulated action](scripts/tensor_interval_curvature.py)

There is also a one-clock evolution statement. Impose the four
constraints on an initial slice and assume the spatial equations hold
on a smooth Gaussian-time development. Set $\rho=G^{00}$,
$j^i=G^{0i}$ and $j_i=\gamma_{ij}j^j$. The contracted Bianchi identity
and $G^{ij}=0$ give

$$
 \partial_t(\sqrt{\gamma}\,j_i)=0,\qquad
 \partial_t(\sqrt{\gamma}\,\rho)+\partial_i(\sqrt{\gamma}\,j^i)=0 .
$$

Initial zero values propagate up to breakdown of the chart. Thus
three-clock stationarity can supply the initial constraints and one
clock can propagate them on a smooth solution. An original preferred-clock
spin Hamiltonian would have to realize the displayed frame changes on
the same physical state. Reading its six outputs three times with
different labels would not generate this extra information.

## One scalar law on ten clocks of the same lattice

All the clocks in this construction read the **same** four-dimensional
spin history. At leading two-derivative order assume the scalar law
is intrinsic under spatial coordinate changes, independent of the
orientation of time, and uses the spatial metric through second spatial
derivatives and the extrinsic curvature $K_{ij}$ algebraically. It has
no acceleration of the clock normals, normal derivative of $K$,
background tensors or extra fields. Smoothness at the flat vacuum and
derivative counting leave

$$
 C=a\,{}^{(3)}R+b(\operatorname{tr}K)^2+c K_{ij}K^{ij}.
$$

Spatial normal coordinates kill first metric derivatives at a point.
The invariant second spatial jet is its Riemann tensor, which has just
one scalar trace. The two quadratic contractions of the symmetric
first-time jet are the displayed traces. Flat vacuum excludes a
constant and clock reversal excludes a term linear in $K$.

The relative coefficients follow from flat-space measurements. Bend
a clock slice in Minkowski space to the graph
$t=\tfrac12\sum_i k_i x_i^2$ near the origin. Its principal curvatures
are $\pm k_i$ with common sign convention. The intrinsic metric
of the graph is $\delta_{ij}-\partial_i t\,\partial_j t$, giving
$R^{(3)}=\sum k_i^2-(\sum k_i)^2$ at the origin. The curvature
patterns $(1,0,0)$ and $(1,1,0)$ require respectively $b+c=0$ and
$-2a+4b+2c=0$. A nonzero response gives

$$
 C/a={}^{(3)}R+(\operatorname{tr}K)^2-K_{ij}K^{ij}
       =2G_{\mu\nu}n^\mu n^\nu .
$$

The last equality is the contracted Gauss identity for any smooth
spacelike slice with unit timelike normal $n$. Thus the selection uses
flat bent clocks and spatial kinematics. [Coefficient certificate](UnifiedTheory/Audit/KFTensorAffineSelection.lean)

**Ten clocks suffice without fractional grid locations.** Use the
identity frame and the 12 matrices

$$
 \Lambda(p)=
 \begin{pmatrix}3&p^T\\p&I+pp^T/4\end{pmatrix},\qquad
 p\text{ a permutation of }(\pm2,\pm2,0).
$$

Their entries and inverses are integers. Each has determinant one and
$\Lambda^T\eta\Lambda=\eta$. Consequently each time slicing is
available on the same integer event lattice. Clock stencils query
different neighbors of a common event, with shared spin values where
they coincide. For unit clock directions $n$ form the ten columns
$n^\mu n^\nu(2-\delta_{\mu\nu})$, $\mu\le\nu$. Ten of these thirteen
rows have determinant of absolute value $14\,495\,514\,624$. They
therefore determine an arbitrary symmetric equation tensor. Ten is the
minimum for separate linear scalar readings of a general such tensor.
On a curved lattice the time covectors are the rows
$\alpha=(\Lambda^{-1})^0{}_\mu$. The actual normal is proportional to
$g^{-1}\alpha$. The symmetric-square action of $g^{-1}$ is invertible,
and normalizing a timelike covector rescales its row by a nonzero
factor. Thus the rank persists whenever all chosen clock slices are
spacelike, with uniform inverse estimates on compact subsets of this
chart. The scalar law $C=0$ in these frames is equivalent to all ten
vacuum Einstein equations, including on metrics with nonzero shift.

For an implementation, let each event store finite samples of a common
spacetime metric. Pull the metric into each integer frame using the
constant matrix $\Lambda$. Compute $R^{(3)}$ from central first and
second differences of its spatial entries. Use
$K_{ij}=(\partial_0\gamma_{ij}-D_i\beta_j-D_j\beta_i)/(2N)$, where
$N=(-g^{00})^{-1/2}$ and $\beta_i=g_{0i}$ in that frame. These are
fixed finite stencils. Rounding metric components to spacing $O(h^4)$
costs $O(h^2)$ in each scalar constraint. A curved, nondiagonal test
metric with a nonlinear spacetime coordinate transformation gives
maximum error in *all ten reconstructed components* of $0.0050144$
at $h=1/16$ and $0.00007692$ at $h=1/128$. The ten independent
stencils read 139 distinct events. The same test on a flat metric in
the nonlinear coordinates gives $0.00000322$ at the finer spacing.
[Exact clock rank](scripts/tensor_interval_curvature.py) ·
[Shared-history Gauss constraint calculation](scripts/tensor_clock_constraints.py)

**A positive history operator with a controlled smooth low-energy
sector.** On a fixed periodic spacetime box or a compact slab, sum
$h^4\sum_{x,A}(C_A(x)/2a)^2$ over sites with full stencils, using
all thirteen clocks to retain spatial reflection and permutation
symmetry. This is a nonnegative diagonal local operator on finite
metric registers. Specify a compact weak-metric chart and a regular
sector by local bounds $|\Delta^k g|\le M h^k$ on all coordinate
forward differences, including all mixed differences, for $k=1,2,3$.
Here $\Delta$ is the unscaled neighbor difference. One can restrict
admissible configurations by commuting local diagonal constraints.
The site registers approximate each smooth reference metric to
$O(h^4)$, so a reference with strict derivative bounds obeys the
guards after rounding on sufficiently fine meshes.

Any sequence of admissible configurations has a subsequence converging
with its first and second discrete derivatives locally uniformly.
Indeed multilinear interpolation of each forward difference divided by
its $h^k$, for $0\le k\le2$, is uniformly bounded and equi-Lipschitz.
Arzelà–Ascoli gives joint subsequential limits. Discrete summation by
parts identifies each lower difference limit's derivatives with the
next. The metric limit is $C^{2,1}$. A difference in any fixed integer
direction is a sum of translated coordinate differences, and the same
holds for products of differences. Thus the thirteen clock constraints
converge uniformly on compact interior subsets to their geometric
expressions on the limit. If the history energy tends to zero, its
limit has $G_{\mu\nu}=0$ throughout the interior by the clock rank.
Conversely each sufficiently smooth Einstein history strictly within
the guards has a rounded recovery sequence of energy $O(h^4)$.
If boundary data admit such a history and use compatible rounded
boundary values, finite-regulator minimizers exist and have at most
that energy. Every subsequential limit of those minimizers solves the
vacuum equations. This statement concerns regular histories and their
zero-energy limit. It does not identify critical points at positive
energy or assert uniqueness under arbitrary boundary data.

**Quantum propagation tests a different property.** On flat spacetime
take a transverse-traceless strain $h_{12}$ with spatial Fourier
momentum along the third axis. Spatial axis reflections isolate this
polarization from every other metric component at quadratic order.
Here $G^{(1)}_{12}=-\Box h_{12}/2$, and summing the squared scalar
constraints gives $64\int(\Box h_{12})^2$ in the above normalization.
Four of the tilted normals have $(n^1n^2)^2=16$ and the others give
zero. If that square is used by itself as an ordinary Wick-rotated
Gaussian action, the transverse propagator at fixed $k>0$ is
proportional to $(p_0^2+k^2)^{-2}$. Its time kernel is proportional to
$(1+k|\tau|)e^{-k|\tau|}$. For two distinct positive times $a,b$, the
determinant of the reflected covariance matrix has, after positive
factors are removed, the sign of

$$
 (1+2ka)(1+2kb)-(1+k(a+b))^2=-k^2(a-b)^2<0 .
$$

It fails reflection positivity even for a physical tensor polarization.
The history operator selects Einstein solutions classically. Using it
as the entire quantum spacetime action fails this explicit two-time
test. A projection with a separate physical inner product or a separate
kinetic phase is a different construction. No step here establishes a
unitary interacting continuum graviton theory or gives the original
spatial spin Hamiltonian these clock frames.

### Integrating the clock response gives the Einstein kinetic phase

There is a way to fix the two-derivative phase from the selected scalar
law. Assume the local clock rate $N$ couples **linearly in its variation**
to the scalar residual measured above, with a common constant
normalization. This identifies the residual as an energy constraint.
Assume a smooth first-order-in-time metric action, invariant under
spatial coordinate changes and reparameterization of time, even under
time reversal. Write $V_{ij}=(\dot\gamma_{ij}-{\cal L}_\beta\gamma_{ij})/2$,
$U=(\operatorname{tr}V)^2-V_{ij}V^{ij}$, so $K=V/N$. At fixed
$\gamma,\dot\gamma,\beta$ the required response and its primitive are

$$
 \frac{\partial{\cal L}}{\partial N}
    =A\sqrt{\gamma}\bigl(R^{(3)}+U/N^2\bigr),\qquad
 {\cal L}=A\sqrt{\gamma}\bigl(NR^{(3)}-U/N\bigr)+{\cal L}_0 .
$$

An additive lapse-independent term in this class must be homogeneous
of degree one in $V$, since $N$ and $V$ scale together under a clock
reparameterization. Smoothness at $V=0$ makes it linear there and
homogeneity makes it linear throughout the chart. Time reversal removes
this term up to boundary terms. Here the shift enters through the
covariant velocity, and there are no independent clock forms or
additional matter velocities. Thus the phase is uniquely the ADM
action $A\int N\sqrt{\gamma}\,[R^{(3)}+K_{ij}K^{ij}-K^2]$ in this class.
The Gauss–Codazzi divergence relates it to $A\int\sqrt{-g}R$. The
original positive free tensor kinetic term fixes $A>0$. In a matter
extension with the same metric, a variation of the matter action gives
$\partial_N{\cal L}_{\rm m}=-\sqrt{\gamma}\,T(n,n)$ when there are no
derivatives of the lapse (or as a variational derivative). Accordingly
the ten-clock equations give $G_{\mu\nu}=T_{\mu\nu}/(2A)$ if that same
matter law and normalization hold across clocks. The vacuum calculation
does not set Newton's constant.

This phase passes the physical one-graviton test failed by the square.
At quadratic order each canonically normalized nonzero TT Fourier
mode has Euclidean oscillator action
$\sum_j[(q_{j+1}-q_j)^2/(2a)+a\omega^2q_j^2/2]$ at time spacing $a$.
With finite coordinate levels $q_r$, positive quadrature weights $w_r$
and a symmetric endpoint split, its transfer matrix is

$$
 T_{rs}=\frac{\sqrt{w_rw_s}}{\sqrt{2\pi a}}
 \exp\!\left[-(q_r-q_s)^2/(2a)-a\omega^2(q_r^2+q_s^2)/4\right].
$$

The Gaussian of the difference has strictly positive Fourier transform,
so this matrix is positive definite on distinct levels. For a ground
transfer eigenvector $v$ with eigenvalue $\lambda$, the reflected
correlator at integer times $j,l$ is the Gram inner product of
$(T/\lambda)^j qv$ and $(T/\lambda)^l qv$. The finite-spin physical
mode therefore has reflection positivity. Removing the amplitude cutoff
and taking the level spacing to zero gives the Gaussian transfer
operator; on finite amplitude intervals this is continuous-kernel
quadrature, and the tails converge in Hilbert–Schmidt norm for
$\omega>0$. Its adjacent energy gap is
$2\operatorname{arsinh}(a\omega/2)/a$, tending to $\omega$ as $a\to0$.
The numerical check uses 65 and 129 levels and agrees with the
finite-time-spacing gap to $10^{-11}$. This is a statement about the
two free physical polarizations. Extending positivity through nonlinear
constraint reduction and removing the quantum regulators at fixed
coupling are open here. [Lapse identity and physical transfer spectrum](scripts/tensor_clock_constraints.py)

### Why the clock agreement can emerge only after refinement in a fixed stencil

There is an obstruction to requiring exact microscopic frame covariance
of a translation-invariant finite-range quadratic action on this infinite
event lattice. Suppose a frame change acts on the sites by the integer
matrix $\Lambda(p)$ and on the finitely many local components by an
invertible, site-independent matrix. Use the polarized Hessian kernel
$K(r)$, with boundary differences already removed. Exact invariance of
the bilinear form implies $K(\Lambda r)$ is obtained from $K(r)$ by
invertible matrix factors. The finite set of offsets with nonzero
kernel must then be invariant under the frame changes and their inverses.

The two boost-plane eigenvalues of any nontrivial $\Lambda(p)$ above
are $3+2\sqrt2$ and $3-2\sqrt2$. A finite orbit of a vector therefore
requires both its boost-plane components to vanish, so $r^0=0$ and
$p\cdot\mathbf r=0$. Three independent choices of $p$ leave only
$r=0$. Consequently an exactly invariant finite stencil in this class
has only onsite quadratic terms and cannot propagate a graviton.
The conclusion uses the stated linear site action and fixed finite
range. A low-momentum symmetry, a transformation mixing sites, and an
infinite-range kernel fall outside its hypotheses.

The scalar difference wave symbol illustrates the permitted limit.
For a covector $(1,0,0,0)$ and its boosted value $(3,2,2,0)$ the
continuum quadratic forms coincide. Replacing each component by
$2\sin(hp_\mu/2)/h$ gives a nonzero difference $4h^2+O(h^4)$.
Thus exact finite-spacing covariance would impose a false condition
even on a convergent wave stencil. In the original polynomial the
polarization split on fixed flat shear persists in its continuum
principal symbol. Merely improving the difference stencil cannot
remove that discrepancy. [Clock symbol test](scripts/tensor_clock_constraints.py)

## A two-graviton unitarity cut and a forbidden three-graviton probability

Use relativistically normalized states, $S=1+i{\cal T}$, and the
occupation-normalized coupling $g$ for which the elastic tree magnitude
is $g^2s^3/|tu|$. Resolve the intermediate physical states in
$2\,\mathrm{Im}\,{\cal T}_{ii}=({\cal T}^\dagger{\cal T})_{ii}$.
For two incoming positive helicities the only two-graviton tree channel
is $++$. Restrict the center-of-momentum angle to $|z|\le c<1$,
$z=\cos\theta$. Then $tu=s^2(1-z^2)/4$ and $d\Phi_2=d\Omega/(32\pi^2)$.
The identical-particle factor is $1/2$. This part of the order-$g^4$
forward discontinuity is

$$
 {\cal C}_2(c)=\frac12\int_{|z|\le c}d\Phi_2\,|{\cal M}_4|^2
  =\frac{g^4s^2}{2\pi}\left(\frac{c}{1-c^2}+\operatorname{arctanh}c\right).
$$

The left integral can be built directly from the spin contact and
exchange vertices. In a boosted frame every proper intermediate
three-momentum of each tree is separated from zero on the compact
window. Their energy denominators are separated from internal mass
shells. Hence the fixed-valence spin tree limit above is uniform on
this window after covering it by regular polarization charts. Closing
the two trees across the physical two-particle projector needs no
unbounded loop momenta. In a moving box with total $(P^0,\mathbf P)$
the spectral sum is the Riemann sum for

$$
 \frac12\int\frac{d^3 k}{(2\pi)^3}\,
 \frac{2\pi\delta(P^0-E_k-E_{\mathbf P-k})}{4E_kE_{\mathbf P-k}}\,
 {\bf1}_{|z|\le c}|{\cal M}_4|^2.
$$

First resolve the energy with a smooth approximate delta and use a
compact momentum cutoff equal to one near the selected shell. Take box
refinement at fixed resolution, then send the resolution to zero.
The shell is regular for timelike $P$; the coarea formula removes the
resolution and makes the choice of smooth off-shell extension immaterial.
Equivalently the same projector occurs between the two transition
operators in the resolvent discontinuity of a self-adjoint regulated
Hamiltonian. This establishes the **projected, sewn coefficient** in
the ordered tree limits. Identifying it with the entire imaginary part
of a continuum spin S matrix would require existence and completeness
of those scattering states. Other physical or spurious intermediate
states can contribute to a full spectral sum.

At $s=4,g=1,c=0.6$ direct angular quadrature of the two spin
Hamiltonians gives $4.1524089473$ each, compared with $4.1524089476$.
A separate moving-box spectral sum gives $4.15249805$ at momentum
spacing $1/96$. This finite-window check avoids the forward and
backward infrared divergences. [Spin contractions and spectral sum](scripts/tensor_unitarity_cut.py)

The existing five-ray witness gives a stronger distinction one order
higher in the squared amplitude. Cross its first two outgoing labels
to obtain the physical process $--\to+++$. For these real rays
$s=2304$; every polarization $vv^T$ used in the exact witness has
Hermitian Frobenius norm $v^\dagger v=2$. With all five external
polarizations of unit norm the original result is

$$
 \frac{|{\cal M}_{5,\mathrm{old}}|^2}{g^6s^2}
 =\frac{3321159210807800140861213063166038915000081}
 {49498917070051847880619072348895015625000000}
 \simeq0.06709559.
$$

The point is interior to real three-body phase space, away from soft
and collinear configurations and singular intermediate spatial
transfers. Continuity gives an open bin of strictly positive integrated
order-$g^6$ probability, proportional to $\int d\Phi_3|{\cal M}_5|^2$.
Einstein gravity gives zero throughout this bin at this order. Different
final helicities are orthogonal and cannot cancel its contribution to
this resolved channel. A direct quintic repair removes this term under
the previously stated soft assumptions. This comparison uses fixed
nonzero occupation coupling; the original fixed-classical-coupling
large-occupation limit scales individual quantum amplitudes down.

## Removing extra thermal gravitons from the centered canonical regulator

The successful smooth evolution of a coherent state does not determine
which other waves enter a quantum trace. At flat space the two physical
polarizations of the sixth-order centered harmonic Hamiltonian have
$\Omega^2=h^{-2}\sum_i d(hk_i)^2$, where

$$
 d(q)=(45\sin q-9\sin 2q+\sin 3q)/30 .
$$

Its only zeros on the one-dimensional momentum circle are $0,\pi$.
Their slopes are $1,-11/5$. In three dimensions there are eight low
energy regions. An odd number of sites removes the exact Nyquist zero
on a finite box but leaves the extra regions in the thermodynamic
limit. If all physical TT oscillators of this regulator are included,
their vacuum-subtracted thermal energy density in that limit followed
by $h\to0$ is

$$
 u(T)=\frac{\pi^2T^4}{15}\left(1+\frac5{11}\right)^3 .
$$

Near a corner with $j$ large momentum components, changing variables
to the three physical frequencies gives the Jacobian $(5/11)^j$.
Away from the corners the Bose weight decays exponentially as
$h\to0$. On each corner patch $|d(q)|$ is bounded below by a constant
times the distance to its zero, giving dominated convergence. This
excess applies to the centered harmonic implementation. The original
[staggered free spin constraint](HOLOMORPHIC_TENSOR_PHASE.md) has a
different symbol and already avoids this problem.

For the centered metric evolution keep canonical time and add the
local Hamiltonian density

$$
 \frac1{140}\sum_i (W_i g):A(g)(W_i g),\qquad W_i=h^3\Delta_i^2,
$$

where $\Delta_i$ is the nearest-neighbor second derivative and $A=L_{vv}$
is the time Hessian already used in the Legendre transform. Its sign
on a physical TT wave is positive. The full gauge-fixed density uses
the same local cutoff and energy shift on its extended stencil as in
the classical spin construction. Per axis the squared frequency gains
$(2\sin(q/2))^8/(70h^2)$. The coefficient $1/70$ cancels the original
$-q^8/70$ Taylor error in $d(q)^2$. The sum starts as
$q^2-q^{10}/504+O(q^{12})$. Its ratio to $4\sin^2(q/2)$ is a
continuous strictly positive function, including at zero. Hence
the physical dispersion is uniformly comparable to $|\mathbf k|$
over the entire principal zone and has a single low energy region.

The previous classical convergence proof extends to this Hamiltonian.
For each metric variation $e$ add $W_i e$ to the energy variables
with weight $1/70$. The equation for $w=\delta{\cal H}_\pi$ gains
$-W_i(W_i e)/70$ in its principal part after division by $A$.
Self-adjointness of $W_i$ cancels this against the equation
$\partial_t W_i e=W_i w$. Its fixed coefficients scale as $1/h$,
so its commutator with a smooth multiplier is bounded just as for
the original first differences. Terms multiplying $W_i g$ on the
smooth reference are $O(h^3)$ before an outer difference. On that
reference $W_i(A W_i g)$ is $O(h^6)$ by smooth Taylor expansion.
The nonlinear energy estimate with one outer difference and the
ordered finite-spin realization therefore still apply in the enlarged
norm. The new row restores the standard two-graviton thermal density.
The curved Kasner metric and momentum errors at 12, 24 and 48 nodes
are $3.96\,10^{-6}$, $7.65\,10^{-8}$ and $1.27\,10^{-9}$.
[Canonical nonlinear evolution](scripts/tensor_harmonic_evolution.py)

A second test measures a vacuum loop. Couple a real scalar to the
volume-preserving pair of disjoint shear pulses used above with
continuous Euclidean time. The scalar determinant gives the separated
kernel $+1/(20\pi^2|\tau-\sigma|^5)$ per spatial volume. On the
centered lattice the two shear vertices contain the difference of the
two squared centered spatial momenta. Changing variables near each
corner again produces the factor $(16/11)^3$. With the added temporal-
Hessian-weighted spatial row, its coefficient is independent of this
unit-volume shear. High-energy corners are exponentially suppressed
at nonzero separation. At $h=1/32$ the repaired thermal and scalar
shear ratios to the continuum are $1.00000002$ and $0.99999938$.
Local counterterms do not change the disjoint-pulse response.
[Spectrum and scalar loop](scripts/tensor_graviton_spectrum.py)

## The complete nonzero-mode one-loop weight on a hyperkähler vacuum

Fix a closed connected Riemannian hyperkähler four-manifold. Use the
Einstein action selected above, covariant background de Donder gauge,
its Faddeev–Popov vector determinant, and the usual rotation of the
Gaussian conformal contour. Remove genuine zero modes before taking
determinants. The background is Ricci flat. The vector ghost operator
is the Hodge Laplacian $\Delta_1$; the trace is scalar and the metric
Hessian on tracefree symmetric tensors is
$Lh=\nabla^*\nabla h-2R_{iajb}h^{ab}$. These follow by varying the
Ricci tensor in this gauge and by varying the gauge condition along a
metric Lie derivative. Overall constant field normalizations are fixed
the same way on the backgrounds being compared. This is the full
quadratic metric and ghost calculation in this gauge, extending the
earlier calculation of a single orbit factor. The spectral pairing of
spins on gravitational instantons is an established result.
[Hawking and Pope](https://doi.org/10.1016/0550-3213(78)90073-1)

Choose the orientation so the three parallel Kähler forms span
$\Lambda^2_-$. Then $\Delta_{2-}$ acts as three copies of the scalar
Laplacian. The map $F\otimes J\mapsto FJ$ identifies selfdual
two-forms tensored with those parallel forms with the nine tracefree
symmetric tensors (use the metric to view the forms as endomorphisms).
The two chiralities commute, and their products are symmetric and
tracefree. The rough Laplacian commutes with multiplication by parallel
$J$. The curvature acts only in the opposite chirality, so
$-2R_{iajb}(FJ)^{ab}=(-2R_{iajb}F^{ab})J$ with the free indices
contracted by matrix multiplication on the right. This is the
Weitzenböck curvature term on two-forms in a Ricci-flat background.
Consequently $L$ is equivalent to three copies of $\Delta_{2+}$.
The executable checks the curvature identity on all five independent
components of the chiral Weyl tensor and all nine polarizations.

To count the spectra, use
$D_\pm=(d^*,\sqrt2 P_\pm d):\Omega^1\to\Omega^0\oplus\Omega^2_\pm$.
The identities $d^2=0$ and $P_\pm=(1\pm *)/2$ give
$D_\pm^*D_\pm=\Delta_1$ and
$D_\pm D_\pm^*=\Delta_0\oplus\Delta_{2\pm}$. On every positive
eigenspace $D_\pm/\sqrt\lambda$ is a unitary isomorphism between these
two operators. Thus at each positive eigenvalue of the scalar Laplacian
with multiplicity $m$, the one-form multiplicity is $4m$ and the
active two-form multiplicity is $3m$. There are no unmatched positive
eigenvalues. The metric contributes $-(m+9m)/2$ to the power of that
eigenvalue in $Z$ and the vector ghost contributes $4m$. Therefore

$$
 Z_{\rm Einstein,nz}^{(1)}(g)
  =\frac{\det'\Delta_1}
   {[\det'\Delta_0\,(\det'\Delta_{2+})^3]^{1/2}}
  =(\det'\Delta_0)^{-1}.
$$

A common spectral or zeta regularization respects this identity
eigenvalue by eigenvalue. It holds on curved hyperkähler backgrounds
and keeps arbitrarily high frequencies. Collective-coordinate volumes,
isometries and metric moduli require a separate zero-mode measure.

**A cutoff-independent, metric-dependent quantity.** For two such
metrics $g,g_*$ of equal volume on the same closed manifold, let
$K_g(t)=\mathrm{Tr}\,e^{-t\Delta_0(g)}$. Then

$$
 \log\frac{Z_{\rm nz}^{(1)}(g)}{Z_{\rm nz}^{(1)}(g_*)}
 =\int_0^\infty\frac{K_g(t)-K_{g_*}(t)}{t}\,dt .
$$

At small $t$ the first integrated scalar heat coefficients after
extracting $(4\pi t)^{-2}$ are the volume, zero and
$\int|\mathrm{Riem}|^2/180$ on a Ricci-flat metric. Gauss–Bonnet sets
the last integral before division by $180$ to $32\pi^2\chi$.
The difference of heat traces is $O(t)$ and is exponentially small
at large time after the common zero modes cancel. The relative
weight is independent of covariant vacuum counterterms through four
derivatives. Under a uniform length rescaling by $b$, the separate
zeta-regularized nonzero-mode logarithm changes by
$2(\chi/90-1)\log b$. For K3 this is $-22\log b/15$. This scale
response excludes the metric-modulus and ghost zero-mode factors.

**A local finite-spin limit for that one-loop ratio.** For mass
parameter $M>0$ multiply the relative heat integrand by
$(1-e^{-tM^2})^3$. This is a ratio of integer powers of Gaussian
determinants at squared masses $0,M^2,2M^2,3M^2$. With zero modes
omitted, the corresponding single-eigenvalue logarithm, up to its
overall sign in $Z$, is the third finite difference

$$
 F_M(\lambda)=\log\lambda-3\log(\lambda+M^2)
                  +3\log(\lambda+2M^2)-\log(\lambda+3M^2).
$$

It is bounded in magnitude by $2M^6/\lambda^3$ by the integral form
of a finite difference. Use conforming local finite elements for the
scalar energy and mass on refining shape-regular meshes, dense in
$H^1$, with constants included. The min–max principle bounds the
positive Ritz eigenvalues below by the corresponding continuum
eigenvalues and gives convergence at each fixed index. Since
$\lambda_j$ grows as a positive constant times $j^{1/2}$, the above
bound is summable uniformly in mesh size. Dominated convergence
removes the mesh at fixed $M$. One can equally apply this argument to
the unreduced metric and vector bundles using their nonnegative
operators. For that choice first give all fields a positive mass,
remove the known continuum zero-mode factors after convergence, and
only then take the massless limit. Accidental finite-mesh lifting of
metric moduli does not implement zero-mode removal.

At fixed mesh, two real finite site variables with a local quadratic
stiffness and mass action realize each inverse scalar determinant by
ordinary Gaussian quadrature: let the coordinate level spacing go to
zero and its range to infinity. Positive masses make the Gaussian
tails integrable. For the massless factor take a small positive mass
and remove the explicit constant-mode eigenvalue in mass-normalized
coordinates. The scalar mass matrix normalization cancels in the third
finite difference. All statistical sums in the resulting *ratio* have
positive local Boltzmann weights. The final $M\to\infty$ limit follows
by the integrable heat-trace difference above. Thus the two-background
relative massless vacuum weight has a genuine all-mode one-loop limit
from finite spins in this sector. This uses a specified background
metric, the Einstein Hessian and the gauge measure. It does not derive
them from the original spin ground state.

For a numerical test take the flat tori with side lengths
$(2,1,1,1/2)$ and $(1,1,1,1)$. Poisson resummation at short proper
times gives a continuum log ratio $3.2973224329$. The regulated ratio
at $M=32$ is $3.2972733559$; at $M=64$ it agrees to the digits shown.
Direct massless nearest-neighbor determinants with $12^4,24^4,48^4$
and $96^4$ sites give $3.7550190,3.3917116,3.3201036,3.3029709$.
The numerical geometry is flat; the curved result rests on the
operator and convergence arguments above.
[Curvature identities, finite-spin quadrature and determinant comparison](scripts/tensor_selfdual_determinant.py)

**A curved number even without an explicit K3 metric.** Take any
smooth hyperkähler K3 metric of unit volume and scale it to four
histories of volumes $1,3,2,2$. Comparing the product of the first
two weights with the product of the last two cancels the local
cosmological and curvature-squared terms. All four geometries are
intrinsically curved. Since lengths scale as the fourth root of
volume, the ratio of nonzero-mode weights is exactly
$(4/3)^{11/30}=1.1112476872$. The relative heat-integral and finite-spin
proof just given applies to this combination as well.

If a density on shape moduli is wanted, the choice of density matters.
K3 has no harmonic one-forms and has 19 harmonic two-forms of the
active chirality in our orientation. The tensor-product identification
above gives 57 harmonic tracefree shape deformations; the additional
trace mode changes total volume. On a regular marked shape patch use
the induced DeWitt $L^2$ density on fixed-volume shapes, with the
same dimensionless shape coordinates at each scale. A tangent tensor
becomes $b^2 h$ at $b^2g$. Its norm squared acquires a factor $b^4$
from the volume, the two inverse metrics canceling the two tensor
scales. The 57-dimensional volume element therefore gains $b^{114}$.
Including this Jacobian gives a ratio $(3/4)^{422/15}=0.0003055321$
for the densities in those coordinates. The two numbers refer to
different specified measures. These computations concern a saddle
and its local moduli, and do not integrate over degenerating metrics
or sum over spacetime topologies. [K3 vacuum moduli](https://doi.org/10.1016/0550-3213(78)90073-1)

## How much of the quantum loop is fixed after the tree tests?

The one-loop four-graviton amplitude with all outgoing helicities
positive gives a sharper test than a two-particle probability. In
strictly four-dimensional two-graviton cuts its two trees would each
need two negative helicities. The two cut lines supply only two minus
labels in total across the two trees. Every such cut vanishes. The
Einstein one-loop amplitude in this channel is nevertheless nonzero.

Here is an independent integral check once the dimensionally continued
gravity cut numerator is supplied. In the conventional Einstein
calculation the numerator of the scalar box in this helicity channel
is $\mu^8\mathcal P$ per real state, where $\mu^2$ is the length squared
in the extra loop dimensions and
$\mathcal P=([12][34]/(\langle12\rangle\langle34\rangle))^2$.
The pure-gravity result uses two states. This cut numerator uses
information beyond four-dimensional massless spin trees.
[Bern, Dixon, Perelstein and Rozowsky](https://arxiv.org/abs/hep-th/9811140) ·
[Bern, Kosmopoulos and Zhiboedov, Eq. 2.41](https://arxiv.org/abs/2103.12728)

In $4-2\epsilon$ dimensions, Gaussian integration over the transverse
loop coordinates gives $(-\epsilon)(1-\epsilon)(2-\epsilon)(3-\epsilon)$.
The remaining radial integral supplies $\Gamma(\epsilon-2)$. The product
tends to $-3$. For a massless box with channels $s,t$ the remaining
Feynman parameter integral, omitting the common $(4\pi)^{-2}$, is

$$
 -3\int_{\sum x_i=1,x_i\ge0} (s x_1x_3+t x_2x_4)^2\,d^3x
      =-\frac{2s^2+st+2t^2}{840}.
$$

Summing the three orderings, using $s+t+u=0$ and multiplying by two,
gives $-g^4\mathcal P(s^2+t^2+u^2)/(120(4\pi)^2)$ with the overall
amplitude convention that omits $i$. At a right angle the magnitude
divided by $g^4s^2$ is $1/(1280\pi^2)$.

There is a four-dimensional regulator control for the residual box
moment. In a box with four propagators of heavy mass $M$ and external
momenta in the continuous Euclidean time direction, the Feynman
parameter shift of the loop frequency is exact on a spatial lattice.
Write $D(x)$ for the variance of the four frequency offsets with weights
$x_i$. Expanding $M^8 I_{\rm box}$ in the external momenta, its
fourth-order term is $60M^8\int D(x)^2 d^3x$ times
$\int d^4p/(2\pi)^4(p_0^2+\Omega_h^2+M^2)^{-6}$. In continuum
units the last integral is $1/(320\pi^2M^8)$, giving the magnitude
$3/(16\pi^2)$ multiplying the simplex moment. At $hM=1/32$ the computed
ratios to this coefficient are $3.0775115$ with the centered dispersion
and $0.999999996$ after the corner correction. This tests a shifted
scalar loop at Euclidean external frequencies. It does not measure the
helicity numerator of the original Hamiltonian.
[Exact simplex integrals and massive lattice box](scripts/tensor_rational_box.py)

**A one-loop convergence statement for a specified metric-spin
prescription.** Start from the selected Einstein density and expand
in the metric fluctuation about flat Euclidean space. Use linear de
Donder gauge and its vector Faddeev–Popov determinant. Rotate the
trace for the Gaussian calculation. Give propagators a common mass
$m>0$ temporarily to handle the infrared. Choose the standard flat
minimal quadratic operator with time nearest-neighbor Laplacian and
the repaired spatial symbol above, in each metric and ghost component.
Discretize the interaction jets of the same gauge-fixed action and
ghost variation by bounded-range consistent differences with ordinary
derivative scaling. The action is needed only to the finite Taylor
order contributing to the quantity under consideration. Every cubic
or higher vertex has at most two derivatives. The extra corner row can
be kept purely quadratic here or expanded with its metric prefactor:
$W_i$ is of ultraviolet order one and vanishes on fixed smooth
momenta in the limit. This specifies a Euclidean perturbative
regulator. The ghost weight and contour are additional to the
original spin unitary.

At fixed mesh and finite box all one-loop coefficients are Gaussian
moments of polynomials. Finite metric levels on the rotated real
integration contours converge to these moments by truncating the
Gaussian tails and refining the quadrature. The finite ghost
determinant can be expanded before taking the limit. After the box
limit, Taylor-subtract every one-particle-irreducible one-loop
integrand through fourth order in its external momenta at zero,
using the same mass and momentum routing as in continuum.
**The entire subtracted function converges at every fixed finite
valence.**

Fix bounded external momenta. On the Brillouin zone let $r$ denote
distance to zero in physical momentum units. Each shifted propagator
and its $j$th external derivative are bounded by $C_j(1+r)^{-2-j}$
outside a fixed ball. Differentiate the inverse symbol, whose
denominator is uniformly comparable to $m^2+r^2$, using periodic
distance for momenta crossing the zone boundary. Differentiating
the stencil multipliers in a vertex of order two gives
$C_j(1+r)^{2-j}$. For the explicit trigonometric derivative symbols
of order $a\le2$, $j>a$ costs at most $O(h^{j-a})$, bounded by
$O((1+r)^{a-j})$; lower derivatives have ordinary polynomial growth.
This includes differences on external legs with bounded momenta.
In a one-loop 1PI graph the numbers of vertices and internal lines
coincide. Five derivatives of its integrand are therefore bounded
by $C(1+r)^{-5}$, integrable in four dimensions. Taylor's integral
remainder and dominated convergence prove convergence as the zone
expands. The mass controls all denominators inside the ball.
There are no proper loop subdivergences in these 1PI one-loop graphs.
The argument includes seagull and ghost diagrams.
[Lattice subtraction power counting](https://www-library.desy.de/preparch/desy/postpr/1987/desy87-137.pdf)

Only the local polynomial of external degree at most four is left to
match. At fixed valence it has finitely many coefficients, obtainable
from zero-external-momentum Taylor data in a chosen renormalization
scheme. Sixth-order accurate differences suffice for a local lattice
realization: coefficients grow at most as $O(h^{-4})$ up to logarithms,
and the replacement error at fixed momentum is $O(h^6)$. Choosing
the same finite local terms as continuum makes all one-loop 1PI
functions agree in the limit. One can then remove the auxiliary mass
and continue the common functions wherever the continuum prescription
defines the limit, including infrared-finite helicity combinations.
If local coordinate Ward identities have been restored and lower-
derivative normalizations fixed, the remaining covariant four-
derivative vacuum terms are curvature squares or boundary terms.
In four dimensions Gauss–Bonnet and a Ricci-proportional metric field
redefinition remove them from on-shell vacuum scattering. Within
these matching assumptions the rational amplitude above follows for
this regulator. Automatic restoration of the identities and local
coefficients by the original spin dynamics remains open.
[On-shell one-loop gravity renormalization](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/e/23826/files/2014/11/thooft-and-veltamn.pdf)

**A two-loop condition on the microscopic dynamics.** Sew the rational
all-plus one-loop amplitude to the measured MHV tree. The three-particle
tree-tree cut vanishes here for Einstein gravity because its two
five-point trees require four negative labels between them and the
three cut lines supply only three. The forbidden five-point vertex
prevents using this helicity argument for the unchanged model.
For pure Einstein gravity let $z$ be the cosine between an incoming
beam and the outgoing external axis, and $w$ the cosine between an
intermediate ray and that axis. If $v$ is the cosine between this ray
and the incoming beam, azimuthal averaging gives

$$
 \langle v^2-z^2\rangle_\phi=-(1-w^2)(3z^2-1)/2 .
$$

The subtraction is the numerator evaluated at the soft exchange pole;
the subtracted triangle is ultraviolet convergent. The angular zero
cancels $1/(1-w^2)$ in the spin tree. Stripping the common helicity
phase gives the $s$-channel polynomial
$s^3(3z^2-1)/2=s(s^2-6tu)$. The executable integrates the actual
spin-tree magnitude with the subtracted angular numerator at four
independent $z$ values. The crossed polynomials sum to $-15stu$.
Including the two placements of the loop and the common one-loop
coefficient gives the known pure-gravity prediction (common $i$
stripped)

$$
 \left.\mathcal M_{++++}^{(2)}\right|_{\log\mu_R^2}
       =-\frac{g^6}{4(4\pi)^4}\mathcal P\,stu\,\log\mu_R^2 .
$$

The scale is understood relative to a reference scale. This is a
conditional prediction from lower amplitudes and unitarity. Varying
the Einstein normalization multiplies a vanishing tree in this channel.
A parity-even cubic Weyl-curvature interaction supplies the required
six-derivative structure. Its running does not fix its finite
coefficient at a reference scale. Predicting that coefficient from
microscopic spins requires information beyond the classical equations.
[Spin sewing check](scripts/tensor_unitarity_cut.py) ·
[Bern, Chi, Dixon and Edison](https://doi.org/10.1103/PhysRevD.95.046013)

**A real background that measures the undetermined coefficient.** The
signed-interval regulator can distinguish two completions with the
same preceding classical and one-loop tests. To its effective action
add $\hbar^2\alpha g^2\sum h^4\sqrt{|\det g_h|}\,\mathrm{tr}(W_h^3)$,
using the reconstructed Weyl operator on bivectors and a dimensionless
constant $\alpha$. Here $\hbar$ counts loops in the effective action
and $g$ denotes the gravitational coupling. The term is a local
finite-register function on the regular chart. Its continuum value
and first smooth variation converge by the interval estimates. It
changes neither the classical limit, the one-loop coefficient, nor
the coefficient of the two-loop scale logarithm. It changes a finite
two-loop matching datum.

For the Eguchi–Hanson instanton let $a$ be the bolt radius,
$f=1-a^4/r^4$, and $d\rho=dr/\sqrt f$. The three orbit scale factors
are $r/2,r/2,r\sqrt f/2$. Each radial sectional curvature is
$-d^2a_i/d\rho^2\,/a_i$. Ricci flatness and self-duality give the
three active Weyl eigenvalues as twice these radial sections in the
diagonal invariant frame. They are $(-4,-4,8)a^4/r^6$, with the
convention that a round sphere has positive sectional curvature. The
angular integral of the volume density is $\pi^2r^3$ for the smooth
period of the fiber. Hence

$$
 \int\sqrt g\,\mathrm{tr}(W^3)=\frac{192\pi^2}{7a^2}.
$$

This is the bulk insertion for the two effective actions at fixed
asymptotic geometry. A flat background gives zero. The finite metric
registers can read the insertion locally using their shared-interval
rule. Its value supplies a genuine distinction between candidate
completions having identical lower-order data; it does not determine
which value of $\alpha$ nature chooses.
[Eguchi and Hanson](https://doi.org/10.1016/0003-4916(79)90282-3) ·
[Curved finite-register measurement](scripts/tensor_weyl_coefficient.py)

## What the Yang–Mills construction adds to the gravity test

The Yang–Mills group's October assessment reports a Wightman gauge
theory obtained from the four-dimensional Wilson lattice for simple
compact gauge groups. The ultraviolet limit is taken at fixed volume,
with subsequential extraction at infinite volume. The November
submission additionally matches each finite short-distance order to
one specified perturbative reference with common calibration. The
group reports that identifying that reference in full with conventional
perturbation theory remains under review. The October assessment was
group approved; the November assessment is AI generated under human
supervision. Neither establishes uniqueness of the infinite-volume
limit or a Yang–Mills mass gap.
[October group assessment](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/docs/assessment-1.pdf) ·
[November assessment](https://github.com/yang-mills-group/submissions/blob/923ac56b962c3981c9068f0b47ef47eb6ae3e9d7/docs/assessments/november-4-assessment.pdf)

One result gives a quantitative matter input independent of the
November matching issue. In the specified selected phase the same
stress tensor generates translations with fixed normalization for all
spectator fields. For its centered trace $\Theta$ the checked
separated Euclidean kernel obeys, in the source's reference units,

$$
 \lim_{x\to0,\ x\ne0}|x|^8\log^2(1/|x|)\,
 K_2(x)=\frac{3\,\dim\mathfrak g}{\pi^4},\qquad
 K_2(x)=\langle\Theta(x)\Theta(0)\rangle_c .
$$

This is an actual field of the chosen phase. The source distinguishes
that phase from the mixed periodic-volume table. We use its published
theorem as input and do not assume a mass gap, conventional all-orders
matching or a new joint lattice limit.
[Translation Ward identity](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/docs/examples/TranslationWard-20261028.lean) ·
[Leading trace and phase identification](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/docs/examples/LeadingTrace-20261028.lean)

There is a direct first-order coordinate test for the coupling. For an
external metric variation $\delta h_{\mu\nu}=\partial_\mu\xi_\nu+
\partial_\nu\xi_\mu$, with $\xi_\nu=a_\nu\chi$ constant near one
insertion and zero near every spectator, the response of
$\tfrac12\int h_{\mu\nu}T^{\mu\nu}$ is the source's stress-shell
integral with its opposite sign. By the cited translation identity
its insertion is exactly minus the coordinate derivative of the
central field along $a$. The shift of the insertion cancels it.
Disjoint windows give the sum over several probes. This tests both
the coefficient and sign without evaluating contact terms or requiring
a stress tensor already constructed on arbitrary curved manifolds.

**A separated curvature fluctuation.** Couple the Einstein equation
to this translation-normalized stress tensor, in units $c=\hbar=1$.
At first order in Newton's constant $G_N$, the matter-sourced scalar
curvature satisfies $R_{\rm src}=-8\pi G_N\Theta$ after centering
in flat spacetime. The linearized scalar curvature is invariant under
linearized coordinate changes. The induced connected covariance
therefore obeys

$$
 |x|^8\log^2(1/|x|)\,\langle R_{\rm src}(x)R_{\rm src}(0)\rangle_c
 \longrightarrow \frac{192\,G_N^2\,\dim\mathfrak g}{\pi^2}.
$$

This predicts the coefficient at order $G_N^2$, to all orders in the
Yang–Mills matter dynamics covered by the input. It uses the minimal
Einstein source equation. The operation is extraction of the leading
gravitational coefficient followed by its ultraviolet limit. No claim
is made that an expansion at fixed $G_N$ stays valid above the Planck
scale. For two disjoint compact test supports shrinking together by
a factor $r$, integrating against $f(x/r)g(y/r)$ and multiplying by
$\log^2(1/r)$ gives the same coefficient times
$\int f(u)g(v)|u-v|^{-8}\,d^4u\,d^4v$ by dominated convergence.
These measurements are insensitive to contact counterterms.

**An energy-spectrum prediction.** Take a real smooth compact spatial
weight $f$, set $H(z)=\int f(y)f(y+z)d^3y$, and consider positive
Euclidean time $t$. The separated correlator
$B_f(t)=\int H(z)K_2(t,z)d^3z$ satisfies

$$
 B_f(t)\sim\frac{3\,\dim\mathfrak g}{8\pi^2}\,
       \frac{\|f\|_2^2}{t^5\log^2(1/t)} .
$$

To prove it, split the integral at $|z|=\sqrt t$ in reference units.
Outside that ball and inside a fixed small radius, the trace law gives
an upper bound of order $|z|^{-8}$. Its contribution after multiplication
by $t^5\log^2(1/t)$ tends to zero. Farther out, separated smoothness
on the compact integration support suffices. Inside the ball put
$z=t u$. The ratio of logarithms is bounded uniformly there and
tends to one at fixed $u$. Dominated convergence gives $H(0)=\|f\|^2$
times $\int_{\mathbb R^3}(1+|u|^2)^{-4}\,d^3u=\pi^2/8$.

Reflection positivity and the positive-energy reconstruction give
$B_f(t)=\int e^{-tE}d\nu_f(E)$ for $t>0$ with positive spectral
measure. This statement can use positive-time regularizations of the
spatially smeared field; it does not require a finite-norm sharp-time
state. Rescale the measure by $\log^2 L\,L^{-5}d\nu_f(Lx)$.
Its Laplace transform tends to $A s^{-5}$ for every $s>0$, with
$A=3\,\dim\mathfrak g\,\|f\|^2/(8\pi^2)$. Exponential weighting at
$s=1$ gives finite measures whose Laplace transforms converge to
those of $A e^{-x}x^4 dx/24$. The Laplace continuity theorem and
absence of endpoint atoms then give the cumulative coefficient
$A/120$ on $[0,1]$. For the induced curvature source this yields

$$
 \nu_{R,f}([0,E])\sim
 \frac{G_N^2\dim\mathfrak g}{5}\,\|f\|_2^2
       \frac{E^5}{\log^2 E}
 \quad\text{at leading gravitational order}.
$$

The coefficient becomes $3G_N^2/5$ for $SU(2)$ and $8G_N^2/5$ for
$SU(3)$ before the spatial norm. This is a high-energy *integrated*
weight. It is compatible with several different low-energy spectra.
[Downstream limit and coefficient identities](UnifiedTheory/Audit/KFTensorYMResponse.lean)

**Reconstructing the metric response in the matter Hilbert space.**
There is a stronger statement than the scalar correlation test.
Write $\rho(ds)$ for the positive Källén–Lehmann measure of the
centered trace, with $s$ invariant mass squared and the free Euclidean
kernel normalized as $(-\Delta+s)^{-1}$. In this convention the
Wilson trace law implies

$$
 \rho([0,S])\sim\frac{\dim\mathfrak g}{48\pi^2}
                   \frac{S^3}{\log^2 S}.
$$

For the proof let $C=3\dim\mathfrak g/\pi^4$ and
$L(t)=\int e^{-ts}d\rho(s)$. The free heat representation and
positivity give, without a coincident-point extension,

$$
 K_2(\sqrt x)=\frac1{4\pi^2}\int_0^\infty e^{-xu}L(1/(4u))\,du .
$$

Here $K_2(\sqrt x)$ denotes the radial kernel at distance $\sqrt x$.
The logarithm of the distance gives $K_2(\sqrt x)\sim
4C x^{-4}/\log^2(1/x)$. Applying the positive Laplace scaling
argument above with exponent four gives
$\int_0^U L(1/(4u))du\sim16\pi^2 C U^4/(24\log^2 U)$.
The integrand is monotone increasing. Bounding it by the secant
slopes on $[U,(1+\epsilon)U]$ and $[(1-\epsilon)U,U]$, then taking
$\epsilon\to0$, gives
$L(t)\sim(\pi^2 C/24)t^{-3}/\log^2(1/t)$. Applying the same Laplace
argument with exponent three gives the claimed invariant-mass
coefficient. In particular the annulus $[S,2S]$ has strictly positive
trace spectral weight at all sufficiently large $S$. This conclusion
uses the nonperturbative short-distance input and spectral positivity.

On any compact momentum patch strictly inside the forward timelike
cone, the multiplier $1/p^2$ is smooth and bounded. Apply it to the
translation-normalized conserved stress field in the very same
Yang–Mills Hilbert space. More precisely each test supported in such
a patch is multiplied in momentum space before applying the smeared
field to the vacuum. With signature $(-,+,+,+)$ put

$$
 \bar h_{\mu\nu}(p)=\frac{2\kappa}{p^2}T_{\mu\nu}(p),\qquad
 h_{\mu\nu}=\bar h_{\mu\nu}-\tfrac12\eta_{\mu\nu}\bar h^\alpha{}_\alpha,
 \qquad \kappa=8\pi G_N .
$$

Then $p^\mu\bar h_{\mu\nu}=0$ by conservation. The Fourier linearized
Einstein tensor is $p^2\bar h_{\mu\nu}/2$ on this gauge slice.
Consequently the full ten-component response equals $\kappa T_{\mu\nu}$
as a smeared-field vector identity on the patch, and its scalar curvature
is $-\kappa\Theta$. Spectral positivity and the annulus result ensure
there are nonempty trace-sensitive timelike patches. In particular the
curvature's invariant spectral weight there has cumulative asymptotic
coefficient $4G_N^2\dim\mathfrak g/3$ multiplying $S^3/\log^2 S$ for
the induced trace field. This constructs the particular linear response
on the existing matter space. A freely propagating graviton lies on
$p^2=0$, precisely where this inversion cannot determine a field.
No inverse on the light cone, causal boundary condition for a global
metric, or nonlinear operator product is supplied by this construction.
[Selected-phase field reconstruction](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/docs/examples/OctoberChain.lean) ·
[Exact spectral normalization and tensor reconstruction](scripts/tensor_wilson_source.py)

**An independent test of the joint spin theory.** In one and the same
positive-energy vacuum prepare a positive-time real smear of curvature
and of the centered stress trace, and form their reflection Gram entries
$r=\|R_f\Omega\|^2$, $y=\|\Theta_f\Omega\|^2$ and
$b=\mathrm{Re}\langle R_f\Omega,\Theta_f\Omega\rangle$. For $y>0$,

$$
 \|(R_f+k\Theta_f)\Omega\|^2
  =\frac{ry-b^2}{y}+y(k+b/y)^2 .
$$

The optimal coupling from these data is $-b/y$. The particle-source
interpretation requires a zero residual and the same coefficient
$8\pi G_N$ across smears at the stated linear order. Matching the two
separate autocorrelations cannot establish this: an independent copy
of the centered Yang–Mills field, rescaled as curvature, gives even
the correct curvature autocorrelation but has $b=0$. The linked
theorem provides $y$ for the matter theory; obtaining $b$ and $r$ from
a common spin construction is an independent physical requirement.

Even knowing all separated flat-space Yang–Mills correlators leaves
the pure metric action ambiguous. Add
$\alpha\int\sqrt g\,\mathrm{tr}(W^3)$ to an external-source effective
action. Its flat first variation vanishes, and its higher flat
variations are distributions supported where the differentiated
metric sources coincide. It has no mixed derivatives with matter
sources. Every separated matter test above and the stress-shell
normalization survive this change, yet the Eguchi–Hanson bulk action
changes by $192\pi^2\alpha/(7a^2)$. The same separation issue leaves
the Einstein kinetic normalization undetermined by matter correlators
alone. This gives an explicit limit on what a gauge-theory submission
can determine about quantum gravity.

The same translation identity obstructs a tempting identification.
If an ordinary massless helicity-two one-particle state in this
Minkowski matter theory carried its translation energy, a forward
matrix element of $T^{0\nu}$ would have to generate its momentum.
For distinct noncollinear equal-helicity null momenta, pass to the
frame in which they are back-to-back. Rotation about their common
axis gives the matrix element weight of magnitude four, while a
Lorentz-covariant rank-two local tensor has weights only up to two.
Every component therefore vanishes there and, by covariance, for
all such transfers. Under the usual particle and forward-matrix-element
hypotheses this contradicts the translation normalization. This is
the Weinberg–Witten obstruction to identifying a matter bound state
as the graviton. A dynamical metric has different gauge structure.
The Wilson theory supplies a normalized matter source for the gravity
test, while deriving the metric and its quantum measure remains a
separate obligation. [Weinberg and Witten](https://doi.org/10.1016/0370-2693(80)90212-9)

**A finite-resolution tidal test near the light cone.** On a smooth
momentum patch choose a unit spatial transverse traceless polarization
$e$, write $k=|\mathbf p|>0$, $s=(p^0)^2-k^2$, and set
$C_e=e^{ij}C_{0i0j}$. The linear Einstein response has
$C_e=-\kappa(k^2+s/2)T_e/s$ for $s>0$ by the Ricci and Weyl symbols.
In the conserved stress two-point function write $\rho_2$ for the
coefficient of the unit spin-two projector and $\rho_\Theta$ for the
trace measure. Omitting the common positive mass-shell measure,
$W_{T_eT_e}=d\rho_2$ and
$W_{00,00}=(k^4/s^2)(2d\rho_2/3+d\rho_\Theta/9)$.
These follow by using the transverse tensor
$P_{\mu\nu}=\eta_{\mu\nu}+p_\mu p_\nu/s$ in the rest-frame spin
projectors. Both coefficients are positive. Consequently, for the
same test smear $f$, $k\ge k_0>0$ and $B=\{0<s\le\delta\}$,

$$
 W_{C_eC_e}^{\rm src}(B;f)
 \le \tfrac32\kappa^2(1+\delta/(2k_0^2))^2 W_{00,00}(B;f).
$$

The right side vanishes as $\delta\downarrow0$ by continuity from
above of the locally finite smeared stress measure. This controls
unresolved timelike tidal weight even if arbitrarily light matter
states exist. An allowed null matrix element of a conserved positive
symmetric stress tensor has polarization $p_\mu p_\nu$ and produces
zero transverse traceless Weyl response in a conformal particular
solution. Thus a measured atom in this tidal polarization would test
homogeneous metric degrees of freedom. The argument assumes the
linear Einstein source equation in the chosen state. The spin
Hamiltonian has its own independent tidal calculation.
[Stress spectral decomposition](https://arxiv.org/abs/2012.08538) ·
[Null polarization restriction](https://doi.org/10.1007/JHEP02(2023)151) ·
[Scalar bound in Lean](UnifiedTheory/Audit/KFTensorYMResponse.lean) ·
[Ground-state tidal weight of the free spin model](TENSOR_WAVE_VOLUME_LIMIT.md#the-linear-metric-coordinate-and-its-response-to-a-force)
