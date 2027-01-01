# Static stress of the gapless Weyl lattice vacuum

Use the same two-band nearest-neighbor model and occupied sea as in
[the ball modular benchmark](SHORT_BOND_MODULAR_RESPONSE.md). The following
calculation gives a force on independent conformal geometry coordinates,
and an exact obstruction to obtaining the spatial Einstein energy from
one natural local coupling. It also compares two ultraviolet orderings
which agree in their flat predictions and first lapse insertions.

## Microscopic stress and its positive gradient term

The cubic torus has lattice spacing \(h\), an even number \(L\) of sites
per axis and antiperiodic boundary conditions on the first axis. The
matrix symbol is \(D(k)=\sigma\cdot s(k)/h\), \(s_j(k)=\sin k_j\).
All negative modes are filled. The twist removes exact zero modes, and
the thermodynamic limit contains the usual eight Weyl cones.

Take the smooth static metric \(ds^2=-e^{2n(x)}dt^2+e^{2u(x)}dx^2\),
with lapse \(N=e^n\). In the flat coordinate measure, the continuum
spatial Dirac operator for \(g_{ij}=e^{2u}\delta_{ij}\) is
\(e^{-u/2}D_{\rm flat}e^{-u/2}\). Indeed, in the physical volume
measure it is \(e^{-2u}D_{\rm flat}e^u\), and the unitary change of
measure multiplies a spinor by \(e^{3u/2}\). Hermitian lapse coupling
adds one factor of \(\sqrt N\) at either end. The identity
\(\sqrt N D\sqrt N=\{N,D\}/2\) holds for a continuum first-order
operator. The nearest-neighbor finite implementation chosen here is
\[
 H_A=S D_h S,\qquad S_{xx}=\exp[(n_x-u_x)/2].
\]
This is an extension of the fixed flat model with no curvature term in
the matrix. [Conformal Dirac transformation, Proposition 2.1](https://ammann.app.uni-regensburg.de/preprints/comin/comin.pdf).

For \(P=\mathbf1_{(-\infty,0)}(H_A)\), the total vacuum energy is
\(E=\operatorname{Tr}PH_A\). Congruence by an invertible positive
diagonal preserves the number of occupied modes. Write \(f=\delta n-\delta u\)
as a diagonal matrix repeated on both orbitals. The exact finite response is
\[
 \delta E = \operatorname{Tr}\big(P\{f,H_A\}/2\big)
          = \sum_x f_x\,\operatorname{tr}_{\rm spin}(H_AP)_{xx}.
 \tag{1}
\]
For a genuinely dynamical shape \(b,P_b\), minimally take the total
Hamiltonian \(H_{\rm geometry}(b,P_b)+d\Gamma(H_A(b))\). The force term
from the matter sector in \(\dot P_b\) is \(-d\Gamma(\partial_bH_A)\);
in the instantaneous sea this gives minus (1). This is a static
response, also equal to the initial force in a prepared sea at fixed
shape. Time-dependent motion of a gapless sea requires a separate
analysis. For homogeneous \(u,n\), \(E=e^{n-u}E_0\); with a fixed number
of coordinate cells its unrenormalized pressure obeys \(p=\rho/3\).

There is a positive spatial stiffness even in this model. For
\(H(t)=e^{tf/2}H_Ae^{tf/2}\) let \(a<0<b\) denote occupied and
unoccupied eigenvalues at zero. Then
\[
 E''(0)-\operatorname{Tr}(P H_A f^2)
   =2\sum_{a<0<b}{|a|b\over |a|+b}\,|f_{ab}|^2\ge0.
 \tag{2}
\]
In degenerate eigenspaces the squared matrix elements are summed over
orthonormal bases. To prove (2), the second variation of the negative
trace is \(\operatorname{Tr}P H''-
2\sum_{a<0<b}|H'_{ab}|^2/(b-a)\). The matrix derivative contributes
\((a+b)f_{ab}/2\). Subtracting \(\operatorname{Tr}P H_A f^2\) from the
diagonal term gives \(\frac12\sum_{a<0<b}(b-a)|f_{ab}|^2\), since the
occupied-occupied contributions cancel by interchange. Combining terms
gives the formula.

At the flat background take \(f\) to be a cosine varying along the
first axis, with a fixed nonzero physical wave number. The overlap of the
two opposite bands at momenta \(k,k+q\) is
\((1-\hat s(k)\cdot\hat s(k+q))/2\) in squared norm. Equation (2) gives
in a fixed physical periodic box as \(h\to0\)
\[
 h^2\big[E''(0)-E_0\langle f^2\rangle\big]\ \longrightarrow\
 C\int|\nabla f|^2dx,\qquad
 C={1\over4}\int_{[-\pi,\pi]^3}
 {\cos^2 k_1(1-\hat s_1^2)\over |s|}
 {d^3k\over(2\pi)^3}>0 .
 \tag{3}
\]
Here \(\langle f^2\rangle\) is the site average. Taylor expansion of the
overlap gives (3) away from the nodes. After division by \(q^2\) the
integrand of the exact band sum is bounded by \(C'/|s(k)|\): use
\(|\hat s-\hat s'|\le2|s-s'|/\max(|s|,|s'|)\).
The twisted grid sum over distance less than \(r\) from the nodes is
then \(O(r^2+L^{-2})\) after division by the number of sites. This
justifies the limit across the gapless points. Cubic symmetry and
translation orthogonality give the same coefficient for finite sums
of fixed Fourier modes. The geometric variable in (3) is \(f=\delta n-
\delta u\), the variation of the logarithm of coordinate light speed.

## A four-derivative response independent of the local ordering ambiguity

In the thermodynamic limit, take unit lattice spacing and momentum
\(q\hat e_1\). Per squared Fourier amplitude and unit volume, the
subtracted Hessian (2) has kernel
\[
 \chi(q)=\int_{\rm BZ}
 \frac{|s_-|\,|s_+|-s_-\cdot s_+}{|s_-|+|s_+|}
 \frac{d^3 k}{(2\pi)^3},\qquad s_\pm=\sin(k\pm q\hat e_1/2).
\]
The small-momentum expansion contains
\[
 \chi(q)=Cq^2-\frac{q^4}{30\pi^2}\log(1/|q|)
          +Bq^4+O(q^6\log(1/|q|)).
 \tag{6}
\]
The scale in the logarithm can be absorbed into \(B\). The coefficient
of the logarithm counts eight cones and survives shifts of the analytic
quadratic and quartic response.

For one linearized cone put \(r_\pm=|k\pm q\hat e_1/2|\). Prolate
spheroidal coordinates \(\xi=(r_++r_-)/|q|\) and
\(\eta=(r_+-r_-)/|q|\) give the kernel
\(|q|(1-\eta^2)/(2\xi)\) and Jacobian
\(|q|^3(\xi^2-\eta^2)/8\). Integrating exactly to the spheroidal cutoff
\(r_++r_-\le2\Lambda\) yields
\[
 \chi_{\rm cone}(q)=\frac{\Lambda^2q^2}{24\pi^2}
         -\frac{q^4}{96\pi^2}
         -\frac{q^4}{240\pi^2}\log\frac{2\Lambda}{|q|}.
\]
Replacing the spheroidal cutoff by a fixed ball changes analytic terms
at its regular outer boundary.

To control the lattice correction, take disjoint small fixed balls
about the eight nodes. The integral of the complement is even analytic
in \(q\). In a ball write \(r=|k-k_0|\), \(\omega=(k-k_0)/r\).
For \(r\ge2|q|\) the difference of the lattice and linear kernels is
\(r^3 G(r,\omega,q/r)\) with uniformly bounded first six derivatives
in its last argument. This follows from
\(\sin(rw)/r=w+O(r^2)\) with derivatives on the compact region where
both shifted vectors stay away from zero. After reflecting coordinates
for a node's chirality, \(G\) is even in \(q/r\) and vanishes at zero.
Its quadratic and quartic terms are \(O(q^2r)\) and \(O(q^4/r)\).
Their radial integrals are finite at the origin. The remainder integrates
to \(O(q^6\log(1/|q|))\). On \(r<2|q|\) the integrated difference is
\(O(q^6)\): each vector changes by \(O(|q|^3)\) and the kernel
\((|a||b|-a\cdot b)/(|a|+|b|)\) is jointly Lipschitz, as follows by
bounding its first derivatives off the zeros and using continuity.
These estimates establish (6).

In particular the combination
\[
 \frac{\chi(4q)-20\chi(2q)+64\chi(q)}{192q^4\log2}
 \longrightarrow {1\over30\pi^2}.
\]
It cancels both unknown analytic coefficients. Direct Brillouin-zone
quadrature at \(q=.12,.06,.03,.015,.0075\) gives \(0.00360752,\,
0.00345747,\,0.00340273,\,0.00338502,\,0.00337961\), converging to
\(0.00337737\). The alternative endpoint orderings below add an
analytic nearest-neighbor contact about flat space and leave this
logarithm unchanged. It is a four-derivative response of the gapless
sea, distinct from the two-derivative Einstein term.

## An invisible metric deformation at fixed four-volume

Choose \(n=u\). Then \(H_A=D_h\) for every spatial profile \(u\), so the
entire finite microscopic evolution, the filled state and every
fixed-site modular observable are identical to their flat values.
An entropy measurement in a region whose *site set* changes with its
proper radius is a different observable.

The three-dimensional Einstein potential, per unit coordinate time, is
\[
 I[n,u]=\int N\sqrt g\,R_3\,dx
       =\int e^{n+u}(2|\nabla u|^2+4\nabla n\cdot\nabla u)\,dx .
 \tag{4}
\]
This follows from \(R_3=e^{-2u}(-4\Delta u-2|\nabla u|^2)\) by periodic
integration by parts. At \(n=u\) it is \(6\int e^{2u}|\nabla u|^2dx>0\)
whenever \(u\) is nonconstant. Choosing
\(u=af-\tfrac14\log\langle e^{4af}\rangle_{\rm coordinate}\) holds
\(\int N\sqrt g\,dx\) fixed as well. The Hessian of (4) along this family
at zero is \(12\int|\nabla f|^2 dx\). Thus subtracting any cosmological
term cannot turn this sea energy into a nonzero multiple of (4).
Even after subtraction of the local homogeneous term in (2), the
quadratic gradient response has a pure lapse term and the wrong relative
coframe-lapse coupling for (4). These statements concern the raw
coordinate-regulated sea; additional geometric terms could cancel them.

## Lapse ordering changes the finite response

Another nearest-neighbor implementation of precisely the same continuum
operator is \(H_B=e^{-u/2}\{e^n,D_h\}e^{-u/2}/2\). It equals \(H_A\)
at every constant lapse, including on all curved coframes in this
family, and has the same first lapse variation at \(n=0\). On \(n=u=tf\),
its \(ij\) bond is that of \(D_h\) times
\(\cosh[t(f_i-f_j)/2]\), so \(H'_B(0)=0\). For
\(H_\theta=(1-\theta)H_A+\theta H_B\) the exact occupied energy Hessian
is therefore
\[
 E_\theta''(0)=-{\theta\over4h}\sum_{x,j}c_{j,L}
                  (f_{x+\hat j}-f_x)^2,\qquad
 c_{j,L}=L^{-3}\sum_k{\sin^2 k_j\over|s(k)|}.
 \tag{5}
\]
Indeed \(-c_{j,L}/h\) is the mean occupied energy per directed positive
axis bond including its Hermitian conjugate; this follows by
differentiating its direction's hopping strength. Antiperiodicity can
be placed uniformly around the first axis by a gauge change.
The coefficients have the same strictly positive continuum zone limit.
This gives a continuously variable cutoff-squared contact response
without changing the flat Weyl theory or its first source insertions.
The two orderings specifically differ by a lapse-gradient term; a
measurement along \(n=u\) alone cannot identify a covariant Newton
coefficient in the presence of that independent term.

## A covariant regulator is extra physical input

A comparison using a different definition of the ultraviolet vacuum
exhibits the distinction. For the parity-even determinant of one complex
continuum Weyl field with hard proper-time lower cutoff \(\Lambda^{-2}\),
the effective Euclidean action uses \(+\frac12\int ds\,\operatorname{Tr}
e^{-s D^2}/s\) with chiral rank two. The Lichnerowicz endomorphism is
\(R_4/4\), giving the local curvature heat coefficient
\(2(R_4/6-R_4/4)=-R_4/6\). With the factor \((4\pi s)^{-2}\) the quadratic
divergence is
\[
 W_{\rm Ricci}=-{\Lambda^2\over192\pi^2}\int\sqrt{g_4} R_4\,d^4x
 \quad\text{per complex Weyl species.}
\]
For smooth closed static spatial geometry,
\(\sqrt{g_4}R_4=N\sqrt g R_3-2\sqrt g\,\Delta_g N\), so this contribution
per time interval is proportional to (4). A smooth cutoff profile
\(C(s\Lambda^2)\) replaces the leading coefficient by the corresponding
moment \(\int_0^\infty C(v)v^{-2}dv\); a local bare Einstein term shifts
the total by its independent coefficient. Doublers must be counted if
they survive the chosen prescription. A cutoff fixed in proper units
changes which modes count as the geometry varies. This proper-time
calculation does not follow from the finite fixed-site sea energy and
does not supply a prediction of Newton's constant from its modular data.
[Visser, proper-time induced action and renormalization](https://arxiv.org/abs/gr-qc/0204062).

## Verification

An independent \(128\times128\) finite-matrix calculation gives source
derivatives \(-1.57874560,+1.57874560\) in the clock and coframe
directions, versus \(-1.57874515\) for the clock from (1). The subtracted
Hessian is 5.5007949 versus the interband sum 5.5007968. At the symmetric
ordering the diagonal coframe-clock Hessian is zero; at the endpoint
ordering it is \(-5.5426732\) versus \(-5.5426728\) from (5).
The \(64^3\) optical stiffness quotient is 0.0993289 versus 0.0993195
from direct zone quadrature. On the fixed-volume family \(f=\cos z\),
\(a=.31\), the mean integrand of (4) is 0.253484901 and the \(A\)-sea
Hamiltonian remains exactly flat.
[Executable checks](scripts/tensor_weyl_sea_coframe_response.py).

## Independent quantum position variables at fixed coupling

For the additional on-site oscillator model of §204 write
\(H=H_{\rm osc}+V\), with \(H_{\rm osc}\) shifted to have ground energy
zero, \(V=d\Gamma(s h s)\), \(s_i=1-\lambda\tanh U_i\), and \(h_{ii}=0\).
The ground oscillator Gaussians are independent and even. If \(P\) projects
onto their product, leaving all matter states, then at *any* finite real
\(\lambda\)
\[
 PVP=P\,d\Gamma(h),\qquad
 P F_\beta P=2\lambda c\,P\,d\Gamma(\{\beta,h\}/2),\qquad
 F_\beta=\sum_i\beta_i M_i(\ddot U_i+\Omega_i^2U_i).
\]
Indeed \(F_\beta=-\sum_i\beta_i\partial_{U_i}V\) by the oscillator
Heisenberg equations. For \(i\ne j\), \(\langle s_i s_j\rangle=1\) and
\(\langle\operatorname{sech}^2U_i\,s_j\rangle=c_i\). Equal \(M_i\Omega_i\)
make all \(c_i=c\). With unequal widths use the weights \(\beta_i c_i\).

At a fixed finite matter mesh let \(B\ge\|V\|\) and \(g>0\) be the gap
of the simple filled ground of \(d\Gamma(h)\). The \(1-P\) block starts
above \(\Omega_{\min}-B\). A bare product ground with energy \(e_0\) is a
trial state. At energy \(E\le e_0\) the Schur-complement correction on
\(P\) has norm at most \(B^2/(\Omega_{\min}-B-e_0)\). The complementary
ground-state component has norm at most \(B/(\Omega_{\min}-B-e_0)\).
Consequently the interacting ground approaches the product ground at
fixed \(\lambda\) as \(\Omega_{\min}\to\infty\), with the projected excited
component bounded by \(B^2/[g(\Omega_{\min}-B-e_0)]\). These estimates
also bound errors of bounded normalized occupation-filter responses.
In particular the derivative in the normalized state
\(\exp(\eta n_f/2)\Psi/\|\exp(\eta n_f/2)\Psi\|\), applied to
\(F_\beta/(2\lambda c)\), tends to the ordinary weighted-hopping
derivative for any fixed nonzero \(\lambda\) and common \(c>0\).

The finite-strength triangle check uses \(\lambda=.6\), fixed
\(M_i\Omega_i=1.6\), and oscillator frequency multiples \(64,128,256\).
The measured normalized nested-commutator responses are
\(-.11163724,-.11146056,-.11137223\) against the independent
weighted-hopping response \(-.11128390\). At fixed frequencies, the
distinct weak-coupling check at \(\lambda=.08,.04,.02\) gives
\(-.11164439,-.11137406,-.11130646\). The finite-strength limit pushes
geometric excitations to infinite frequency, freezing geometric motion
at finite observation frequencies. These static results leave the
finite-frequency retarded dynamics to a separate calculation.
[Microscopic oscillator and hopping test](scripts/tensor_singlet_mixed_force.py).

## A three-mass test of the full static conformal Dirac Hamiltonian

Put four orbitals at each lattice site. Let \(D_a(k)=\alpha\cdot s(k)\), \(s_i=\sin(ak_i)/a\), and \(\beta\) a fourth anticommuting generator. Fill every negative level of the *physical one-particle Hamiltonian*
\[
 H=e^{f/2}(D_a+m e^u\beta)e^{f/2},\qquad f=n-u .
\]
This is the minimally coupled static conformal coframe with spatial metric \(e^{2u}\delta\) and proper lapse \(e^n\), using the specified endpoint hopping. All three comparator Hamiltonians have positive masses. Work in \(c=\hbar=1\) units and compare the energy per physical coordinate volume. At fixed \(m>0,a>0\) take the thermodynamic limit and subtract the Hessian for a uniform source from that for a same-rms Fourier source with spatial transfer \(q\hat z\). Take the coefficient of \(q^2\) at \(q=0\). Write the resulting Hessian matrix as \(K(m,a)\). It is the second derivative of energy, so the quadratic energy carries the usual factor of one half.

**Exact band calculation.** Use \(s_\pm=s(k\pm q\hat z/2)\), \(r_\pm=(|s_\pm|^2+m^2)^{1/2}\), \(\nu=r_++r_-\), \(\delta=r_+-r_-\). In variables \((f,u)\) the first insertions are an energy anticommutator and the mass vertex \(m\beta\). Taking traces of the rank-two Dirac band projectors gives these finite-transfer expressions before extracting \(q^2\):
\[
 \begin{split}
 H_{ff}(q)-H_{ff}(0)&=\int \frac{2(r_-r_+-s_-\cdot s_+-m^2)}{\nu},\\
 H_{fu}(q)-H_{fu}(0)&=\int \frac{m^2\delta^2}{\nu r_-r_+},\\
 H_{uu}(q)-H_{uu}(0)&=-2m^2\int \left[
 \frac{1+(s_-\cdot s_+-m^2)/(r_-r_+)}{\nu}
 -\frac{|s|^2}{r^3}\right],
 \end{split}
\]
where \(r=(|s|^2+m^2)^{1/2}\) and \(\int\) denotes the full physical Brillouin-zone measure \(d^3k/(2\pi)^3\). For \(ff\) the exact congruence identity (2) includes the second derivative of the hopping. Using only intermediate particle–hole states would miss part of it. For the mixed entry the relevant spin trace is \(m(1/r_+-1/r_-)\). Multiplying by the anticommutator factor \(\delta/2\), the mass vertex and the two time orders divided by the excitation energy gives the positive displayed kernel. The mixed and mass–mass direct second derivatives are onsite \(m\beta\) insertions and cancel at equal source rms.

In the linear continuum cone put \(r=(p^2+m^2)^{1/2}\). After taking the \(q^2\) coefficient and averaging the directions of \(p\), the three integrands are respectively
\[
 \frac{1}{2r}-\frac{p^2}{6r^3},\qquad
 \frac{m^2p^2}{6r^5},\qquad
 m^2\left[\frac{11p^2}{12r^5}-\frac{5p^4}{12r^7}\right].
\]
With measure \(p^2dp/(2\pi^2)\), the first integral through \(\Lambda\) is exactly \(\Lambda^3/(12\pi^2\sqrt{\Lambda^2+m^2})\). There is no logarithm in the pure congruence channel. On the *actual lattice* its Hessian integrand is \((|\partial_zs|^2-(\partial_zr)^2)/(2r)\). Integrating \(\partial_z^2r\) by parts around the zone leaves exactly \((a^2/2)\int s_z^2/r\), isolating its regulator contribution. In the mixed and mass–mass channels the coefficients of \(m^2\log(\Lambda/m)\) per four-component cone are \(1/(12\pi^2)\) and \(1/(4\pi^2)\).

For the three-mass difference the per-cone logarithms suffice despite the hard spatial cutoff. In each small nodal cube change from dimensionless angle to \(y_i=\sin(ak_i)\) with the appropriate corner signs, and put \(t=(am)^2\). The Jacobian differs from one by \(O(|y|^2)\). The velocity factors from differentiating the sine and the velocity derivatives entering the squared-energy response differ from their cone expressions by the same relative power in the dimensionless expansion (in particular \(\partial_z^2 y_z=-y_z\) in angle coordinates). Directly differentiating the displayed band integrands shows the local lattice-minus-cone error has second mass derivative bounded by \(C|y|^2/(|y|^2+t)^{5/2}\), where the derivative is with respect to \(t\). The weights \((4,-5,1)\) at squared masses \((t,4t,16t)\) cancel the constant and linear Taylor terms. Taylor's integral remainder around \(t>0\) bounds the integrated dimensionless nodal error by \(O(t^2[1+|\log t|])\). Outside fixed nodal balls smoothness gives \(O(t^2)\). Both errors vanish after division by \(t\). All eight nodes give the same answer. This reasoning includes the nonlinear endpoint hopping from the outset.

Define \(\mathcal D K=[K(4m,a)-5K(2m,a)+4K(m,a)]/(12m^2\log 2)\). This sends the term \(m^2\log(\Lambda/m)\) to \(-1\). The eight-cone limit, in the two sets of variables, is
\[
 \lim_{a\to0}\mathcal D K_{(f,u)}
 =-\frac{2}{3\pi^2}\begin{pmatrix}0&1\\1&3\end{pmatrix},
 \qquad
 \lim_{a\to0}\mathcal D K_{(n,u)}
 =-\frac{2}{3\pi^2}\begin{pmatrix}0&1\\1&1\end{pmatrix}.
\]
Indeed on a periodic static conformal slice
\(\int N\sqrt q\,R^{(3)}=\int e^{n+u}[-4\Delta u-2|\nabla u|^2]\).
Its quadratic energy is \(\int(4\nabla n\cdot\nabla u+2|\nabla u|^2)\). The measured three-mass coefficient multiplying this invariant is therefore \(-1/(6\pi^2)\). Compared with the independently obtained eight-cone planar-area entropy difference \(2/(3\pi)\) in the same mass-combination convention, the ratio is \(-1/(4\pi)\). A single unsubtracted mass retains noncovariant regulator terms. The calculation tests static conformal variations and a mass difference, leaving the absolute Newton constant and the dynamical tensor response undetermined. [Planar mass-subtracted entropy calculation](scripts/tensor_dirac_subleading_entropy.py) · [Field-theory analysis of entropy-area and Newton-coupling terms](https://arxiv.org/abs/1412.6522)

Direct diagonalization of the full 56-by-56 native Hamiltonian in a transverse momentum fiber gives finite-transfer differences \((0.20981424,0.01657255,0.06976988)\), independently matching the three band formulas. A full-zone quadrature of their two-derivative coefficients at \(am=.0009375\) gives \((0.000003270,-0.067544823,-0.202642126)\) in \((f,u)\) order, within \(3.3\times10^{-6}\) of the limiting triplet. [Finite Hamiltonian and full-zone checks](scripts/tensor_dirac_conformal_hessian.py)

## What the statically cancelling vacuum measures in time

Take two independently filled fermion copies of a finite invertible Hermitian energy matrix \(D\). Couple the same classical source to a real oscillator register with unit kinetic mass and stiffness \(D_{\mathbb R}^2\), where \(D_{\mathbb R}\) is the realification of \(D\). Their summed static ground energy is \(\operatorname{Tr}D\), identically zero for the traceless native Dirac Hamiltonian on any static geometry. The following response also applies to inhomogeneous backgrounds and noncommuting perturbations. [Real oscillator construction](DIRAC_SQUARED_OSCILLATOR_VACUUM.md)

Write \(e_i\) for the eigenvalues of \(D\), \(r_i=|e_i|\), \(V=\partial_\sigma D\), and \(s_{ij}=r_i+r_j\). For a Euclidean frequency \(\nu\), set \(I(\nu)=[\Gamma(i\nu)-\Gamma(0)]/\nu^2\), with \(I(0)\) defined by continuity. The diagonal ground-state response of this combined system is exactly
\[
 I(\nu)=\frac12\sum_{ij}\frac{|V_{ij}|^2\,s_{ij}}{r_i r_j(s_{ij}^2+\nu^2)} .
\]
To see the normalization, a normalized excitation at gap \(s\) with squared transition amplitude \(w\) contributes \(2w/[s(s^2+\nu^2)]\). The oscillator variation is \(Q^T\{D,V\}_{\mathbb R}Q/2\). It connects the vacuum to normalized two-quantum states. Combining both real components for each complex coordinate and summing over ordered \(i,j\), its contribution to \(I(0)\) has numerator \((e_i+e_j)^2/(2r_i r_j)\) over \(s_{ij}^3\), weighted by \(|V_{ij}|^2\). The two fermion copies add \(2\,\mathbf1_{e_i e_j<0}\) to that numerator. Their sum is \(s_{ij}^2/(2r_i r_j)\). The common excitation gap then gives the displayed finite-frequency result. All instantaneous second-source derivatives cancel in the frequency difference. At zero frequency,
\[
 \frac{\|V\|_{\rm HS}^2}{4r_{\max}^3}\ \le I(0)\le\
 \frac{\|V\|_{\rm HS}^2}{4r_{\min}^3}.
\]
Thus every nonzero microscopic tangent has positive inertia at this finite regulator. The argument uses the ordinary ground-state spectral representation for a driving parameter entering the instantaneous Hamiltonian. [Kubo's original response formulation](https://doi.org/10.1143/JPSJ.12.570)

The strictness also has a finite-amplitude interpretation. In a sudden comparison of two geometries the one-body density matrix of a fermionic copy gives the negative-energy projector, while the position covariance of the real oscillator vacuum gives \((2|D_{\mathbb R}|)^{-1}\). Together they reconstruct \(D\). Two different invertible energy matrices therefore produce distinct pure combined ground states, including when their summed ground energies coincide. On a traceless path the instantaneous paired Hamiltonian is nonnegative. Imaginary-time propagation contracts the norm, with derivative \(-2\langle H\rangle\) for the squared norm. Equality throughout a smooth drive beginning in its vacuum forces the state into the zero-energy line at every time, where its imaginary-time derivative vanishes. The reconstructed \(D\) must then be constant. This argument concerns Euclidean propagation. Real-time protocols can display coherent returns.

**A homogeneous conformal pulse.** On \(n=u=\sigma(t)\), \(D(p)=\alpha\cdot p+\beta m e^\sigma\), with \(p_i=\sin(ak_i)/a\). At zero source \(r^2=p^2+m^2\). Per momentum the two seas, eight real oscillator modes, and their sum yield
\[
 I_{2F}(0)=\frac{m^2p^2}{r^5},\qquad
 I_B(0)=\frac{m^4}{r^5},\qquad I(0)=\frac{m^2}{r^3}.
\]
At finite frequency each gets the common factor \(4r^2/(4r^2+\nu^2)\). In an isolated continuum cone with spherical cutoff \(\Lambda\), the total inertia density equals \(m^2[\operatorname{arsinh}(\Lambda/m)-\Lambda/\sqrt{\Lambda^2+m^2}]/(2\pi^2)\). The bosonic portion equals \(m^2[\Lambda/\sqrt{\Lambda^2+m^2}]^3/(6\pi^2)\). On the native spatial lattice a fixed nodal neighborhood in dimensionless sine coordinates has Jacobian \(1+O(|ap|^2)\); the rest of the zone contributes \(O(m^2)\) to the total and \(O(a^2m^4)\) to the oscillator. The nodal Jacobian correction for the oscillator is \(O(a^2m^4[1+|\log(am)|])\). At fixed \(m>0\), with low temporal frequency taken before removing the spatial cutoff, the eight cones therefore give
\[
 I(0)=\frac{4m^2}{\pi^2}\log\frac{1}{am}+O(m^2),\qquad
 I_B(0)\longrightarrow\frac{4m^2}{3\pi^2}.
\]
The leading positive logarithm comes from particle–hole transitions of the physical filled seas. It survives the exact static cancellation at each lattice spacing.

A local change of oscillator clock can be tested without changing the static spectrum. Use kinetic coefficient \(e^{\eta\sigma}\) and position stiffness \(r(\sigma)^2e^{-\eta\sigma}\). The matrix element into a normalized two-quantum state now depends on \(r'-\eta r\). Its eight-mode inertia is \((m^2-\eta r^2)^2/r^5\). The lapse-linear realization has \(\eta=1\) and the combined inertia \(p^2/r^3\), giving a positive quadratic ultraviolet divergence. Any independently added passive oscillator with an instantaneous, smooth coupling contributes nonnegative Euclidean inertia and preserves the two-sea lower bound. Derivative couplings to the imposed drive or mixing the physical sectors would require a separate response calculation.

An independent six-level test diagonalizes the real oscillator stiffness, enumerates the normalized two-quantum states, and evaluates the fermionic transitions for a noncommuting complex Hermitian perturbation. At \(\nu=0,0.5,3\) the combined values are \(9.754411201,8.606910229,2.138647943\), each reproduced by the single matrix formula. Full-zone integration at \(am=0.000625\) gives \(I_B/m^2=0.13509551\), a successive-cutoff logarithmic slope \(0.40528840\), and \(a^2 I=0.91068606\) for the lapse-linear realization. The first two analytic limits are \(0.13509491\) and \(0.40528473\). [Finite-transition and full-zone verification](scripts/tensor_dirac_paired_inertia.py)
