# Two overlapping polarizations of a nonlinear null-cone shear

Fix the angular identification, corner area density and null-normal
edge variables. Work on one radial generator, or one angular cell
with constant data and its area weight included. Endpoint variations
vanish. Write \(x=\log v,\ W=e^{2x},\ t=z^1,\ u=z^2\). Equations
(3.42) and (4.21) give the radiative potential, up to an exact form,
and (4.22) fixes the ordering of the focusing square,
\[
 \Theta=C\int W(t'\delta t+e^{2t}u'\delta u)\,dx,\qquad
 \Xi=\frac14\int(t'^2+e^{2t}u'^2)\,dx .
\]
Here \(C>0\) is the angular integral of half the boost charge aspect.
Primes denote \(x\)-derivatives. Reversing generator orientation
changes the sign of the potential, with no effect on the bounds below.
[Chandrasekaran, §§3.3, 4.3 and Appendix A.2](https://arxiv.org/html/2611.34924v1)

## The full classical bracket already sees both polarizations

In the target orthonormal frame \((\partial_t,e^{-t}\partial_u)\)
the Levi-Civita connection has angular one-form \(e^t du\), up to
orientation. Along any path its parallel transport rotates through
\(\theta(v,w)=\pm\int_w^v e^t u'\,dx\), with limits understood in
logarithmic radius. The bulk part of the \((t,t)\) bracket consequently
contains \(\cos\theta(v,w)\) times the free sign kernel. The cut
contribution in (A.36) must also be retained on observables to
which it contributes. Even the bulk cosine can be zero or negative.
Its deviation satisfies the classical estimate
\[
 |1-\cos\theta|\le 2|\log(v/w)|\,\Xi_{[w,v]}.
\]
This follows by Cauchy–Schwarz with the true positive shear integrand.
It explains why a free bracket is a good local approximation at
bounded focusing and gives no exact central commutator for \(t\).
[Constraint inverse, (A.34)–(A.36)](https://arxiv.org/html/2611.34924v1#A1.SS3)

There is also an obstruction to a simple target current algebra.
If \(K\) is a hyperbolic-plane Killing field, the variation
\(X=f(x)K(z)\) gives
\(\mathcal L_X\Theta=C\int W f' K^\flat(\delta z)\,dx\). Its
exterior derivative is \(C\int W f' dK^\flat\,dx\).
If this variation were symplectic for all compactly supported \(f\),
then \(K^\flat\) would be closed. A Killing field with closed dual
is parallel. Constant negative sectional curvature rules out a
nonzero parallel field. Thus global target isometries alone do not
supply arbitrary locally smeared symmetry currents with a central
extension in this symplectic structure.

## Exact finite nonlinear reduction

Take four real smooth profiles \(f,g,h,k\) supported in one radial
cell, and four independent real coordinates \(q,p,Q,P\). Set
\[
 t=qf+pg,\qquad Y=e^t u=Qh+Pk .
\]
Require \(g=0\) on a neighborhood of \(\operatorname{supp}(h,k)\)
and \(f'\) constant and nonzero there. On that overlap both \(t'\)
and \(u'\) can be nonzero. Require
\[
 c_1=C\int W(f'g-g'f)\,dx\ne0,\qquad
 c_2=C\int W(h'k-k'h)\,dx\ne0 .
\]
For an explicit smooth construction use cell coordinate \(s\in[0,1]\).
Let \(f=s\) on \([1/4,3/4]\) and taper it to zero outside.
Choose a nonnegative nonzero \(g\) supported in \((1/4,3/8)\).
Let \(h\) be a nonzero bump in \((1/2,3/4)\) and \(k=s h\).
Integration by parts on the support of \(g\) gives \(c_1>0\);
the Wronskian of \(h,k\) gives \(c_2<0\).

The full pulled-back potential equals
\[
 C\int W\,[t'\delta t+(Y'-t'Y)(\delta Y-Y\delta t)]\,dx .
\]
In the overlap \(t=qf\). The only extra coefficient of \(\delta Y\)
is \(-Cq W f'Y\delta Y\). Integrating that exact field-space
differential by parts puts the potential in the form
\(\Theta_0+A\,dq\) up to an exact term, with
\[
 \Theta_0=C\int W(t'\delta t+Y'\delta Y)\,dx,\qquad
 A=C\int W\left(\tfrac12 f'Y^2-fYY'+qff'Y^2\right)\,dx .
\]
Thus \(p_D=p-A/c_1\) gives
\(\Omega=c_1\,dq\wedge dp_D+c_2\,dQ\wedge dP\).
The original shear momentum \(p\) contains a quadratic operator of
the other polarization. Its crossed brackets need not vanish.

Use the regular Schrödinger representation of these two Darboux
pairs, with symmetric ordering for \(A\). Then
\(\lvert[q,p]\rvert=\hbar/|c_1|\) and
\(\lvert[Q,P]\rvert=\hbar/|c_2|\) as central commutators, while
\(q\) commutes with \(Q,P\). The last fact is crucial: on the
overlap \(u=e^{-q f}Y\) is exactly its Weyl-ordered expression in
Darboux variables. Elsewhere \(u=0\). On the dense domain of
smooth compactly supported functions of \(q\) times Schwartz
functions of \(Q\), (4.22) therefore pulls back to
\[
 4\widehat\Xi=
 \int (qf'+pg')^2 dx+
 \int (Y'-q f'Y)^2 dx .
\]
In the second term the integrated mixed term equals
\(-q\int f'(Y^2)'dx=0\), since \(f'\) is constant on the support
and \(Y\) vanishes at its ends. The residual
\(q^2\int (f')^2Y^2 dx\) is nonnegative. For the positive Gram matrix
\(G_{ij}(a,b)=\int a_i' a_j' dx\), \((a_1,a_2)=(a,b)\),
the familiar completion of a complex square gives the operator
lower bound
\[
 \widehat\Xi\ \ge\
 \frac{\hbar}{4}\left[
 \frac{\sqrt{\det G(f,g)}}{|c_1|}
 +\frac{\sqrt{\det G(h,k)}}{|c_2|}
 \right] I .
\]
One applies the square completion to each pair on the same domain.
It requires only its own central commutator, so the crossed
commutators of \(p\) cause no error. The inequality extends to the
positive form closure. This is an estimate on all states of this
finite nonlinear quantization, including states entangled between
the two polarizations.

The reproducible finite check differentiates the original potential
at twelve nonzero configurations before comparing its matrix to the
Darboux pullback, and evaluates the focusing directly in \(t,u\).
The largest symplectic residual was \(1.11\times10^{-16}\) and the
largest relative focusing residual was \(8.34\times10^{-16}\). The
crossed momentum brackets were nonzero.
[Native-form check](scripts/tensor_null_clock_two_shear_cell.py)

For \(N\) disjoint copies filling a fixed logarithmic interval of
length \(H\), each rescaling multiplies \(G\) by \(N/H\). The
\(|c_i|\) are bounded above independently of the cell and \(N\)
because \(W\) is bounded on the fixed interval. Both Gram determinants
are strictly positive and the cell symplectic form is nondegenerate.
Summing gives a strictly positive constant times \(\hbar N^2\).
All terms in this counting are unrenormalized positive focusing.
An interval ending before the total clock endpoint can contain the
cells, giving the same bound for its partial square integral.

Alternatively take one nested regulator. Place cells of widths
\(h_j=H/[j(j+1)]\) consecutively in the same interval and keep
the first \(N\). Each old momentum shift depends only on its own
cell. Extending therefore leaves all old Darboux and physical
observables unchanged. Since the cell bound exceeds \(b\hbar/h_j\)
for a fixed \(b>0\), this increasing sum satisfies
\[
 \widehat\Xi_N\ge
 \frac{b\hbar}{3H}N(N+1)(N+2)I .
\]
Consequently the supremum of these positive forms has no nonzero
finite-energy vector in any regular representation of this specified
countable collection of canonical cells. The cubic growth results
from this choice of the nonuniform widths. It is unnecessary for
the equal-width quadratic conclusion.

For a smooth angular realization choose a trivialization of the
screen in a coordinate patch and a real smooth bump \(a(y)\) supported
in its interior. Use \(t=a(y)(qf+pg)\) and
\(e^t u=a(y)(Qh+Pk)\), with zero shear outside the patch. The two
Wronskians acquire the common positive factor
\(\int C(y)a(y)^2\) in place of a single generator's weight. In
the exact momentum shift the cubic and quartic terms acquire their
respective angular integrals. Its dependence only on \(q,Q,P\) is
unchanged. In each generator's focusing the free square terms now
carry \(a(y)^2\), the nonnegative residual carries \(a(y)^4\), and
the mixed term still integrates to zero.

Place all \(N\) cells before a fixed \(v_0<1\). In this regulator
there is \(d>0\), independent of \(N\), such that
\(\widehat\Xi_y(v)\ge d\,a(y)^2\hbar N^2 I\) for \(v_0\le v\le1\).
At fixed positive smooth corner density the clock in (4.27) is a
positive weighted integral of \(e^{\widehat\Xi_y(v)}\). Restrict its
integral to \(v\ge v_0\) and a positive-area part of the patch where
\(|a(y)|\ge a_0>0\). Spectral calculus then gives a scalar lower
bound \(d_0\exp(d\,a_0^2\hbar N^2)I\) for this integrated clock,
with \(d_0>0\) fixed by the corner and the chosen patch. This step
only compares each operator with a scalar multiple of the identity.
[Clock quadratic form, (4.26)–(4.27)](https://arxiv.org/html/2611.34924v1#S4.SS3)

This is a symplectic pullback followed by quantization. A lower bound
on its Hilbert space does not establish a lower bound on all
representations of the full nonlinear cone algebra. In particular
we have not shown that the radial profiles form an invariant sector
of the physical Hamiltonian or that the angular corner fluctuations
can be reinstated while retaining these two canonical pairs.

## A result around any smooth two-polarization background

For a pointwise target-geodesic variation of a smooth background
curve \(z(x)\), with tangent \(V\) and compactly supported variations,
the Hessian of \(\Xi\) is exactly
\[
 \operatorname{Hess}_z\Xi(V,V)=\tfrac12\int
  \bigl(|D_x V|^2+|z'|^2 |V|^2-\langle z',V\rangle^2\bigr)\,dx .
\]
This follows by commuting the two target covariant derivatives and
using sectional curvature \(-1\). In a parallel frame along the
path, \(\Omega_z\) on its tangent space is exactly two copies of
the free weighted derivative symplectic form. Half the Hessian is
the sum of the two flat focusing quadratics and a positive Gram
form. Quantization of this *quadratic fluctuation theory* gives at
least the free two-polarization lower bound for every smooth
background. On a nonstationary background this is the covariant
second variation along target-geodesic variations. Linearized
evolution in a specified time foliation can have additional drift.
This tangent statement and the nonlinear truncation above
have different domains of validity.

## The shear inverse when the area responds to radiation

Work on an interior segment \(a<V<b\) in the parameter \(V\) of
(A.31). Set \(B=\varrho^2>0,\ Z=\dot\zeta,\ k=|Z|^2/2\); the
constraint is \(B''+kB=0\). Assume smooth coefficients, an invertible
regular choice of cut conditions and a fixed angular generator or
a radial problem for which the edge data enter through endpoint
conditions. Use a parallel target frame along this particular
background. The following calculations retain the radiation-sourced
area variation and the advanced auxiliary field in (A.37).
[Coupled constraint inverse, (A.37)–(A.42)](https://arxiv.org/html/2611.34924v1#A1.SS3)

Write \(L=2B D_V+B'\). For an impulse source \(F\delta_s\) at a
strictly interior point \(s\), (A.41) gives a particularly simple
local fundamental solution with zero initial data to the left:
\[
 y=-\tfrac12\langle Z_s,F\rangle(V-s)_+,\qquad
 Lw=F\delta_s-Zy,\qquad b_{\rm a}''=\langle Z,w\rangle,\qquad
 U=w+\tfrac12b_{\rm a} Z .
\]
Here \(b_{\rm a}\) denotes the paper's auxiliary \(b\).
The required final conditions on \(b_{\rm a}\) and initial conditions
on the physical area are restored by a homogeneous solution of this
triangular system. Its six scalar integration constants give smooth
functions of \(V\). For regular linear endpoint conditions the
coefficients also depend smoothly on an interior \(s\), by the
fundamental-matrix boundary construction. This argument does not
choose independently fluctuating global edge data or establish
invertibility of a singular boundary problem.

Let \(P(V,s)\) denote parallel transport. The inverse of \(L\) for
this left fundamental solution is
\[
 K_0(V,s)=\frac{{\bf1}_{V>s}\,P(V,s)}{2\sqrt{B(V)B(s)}} .
\]
After subtracting this term and the smooth homogeneous solution the
first correction to the inverse of \(\mathcal D_z\) is
\[
 (V-s)_+^2\,\frac{Z_s\otimes Z_s^\flat}{4B(s)}
        +O((V-s)_+^3)
\]
in parallel components. Indeed the source \(-Zy\) contributes half
this term through \(L^{-1}\); the other half follows by integrating
\(b_{\rm a}''=\langle Z,w\rangle\) twice. Thus the area correction
and its first derivative are continuous across the source. At second
derivative order its jump is rank one in the local shear direction.
Equivalently the leading relative inverse symbol on the interior is
\((Z\otimes Z^\flat)(i\xi)^{-3}/(2B)\). In (A.36)'s convention the
physical bracket jump itself is \(-8\pi G_N\,g^{-1}/B(s)\). It
has rank two. If the curve follows a target geodesic, a parallel
normal tangent perturbation has \(\langle Z,U\rangle=
\langle Z,D_VU\rangle=0\), giving \(b_{\rm a}=\delta_U B=0\)
under (A.37)'s homogeneous conditions. The complement of the
geodesic sector therefore also has an exact *linear* shear channel
unless the boundary mixes it with an independent direction.

## Convexity of the focusing with its Raychaudhuri area variation

Fix positive \(B(a),B'(a)\). Assume \(B,B'>0\) through \(b\),
before any turnaround or caustic. In area radius \(v\propto\sqrt B\),
the very same classical focusing over this segment is
\[
 \Xi=\frac14\int v\,|\partial_v\zeta|^2dv
 =\int_a^b\frac{B k}{B'}\,dV
 =-\log\frac{B'(b)}{B'(a)}.
\]
These are identities on solutions, including the moving area field.
Define \(\mathcal G_N=(-\partial_V^2-k)^{-1}\) with left condition
\(f'(a)=B'(a)f(a)/B(a)\) and right Neumann condition. This operator
is positive because the quadratic form of its inverse is
\[
 \int_a^b (|f'|^2-k|f|^2)dV+\frac{B'(a)}{B(a)}|f(a)|^2
 =\int_a^b B^2|(f/B)'|^2dV+\frac{B'(b)}{B(b)}|f(b)|^2.
\]
In particular its Green kernel is continuous, positive on the diagonal,
and trace class on this finite segment. Let \(J\) solve \(J''+kJ=0\)
with \(J(b)=1,J'(b)=0\). Wronskian variation with the fixed left data
gives \(\delta B'(b)=-\int JB\,\delta k\). The kernel is
\(\mathcal G_N(s,t)=B(\min(s,t))J(\max(s,t))/B'(b)\).
Therefore \(d_k\Xi=\int \mathcal G_N(s,s)\delta k(s)\,ds\).
Differentiating the inverse gives
\(\delta\mathcal G_N=\mathcal G_N(\delta k)\mathcal G_N\).

Along a pointwise target-geodesic variation with tangent \(U\), set
\(\delta k=\langle Z,D_VU\rangle\). The exact focusing Hessian at
fixed \(V\) cuts is
\[
 \operatorname{Hess}\Xi[U,U]=
 \int_a^b \mathcal G_N(s,s)
 \bigl(|D_V U|^2+|Z|^2|U|^2-\langle Z,U\rangle^2\bigr)ds
 +\left\|\mathcal G_N^{1/2}(\delta k)\mathcal G_N^{1/2}
   \right\|_{\mathrm{HS}}^2 .
\]
The first term uses target curvature \(-1\). The last term is
nonnegative even if \(\delta k\) changes sign. It includes the second
response of the area which would be lost by fixing \(B\) after
differentiation. In particular the Hessian dominates a positive constant
times \(\int|D_VU|^2\). The initial area data are fixed in this
Hessian; interior area perturbations are fully included.

This integrates to an exact **nonlinear classical focusing formula**.
The free Robin–Neumann Green kernel is
\(\mathcal G_0(s,t)=B(a)/B'(a)+\min(s,t)-a\). With
\(A=\mathcal G_0^{1/2}k\mathcal G_0^{1/2}\) one has
\[
 \exp(-\Xi)=\det\nolimits_F(I-A),\qquad
 \Xi=\sum_{j=1}^\infty\frac{\operatorname{Tr}(A^j)}{j}
 \ \ge\int_a^b\left(\frac{B(a)}{B'(a)}+s-a\right)
                      \frac{|Z(s)|^2}{2}\,ds .
\]
Indeed \(A\) is positive trace class, and the strict positivity
of \(\mathcal G_N^{-1}=\mathcal G_0^{-1}-k\) gives \(\|A\|<1\).
For potentials \(t k\) with \(0\le t\le1\), positivity persists.
The derivative of \(-\log[B'_{tk}(b)/B'(a)]\) is
\(\operatorname{Tr}[(I-tA)^{-1}A]\), by the same Green variation.
Integrating from zero proves the determinant identity. Along this
scaling the first zero of terminal expansion is at
\(t=1/\|A\|\) for a nonzero profile. Equivalently, if two independent
real Gaussian paths have covariance \(\mathcal G_0\), the mean of
\(\exp[\tfrac12\int k(\phi_1^2+\phi_2^2)]\) is \(e^\Xi\), by
diagonalizing \(A\). This construction treats \(k\) as the actual
classical shear profile. It does not define the operator product
for noncommuting quantum shear fields.

The independent initial area and slope enter this nonlinear classical
answer through one number \(\lambda=B(a)/B'(a)>0\). In the equivalent
determinant using multiplication by \(s=\sqrt{k}\) on both sides of
the free Green operator, its dependence is **rank one**:
\[
 A_\lambda=A_D+\lambda\,|s\rangle\langle s|,\qquad
 A_D(V,W)=s(V)[\min(V,W)-a]s(W).
\]
Therefore on the expanding branch
\[
 e^{-\Xi(\lambda,k)}
 =\det\nolimits_F(I-A_D)
 \left[1-\lambda\langle s,(I-A_D)^{-1}s\rangle\right].
\]
This follows from the determinant lemma and the equality of the
nonzero spectra of \(T^*T\) and \(TT^*\). The bracketed factor is
strictly positive until the first terminal expansion zero. The
overall scale of the initial area and slope cancels. In particular
every choice of their positive ratio, even if selected as a
function of the shear, obeys the classical lower bound
\(\Xi\ge\tfrac12\int(V-a)|Z|^2dV\) at fixed \(V\) cuts. A direct
check is \((B/B')'=1+k(B/B')^2\). This scalar statement does not
require that a fluctuating corner and quantum shear commute.
Its extension as an operator inequality does require control of
their joint quantization.

The same kernel bounds the shear of every smooth expanding solution
on a fixed interior \(V\)-interval, in the opposite direction. For
\(a<c<b\) use \(s\,{\bf1}_{[c,b]}\) as a Rayleigh test vector for
\(A_\lambda\) (the zero vector case is trivial). On its support the
free kernel is at least \(\lambda+c-a\), so
\[
 (\lambda+c-a)\int_c^b |Z|^2/2\,dV\le\|A_\lambda\|<1 .
\]
For example, arbitrary translations of a fixed-\(V\) horocyclic
coordinate by a nonconstant interior pulse cannot preserve this
expanding domain for all translation amplitudes, since
\((\partial_V z^1)^2\le |Z|^2\). This is a limit on classical
radiative data in the indicated coordinate. A Weyl displacement
in a different set of canonical variables need not translate this
coordinate linearly.

For a prescribed *area* cut \(B(T)=B_*\) one must also vary its
coordinate \(T\). Put \(F(k,T)=-\log B'(T)\),
\(D(k,T)=-\log B(T)\), and \(r=F_T/D_T=B B''/(B')^2\le0\).
Use subscripts \(UU,UT\) for the covariant shear Hessian and the
mixed variation computed at fixed \(T\). Implicit differentiation of
\(D=\mathrm{constant}\) gives, with \(\dot T=-D_U/D_T\),
\[
 (F|_{B_*})''=F_{UU}-rD_{UU}
 +2(F_{UT}-rD_{UT})\dot T+(F_{TT}-rD_{TT})\dot T^2 .
\]
The analogous Green formula for \(D_{UU}\) uses the same left Robin
condition and a right Dirichlet condition. To check its normalization,
use the solution \(J_D(T)=0,J_D'(T)=-1\); then
\(\delta B(T)=-\int J_D B\,\delta k\) and the Green denominator is
\(B(T)\). The same positive ground-state transform applies with
\(f(T)=0\). Thus \(F_{UU}-rD_{UU}\) is positive, and on the
codimension-at-most-one tangent subspace \(\dot T=0\) it bounds the
same local derivative norm. As a real quadratic form on smooth
variations, the cap-motion remainder has rank at most two; the
negative index of the full prescribed-area Hessian is at most one.
If both background and varied shear vanish in a neighborhood of
the terminal cut, \(B'\) is constant there and the fixed-\(V\) formula
also gives the prescribed-area result without this restriction.

## Consequence for the full linearized radiative algebra

The preceding interior estimates give an uncertainty test on linear
observables of the tangent theory without first discarding other
radiative profiles. In a compact interior subsegment choose a unit
parallel target direction \(e\) and a real orthonormal test pair
\(\phi,\psi\in C_c^\infty(0,1)\) with \(J_0=\int\phi'\psi\ne0\);
one may take a bump and its normalized derivative. Rescale the
functions with \(h^{-1/2}\) on a cell of width \(h\), and form
\(\ell_\phi=\int \phi_h\langle e,D_VU\rangle\), likewise for
\(\ell_\psi\). Integrating their interior smears by parts and using
the Green jump gives, in the physical bracket convention,
\[
 \{\ell_\phi,\ell_\psi\}=
 -\frac{8\pi G_N}{B(s_j)}\,\frac{J_0}{h}+O(1)
\]
at cell center \(s_j\). To check the remainder, in the parallel
frame replace \(1/\sqrt{B(V)B(s)}\) by \(1/B(s_j)\) at cost
\(O(h)\), while \(\|\phi_h'\|_1\|\psi_h'\|_1=O(h^{-1})\).
The constant part of any smooth or continuously differentiable
kernel pairs to zero and its oscillation on the cell is \(O(h)\).
The errors are uniform on compact regular subsegments.

In the regular quantization of the **linearized** symplectic space,
the commutator is the displayed classical bracket times \(i\hbar\).
For \(N\) disjoint equal cells the test functions and both parallel
polarizations are orthonormal. Bessel's inequality and the positive
Hessian at fixed \(V\) bound the unrenormalized tangent quadratic
form below by a fixed positive multiple of the sum of their squares.
The two-observable uncertainty inequality in each cell therefore gives
a lower bound of order \(\hbar G_N N^2\), with constants depending
on the segment and its background. This conclusion concerns the
quadratic second variation, not the original nonlinear operator in
every quantum state. Arbitrary corner-data variations, the caustic
limit, and the quantum implementation of the field-dependent inverse
are distinct requirements for that stronger inference.

The reproducible test solves the two-component target geodesic
variation and Raychaudhuri initial-value equation directly.
The finite-difference Hessian is \(0.186341420\), compared to
\(0.181749219+0.004592154\) from the target Jacobi and area-resolvent
terms. For a prescribed-area cut the direct Hessian is \(0.072528141\)
versus \(0.072528120\) from the moving-cut Green formula,
including a cap-motion correction of \(-0.00347105\).
The midpoint discretization of the Fredholm answer has absolute errors
\(3.14\times10^{-6},7.85\times10^{-7},1.96\times10^{-7}\) at
48, 96 and 192 nodes. The separated rank-one corner determinant
agrees with the direct finite determinant to \(2\times10^{-12}\).
For an independent turning target velocity the errors in the
rank-one impulse coefficient decrease by a factor of two on each
radial step halving, as predicted by its cubic remainder.
[Full-area and inverse tests](scripts/tensor_null_clock_two_shear_cell.py)
