# What even exact two-symmetry collisions leave undetermined

There is a local, parity-even, pure-metric effective interaction whose metric field equation vanishes on every spacetime with two independent continuous isometries. Its graviton propagator and all its tree corrections through eleven external gravitons around flat space vanish. At twelve gravitons it makes a measurable distinction in principle. This provides a counterexample to inferring the unrestricted nonlinear theory from exact two-symmetry clocks, the propagator, and low-point tree amplitudes. It concerns higher-derivative effective interactions. A theorem restricted from the outset to two-derivative metric field equations has different hypotheses. [Physical framework for gravitational effective interactions](https://arxiv.org/abs/gr-qc/9405057)

## Why the tested sectors cannot see the interaction

Use signature \((-+++)\) and orientation-preserving local frames. Let \(Q=E+iB\) be the self-dual Weyl matrix in an orthonormal frame, with \(E,B\) its electric and magnetic parts. The traces of its powers are frame-independent curvature scalars. Put
\[
 I=\operatorname{Re}\operatorname{tr}Q^2,\qquad
 J=\operatorname{Im}\operatorname{tr}Q^2,\qquad K=\Box_g I,\qquad
 W=dI\wedge dJ\wedge dK .
\]
Consider a deformation of the gravitational Lagrangian proportional to
\[
 \ell^{32}\|W\|^2,\qquad
 \|W\|^2=\tfrac1{3!}W_{\mu\nu\rho}W^{\mu\nu\rho}.
\]
It has the same length dimension as \(R\). The pseudoscalar \(J\) changes sign under orientation reversal, so the squared term is parity even. Each scalar is constant on connected isometry orbits. On an open set with two independent orbit directions, all three one-forms lie in the same at-most-two-dimensional annihilator. Thus \(W=0\) as a tensor field. The first variation of its square vanishes for **arbitrary** compactly supported metric variations there, including symmetry-breaking ones. This extends by continuity to regular axes that are limits of such open sets. The second or higher response to symmetry-breaking perturbations can distinguish the interaction. In particular every exact classical collision computed in the [four-corner clock experiment](NULL_RECTANGLE_SWAP_CLOCK.md) survives with any coefficient.

## An on-shell calculation that detects it

Expand about Minkowski space with a common wave amplitude \(\varepsilon\). Each of \(I,J,\Box I\) begins at degree two in \(h_{\mu\nu}\), hence \(\|W\|^2\) starts at degree twelve. To evaluate this leading local vertex use a superposition of genuine transverse-traceless free gravitational waves. Their directions in the \(xy\) plane are \(\mathbf n_1=(1,0,0),\ \mathbf n_2=(0,1,0),\ \mathbf n_3=(-1,0,0)\). With dimensionless unit frequencies set
\[
 \phi_j=t-\mathbf n_j\cdot\mathbf x,\qquad
 m_j=(-n_{jy},n_{jx},i),\qquad
 Q^{(1)}=\sum_{j=1}^3 c_j\cos\phi_j\,m_jm_j^T,\qquad
 (c_1,c_2,c_3)=(1,i,1+i).
\]
Here \(m_j\cdot m_j=\mathbf n_j\cdot m_j=0\) and \(\mathbf n_j\times m_j=-i m_j\), so the real electric and magnetic curvatures have the required radiative relation. The three phase covectors have Gram determinant \(-4\). For \(f=(I^{(2)},J^{(2)},\Box_\eta I^{(2)})\), the leading squared three-form therefore equals \(-4\det(\partial f/\partial\phi)^2\) pointwise. Its average over the three independent phases is exactly
\[
 \boxed{\left\langle \|W\|^2\right\rangle_{\varepsilon^{12}}=-335040 .}
\]
The numbers depend on the stated normalization and are coefficients of phase averages, not cross sections. The average selects momentum-conserving products of Fourier modes with each external momentum null. A total derivative averages to zero. A term proportional to the free field equations vanishes on every chosen external wave. Since the deformation has no lower-degree vertices, there are no deformation exchange diagrams at twelve points. The nonzero result proves that at least one tree-level on-shell twelve-graviton contact amplitude changes to first order in its coefficient. In particular a local change of field variables cannot erase this physical effect. There is no need to impose periodic time or to construct a nonlinear periodic vacuum solution. The torus average merely projects a Fourier coefficient. [On-shell equivalence under local field redefinitions](https://arxiv.org/abs/1811.09413)

The specific channel with four legs in each wave direction can be isolated. Scale the three real waves independently by \(a_1,a_2,a_3\). The coefficient of \(a_1^4a_2^4a_3^4\) in the averaged local density is exactly \(-3200\). Independence of the three phase covectors forces two positive- and two negative-frequency factors for each direction. This is an explicit six-in, six-out forward contact contribution with the polarizations above. Although the full Einstein amplitude can have forward exchange singularities, the difference at first order in this deformation and at this multiplicity is a local polynomial. Its nonzero value also guarantees a nonzero difference at nearby nonsingular physical kinematics by continuity.

The same computation with \(K=\operatorname{Re}\operatorname{tr}Q^3\) gives \(-729\) at degree fourteen. The executable builds both vertices from the three Weyl matrices, integrates the trigonometric polynomials with exact rational arithmetic, and independently computes both averages by spectral differentiation. Multiplication by \(I^{2m}\) delays either test to arbitrarily high finite multiplicity while preserving its vanishing on the symmetry sector. For these real waves the multiplier is nonnegative, and it is positive on an open subset with a nonzero three-form, so the leading mean remains strictly negative. [Exact contact and spectral checks](scripts/tensor_two_symmetry_contact.py)

This example has the Einstein free spectrum. A microscopic theory could exclude it through an independent principle that restricts the derivative order or through an unrestricted amplitude computation. The calculation uses a low-energy expansion around Minkowski space. Stability at all energies and the existence of an ultraviolet completion would need independent analysis.

## A second test on regular exact vacuum initial data

It is also possible to exhibit three independent curvature gradients at a single event of an exact vacuum development. For this separate test choose the time-reflection-even triple \(I=\operatorname{Re}\operatorname{tr}Q^2,\ J=\operatorname{Re}\operatorname{tr}Q^3,\ K=g^{\mu\nu}\partial_\mu I\partial_\nu I\). On a small three-dimensional coordinate ball take vanishing extrinsic curvature and \(q_{ij}=\psi^4\delta_{ij}\) with
\[
 \psi=1+\frac{x^2-z^2}{2}
 +\frac{x^3-3xz^2+3x^2y+3yz^2-2y^3}{6}
 +\frac{x^3z-xz^3}{6}.
\]
This positive-near-origin harmonic polynomial gives \(R(q)=0\) and satisfies both vacuum initial constraints. In its local time-symmetric development, \(B=0,\ E^i{}_j=\mathrm{Ric}(q)^i{}_j\) on the slice. The normal derivatives of the three scalars vanish there. Exact differentiation at the origin gives the rows
\[
 (dI,dJ,dK)_{\rm spatial}=
 \begin{pmatrix}16&0&0\\0&-48&0\\-3072&0&512\end{pmatrix},
 \qquad \det=-393216 .
\]
All three derivatives are determined by the initial slice. Consequently \(D=dI\wedge dJ\wedge dK\) has positive squared norm \(393216^2\) at this event and zero norm on every two-symmetry geometry. One possible experimental distinction in the test-probe limit is between two co-located clocks. Give one a fractional gap shift \(\epsilon z/(1+z^2)\) with \(z=\ell^{46}\|D\|^2,\ |\epsilon|<1\), and keep the other gap fixed. A sufficiently short proper-time comparison detects a nonzero difference on this vacuum, while every two-symmetry experiment gives equal fractional rates. This illustration explicitly changes a probe interaction. The twelve-graviton example above already gives a pure-gravity distinction. [Exact vacuum initial-data calculation](scripts/tensor_vacuum_three_invariant_test.py)

The [vacuum volume Hamiltonian](YORK_VACUUM_VOLUME_DYNAMICS.md) gives a later test on metrics varying in all three spatial directions. On its regular smooth classical branch the generator agrees with the Einstein Hamiltonian for all such data. This constrains interactions beyond the symmetric collision sector. A decompactified scattering amplitude and quantum corrections at finite regulator have yet to be computed for that model.
