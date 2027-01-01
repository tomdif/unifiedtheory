# A vacuum pulse with exactly one Killing field

Two overlapping, non-axisymmetric energy concentrations specify smooth complete vacuum initial data per unit translational length. Their local development has exactly one Killing field on an open patch. At the center of the patch the third time derivative of the measured logarithmic fiber length is \(109/256\). Holding the measured spatial base metric fixed and propagating a free scalar with exactly the same initial data gives \(45/256\). The difference measures the focusing of freely falling observers in the evolving base.

## Initial data and local vacuum development

Use the hypersurface-orthogonal translational ansatz
\[
ds_4^2=e^{-2\psi}g_{ab}dx^a dx^b+e^{2\psi}dz^2,\qquad
ds_3^2=g_{ab}dx^a dx^b=-dt^2+q_{AB}(t,x,y)dx^A dx^B .
\]
The four-dimensional vacuum equations in this convention give
\(\mathrm{Ric}_{ab}(g)=2\partial_a\psi\,\partial_b\psi\) and \(\Box_g\psi=0\). The normalization follows either by varying the reduced \(R(g)-2|\nabla\psi|^2\) action or by taking the Ricci tensor of the warped product. Related small-data existence and stability results use the same polarized reduction. [Huneau, *Stability of Minkowski Space-Time with a Translation Space-Like Killing Field*](https://arxiv.org/abs/1511.07002).

At \(t=0\) prescribe
\[
q_{AB}=e^{2L}\delta_{AB},\quad \dot q_{AB}=0,\quad \psi=0,\quad
\dot\psi=v=e^{-L}f,\qquad \Delta_{\rm flat}L=-f^2 .
\]
The momentum constraint vanishes since the initial scalar has zero spatial gradient. The Hamiltonian constraint is \(R(q)=2v^2\), which holds exactly. In particular the quotient slice is momentarily time-symmetric, although the full four-dimensional data have nonzero extrinsic curvature.

For explicit overlapping concentrations let \(c_1=(1,0)\), \(c_2=(0,1)\), \(b_1=1/16,\ b_2=3/16\), and set
\[
R_j(x,y)=(1+|(x,y)-c_j|^2)/2,\qquad
L=-\sum_j b_j\log R_j,\qquad
f=\sqrt{\sum_j b_j R_j^{-2}} .
\]
Indeed \(\Delta\log R_j=R_j^{-2}\). The conformal factor is smooth, and asymptotically \(e^L\) is proportional to \(r^{-1/2}\). The initial area metric has infinite proper distance to spatial infinity and asymptotic cone opening factor \(1/2\). The energy integral \(\int v^2dV_q=\int f^2 dxdy=\pi\) is finite. These data give a regular vacuum development for a nonzero time interval. The calculations below use its exact initial jets. No assumption about the late-time scattering operator is needed.

## A local clock reading and oblique spatial harmonics

Let \(B_{AB}=\dot q_{AB}/2\) and \(\theta=q^{AB}B_{AB}\) for the geodesic normal congruence of the quotient. The timelike Ricci equation and the scalar wave equation give
\[
\partial_t\theta=-B_{AB}B^{AB}-2\dot\psi^2,\qquad
\ddot\psi+\theta\dot\psi=\Delta_{q(t)}\psi .
\]
It follows on the initial slice that
\[
\theta=0,\quad \dot\theta=-2v^2,\quad \ddot\psi=0,\qquad
\boxed{\displaystyle \partial_t^3\psi-\Delta_q v=2v^3 .}
\]
This is an operational subtraction. Comoving observers measure \(e^\psi\) from the length of a fixed translation along \(z\). Their quotient proper times are obtained by multiplying their four-dimensional proper-time increments by that same length ratio. Neighboring rods on the initial slice measure \(q\) and the Laplacian of the initial rate \(v\). A free scalar on the product \(-dt^2+q(0)\) gives zero for the boxed difference. Equivalently, the observed area density of the geodesic mesh has second derivative \(-2v^2\sqrt{\det q}\) at the instant of release. At the origin the exact values are \(v=1/2,\ \Delta_qv=45/256,\ \partial_t^3\psi=109/256\).

For a separate local experiment with independent preparations, prescribe \(v=\epsilon\cos(kx)+\eta\cos(\ell y)\). Analytic constraint data exist on a small patch by solving \(L_{yy}=-L_{xx}-e^{2L}v^2\) with analytic \(L=L_y=0\) on \(y=0\). The coefficient of \(\epsilon^2\eta\) in the operational subtraction is
\[
6\cos^2(kx)\cos(\ell y)
=3\cos(\ell y)+\tfrac32\big[\cos(2kx+\ell y)+\cos(2kx-\ell y)\big] .
\]
The mixed response therefore contains oblique spatial harmonics even after the intrinsic propagation on the independently measured initial geometry has been subtracted. These spatial coordinates specify the initial preparation and readout array. The subtracted response itself is a scalar on that slice. This is a short-time nonlinear interaction of standing data and does not quantify asymptotic scattering of separated incoming packets.

## Excluding a hidden second isometry

Let \(\hat g=e^{-2\psi}g\) be the physical three-metric orthogonal to the translation. Define its mixed Ricci matrix \(T^a{}_b=\hat g^{ac}\mathrm{Ric}_{cb}(\hat g)\) and three scalar invariants
\[
U=\mathrm{tr}(T^2),\qquad V=\mathrm{tr}(T^3),\qquad
W=\hat g^{ab}\partial_a U\,\partial_b U .
\]
Their exact spacetime Jacobian at \(t=x=y=0\) is
\[
\det\frac{\partial(U,V,W)}{\partial(t,x,y)}
=-\frac{5528893977945}{70368744177664}.
\]
The determinant remains nonzero in a neighborhood. A Killing field of \(\hat g\) must annihilate each invariant, so its three tangent components vanish there. For any four-dimensional Killing field \(X\), the \(ab\) components of \(\mathcal L_Xg_4=0\) are exactly the Killing equations of \(\hat g\) for the base components of \(X\) at each fixed \(z\). These components must vanish independently of \(z\). The mixed \(az\) and remaining \(zz\) equations then make the \(z\) component constant. This excludes extra local symmetries without assuming in advance that a putative Killing field commutes with the fiber translation.

The [exact rational calculation](scripts/tensor_one_killing_crossing.py) evaluates the Jacobian in two ways. First the conformal Ricci formula gives
\[
T^a{}_b=e^{2\psi}\left[\nabla^a\nabla_b\psi+
3\nabla^a\psi\nabla_b\psi-\delta^a_b|\nabla\psi|^2\right] .
\]
Independently it computes Christoffel symbols and Ricci directly from the four-jet of \(\hat g\). The required expansion is
\[
q_{AB}(t)=q_{AB}(0)(1-t^2v^2)+t^4
\left(\tfrac13\partial_Av\partial_Bv-\tfrac1{12}q_{AB}(0)\Delta_q(v^2)\right)+O(t^6),
\quad
\psi=t v+\tfrac16t^3(\Delta_qv+2v^3)+O(t^5).
\]
The spatial Einstein evolution for \(B\) gives the fourth-order coefficient. Time reversal accompanied by \(\psi\mapsto-\psi\) makes \(q\) even and \(\psi\) odd in Gaussian normal time. The code tests agreement component by component through the order needed for the determinant.

The Einstein reduction supplies the target dynamics in this example. Passing the test with independently specified microscopic clocks would require their measured base rods to focus by the displayed amount and their measured fiber length to exhibit the mixed response. This benchmark itself supplies neither of those microscopic couplings.
