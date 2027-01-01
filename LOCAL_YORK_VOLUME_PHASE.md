# A local volume phase supplies the nonconstant-mean-curvature momentum source

Keep the clock setting \(\tau(x)\) fixed while displacing the spatial metric. A local quantum phase formed from the measured physical volume then supplies the factor \(\phi^6 d\tau\) in the vacuum conformal momentum equation. This gives a procedure for preparing initial data near a regular constant-mean-curvature solution. The test distinguishes a metric displacement under a specified clock profile from a relabeling of the entire clock and geometry. [Executable phase, tilted-slice and coupled-equation checks](scripts/tensor_local_york_volume_phase.py)

## The sign and weight from a charge difference

On a closed spatial slice let \(g=\phi^4q,\ v=\sqrt{\det q},\ V=v\phi^6\). Use canonical units \(\pi^{ij}=V(K^{ij}-g^{ij}K)\), and \(\tau=-K\). Set \(F_\tau[g]=\tfrac43\int\tau V\,d^3x\) and \(U_\tau=\exp(iF_\tau/\hbar)\). If \(D_\xi=-i\hbar\,\delta_{\mathcal L_\xi g}\) implements an active metric displacement, then
\[
 U_\tau^\dagger D_\xi U_\tau-D_\xi
   =\delta_{\mathcal L_\xi g}F_\tau
   =\frac43\int\tau\,\partial_i(V\xi^i)\,d^3x
   =-\frac43\int V\xi^i\partial_i\tau\,d^3x.
\]
This is a multiplication operator. A self-adjoint half-density ordering of the generator has the same difference. A boundary would contribute its own flux. The metric momentum kick is \((2/3)\tau V g^{ij}\); it has trace \(2\tau V\). A real apparatus can compare two phase returns under opposite small metric displacements at fixed clock setting. This requires control of the displaced physical volume. An arbitrary finite-difference metric transformation need not have the continuum Lie-product identity.

Write the physical tracefree momentum as \(\phi^{-4}p^{ij}\), \(p^{ij}=v\Sigma^{ij}\), raising indices on \(\Sigma\) with \(q\). Its displacement charge is \(\int v\langle\Sigma,L_q\xi\rangle_q\,d^3x\), where \(L_q\xi=\mathcal L_\xi q-\tfrac23 qD_i\xi^i\). On tracefree tensors \(L_q^\dagger\Sigma=-2\operatorname{div}_q\Sigma\). Zero total *metric* charge after the phase kick therefore reads
\[
 \operatorname{div}_q\Sigma=-\frac23\phi^6 d\tau .
\]
The relative charge and its sign follow from one phase and one transport convention. The coefficient \(4/3\) in the phase is a physical gain, fixed here by the canonical York normalization. In the numerical example a direct pullback of a nonuniform volume gave phase slope \(1.1477285161\), equal to the source computed by differentiation of the clock.

## Preparing the momentum with a local positive register

Start with a transverse, tracefree seed \(\sigma\), or a raw tracefree seed followed by the same vector projection. Pick a positive weight \(n(q)\), with \(n=1\) allowed in a fixed representative. Write \(\Sigma=\sigma+n^{-1}L_q X\). Let \(S/v\) denote the covector read from the phase difference, namely \(-\tfrac43\phi^6d\tau\). At fixed \(q,\phi,\tau\), build the real residual
\[
 B X+L_q^\dagger\sigma+S/v,\qquad B=L_q^\dagger n^{-1}L_q .
\]
Its rows are local differential expressions. At a finite regulator use the weighted inner products of the cotangent and tensor registers, and remove conformal Killing zero modes or choose compatible boundary conditions. The positive parent with rows \(\hbar\partial_{X_i}+r[BX+L_q^\dagger\sigma+S/v]_i\), \(r>0\), has a unique zero-energy Gaussian when \(B>0\). Its mean is the solution of the momentum equation and its covariance is \(\hbar B^{-1}/(2r)\). The tensor noise after applying \(n^{-1}L_q\) is \(\hbar n^{-1/2}\Pi n^{-1/2}/(2r)\), with \(\Pi\) the orthogonal projection onto \(\operatorname{im}(n^{-1/2}L_q)\). This gives a sharp classical readout in the ordered finite-register concentration limit. Recovering the physical canonical momentum can use a subsequent linear phase imprint on a rotor prepared at the measured \(q\).

Multiplying the vector pointer's wavefunction by a phase alone leaves its position density fixed. The mechanism above uses the *difference of displaced-volume generators* as a real signal in its positive square. A plain simultaneous variation of \(\int\phi^{-6}|\sigma+n^{-1}L_qX|^2\,dV_q\) would impose a differently weighted divergence. For a conformally covariant choice across representatives one can set \(n=dV_q/\alpha\) with separately specified reference volume form \(\alpha\). The tensor \(n^{-1}L_qX\) then transforms with the same conformal weight as the covariant shear. The choice of reference density and its transformation law are inputs. [Conformal momentum and weighted York decomposition](https://ccom.ucsd.edu/~mholst/pubs/dist/HMM17a.pdf)

## A regular near-CMC result

At calibrated ADM gains the companion scalar stationarity equation is
\[
 (-8\Delta_q+R_q)\phi-|\Sigma|_q^2\phi^{-7}+\frac23\tau^2\phi^5=0.
\]
At fixed \(\Sigma\) it is the stationary equation of the curvature, inverse-volume shear and volume potential. The following is local in the prescribed data. Take a smooth compact manifold without boundary, a smooth CMC solution \((\phi_0>0,X_0=0,\sigma,\tau_0\ne0)\), and no conformal Killing fields. For fixed \(q,n,\sigma\) and prescribed \(\tau\) sufficiently close to \(\tau_0\) in \(C^{1,\alpha}\), \(0<\alpha<1\), there is a unique nearby solution \((\phi,X)\) in \(C^{2,\alpha}\). The same argument allows small smooth variations of the seed data that respect their indicated types.

Indeed the scalar derivative \(A=-8\Delta+R+7|\sigma|^2\phi_0^{-8}+(10/3)\tau_0^2\phi_0^4\) satisfies \(A\phi_0=8|\sigma|^2\phi_0^{-7}+(8/3)\tau_0^2\phi_0^5>0\). Integrating the quadratic form on \(h=\phi_0(h/\phi_0)\) yields a nonnegative gradient square plus \(\int (A\phi_0/\phi_0)h^2\,dV_q\). Consequently \(A\) is invertible; so is \(B\) by ellipticity and the absence of conformal Killing fields. At the constant setting the vector equation has zero \(\phi\) derivative. The coupled derivative is block triangular with these diagonal entries. Elliptic regularity and the implicit function theorem give the local branch. In a sufficiently small neighborhood the derivative of the vector equilibrium with respect to \(\phi\) is bounded by a constant times \(\|d\tau\|\), while the local scalar equilibrium has bounded derivative with respect to \(X\). Thus alternating the two conditional preparations is a contraction on a suitably chosen small closed ball. This is a preparation by successive equilibrations. The mixed derivatives of the two residuals are generally unequal, so they do not automatically give one common detailed-balance potential. Near-CMC solvability of the conformal constraints is established mathematics. The operational element here is the physical source for the vector register. [Allen, Clausen and Isenberg](https://arxiv.org/abs/0710.0725)

On a flat periodic verification grid, spatially even scalar data and odd vector data eliminate the translational kernel. With \(\sigma=\mathrm{diag}(2,-1,-1)/3\) and \(\tau=1+.12\cos y+.03\cos 2y\), seven alternating solves gave \(0.978236\le\phi\le1.017764\). The vector and scalar residuals were \(3.1\times10^{-14}\) and \(3.9\times10^{-12}\). Omitting the measured physical-volume factor left the vector residual \(0.01658\).

## Two embeddings with independently known geometry

For a direct nonconstant reconstruction take flat spacetime with a periodically identified spatial direction and choose a spacelike graph parametrized by proper distance \(y\). Specify \(x'=\cosh\beta(y),\ t'=\sinh\beta(y)\), with a periodic odd rapidity \(\beta\). The time graph closes; take the spatial period \(\int\cosh\beta\,dy\). The induced spatial metric is \(dy^2+dz^2+dw^2\), while the only nonzero principal curvature is \(K^y{}_y=\beta'\). Thus \(\tau=-\beta'\) and the nonzero shear is entirely longitudinal:
\[
 \Sigma_{\rm phys}=\mathrm{diag}(2,-1,-1)\beta'/3=L_{\rm flat}X,
 \qquad X^y=\beta/2 .
\]
The constant of \(X\) fixes its translation zero mode. In a nonconstant representative \(q=\phi^{-4}g\), choose \(\alpha=dV_g\), so \(n=\phi^{-6}\) and \(n^{-1}L_qX=\phi^2 L_gX\) as required. In the example the filter recovered \(X\) with error \(8.3\times10^{-17}\). Replacing the physical density by the reference density even violates the translational compatibility integral, by \(0.02714\).

A closed example also falls within the invertible local theorem. On a compact hyperbolic three-manifold with curvature \(-1\), the cone \(ds^2=-dt^2+t^2\gamma\) is locally flat. For a graph \(t=f=t_0+\delta h(x)\) with \(|df|_\gamma<f\), the induced data in the future-normal, positive-expansion convention are
\[
 g_{ij}=f^2\gamma_{ij}-f_i f_j,\qquad
 K_{ij}=\frac{f\gamma_{ij}+D_iD_j f-2 f_i f_j/f}
               {\sqrt{1-|df|_\gamma^2/f^2}} .
\]
Therefore \(\tau=-3/t_0-\delta(\Delta_\gamma-3)h/t_0^2+O(\delta^2)\). The reference hyperbolic metric has no conformal Killing fields; invertibility persists under sufficiently small perturbation. Gauss and Codazzi independently give the vacuum constraints for this graph. Taking its York decomposition gives a regular nonconstant family on which the reconstruction returns these initial data. Both embedding tests concern different slices of a locally flat solution.

## The clock as a field

With \(\tau\) promoted to a scalar and displaced together with \(g\), the *total* Lie derivative of \(F_\tau\) vanishes: the change in \(\tau\) cancels the change in \(V\). In canonical language its clock-momentum kick \(+(4/3)V\) cancels the metric charge difference. To read a nonzero source one must distinguish a fixed clock setting (or a relationally conditioned clock) from a coordinate transformation of everything.

The physical geometric canonical one-form, after subtracting the exact differential \(\delta F_\tau\), pulls back as
\[
 \int \pi^{ij}\delta g_{ij}\,d^3x-\delta F_\tau
 =\int p^{ij}\delta q_{ij}\,d^3x-\frac43\int V\,\delta\tau\,d^3x .
\]
For nonconstant \(\tau\), \(p\) includes the longitudinal correction. Its contraction with a simultaneous spatial Lie displacement cancels the clock term by the sourced momentum equation. Dropping that correction while quotienting all spatial displacements of \(q\) would change this symplectic structure. Initial-data preparation supplies neither a quantum zero-charge subspace at finite \(\hbar\) nor the algebra of changes of local clock readings. It also does not establish existence far from the regular branch; explicit non-CMC seed families without a conformal solution are known. [Isenberg and Ó Murchadha](https://arxiv.org/abs/gr-qc/0311057)
