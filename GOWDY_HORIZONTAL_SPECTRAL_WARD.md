# A target-rotation identity for horizontal spectral weight

The horizontal coordinate \(Q\) and the inverse height \(e^{-P}-1\) have identical two-point functions at **all** Euclidean times in the pinned hyperbolic chain. Their complete energy spectral measures therefore agree. The result also fixes the annealed horizontal conductance Green function on the finite spacetime graph. It uses the unbroken rotation about the common target pin and applies at any positive coupling. [Ground measure and graph](GOWDY_INTERACTING_VACUUM_MEASURE.md) · [Other lattice hyperbolic-symmetry Ward identities, Niedermaier, Seiler and collaborators](https://arxiv.org/abs/hep-th/0405163)

## The Poisson kernels and the conditional network

Write \(z=\rho e^{i\phi}\) in the unit disk with the pin at zero. Choose the Cayley chart
\[
 Q+iY=i(1+z)/(1-z),\qquad Y=e^{-P}.
\]
The unit-curvature metric is \(4|dz|^2/(1-|z|^2)^2\). A common target rotation multiplies every \(z_i\) by \(e^{i\theta}\). The two harmonic components are \(Y_i=1+2\operatorname{Re}\sum_{m\ge1}z_i^m\) and \(Q_i=-2\operatorname{Im}\sum_{m\ge1}z_i^m\). Fourier orthogonality in the common rotation gives, for each fixed configuration,
\[
 \overline{Q_iQ_j}=\overline{Y_iY_j}-1,\qquad
 \overline{Y_iY_j}=\frac{1-|z_i\overline z_j|^2}{|1-z_i\overline z_j|^2}
 =\frac{s_i+s_j}{1+\cosh d_{ij}},
 \qquad s_i=\cosh d(q_i,o).
\]
The bar denotes the normalized angular average and \(d_{ij}=d(q_i,q_j)\). This uses the ordinary disk Poisson kernel for each height. [Poisson kernel on a hyperbolic target](https://ems.press/content/serial-article-files/38172)

In the pinned spacetime graph, conditional on \(P\), the horizontal coordinates are centered Gaussian with the inverse of the Dirichlet Laplacian \(L_w\), \(w_{ij}=c_{ij}e^{P_i+P_j}\). Rotational invariance of the **full** measure therefore gives entry by entry
\[
 \boxed{\quad
 {\mathbb E}(L_w^{-1})_{ij}
 =\left\langle\frac{s_i+s_j}{1+\cosh d_{ij}}\right\rangle-1 .
 \quad}
\]
In particular \(\langle Q_i^2\rangle=\langle s_i\rangle-1\). Graph integrability follows from pinning. At a fixed physical spatial cutoff the Busemann exponential bounds justify taking the time-continuum and stationary limits of the covariance; the rotation argument also applies directly to the positive quantum ground. This is distinct from planar inversion of the edge conductances: even one edge from the pin has \(\langle e^{-P}\rangle=1\) and \(\langle e^P\rangle=\langle s\rangle>1\). The Ward average on a pair cannot be bounded by a function of its separation alone, since coincident shapes at arbitrary radius have \(\overline{Y_i^2}=s_i\).

## Equality on each energy window

Let \(\Omega\) be the invariant pinned ground, \(H\) the native Hamiltonian, and \(f_i\) real site weights. Write \(O_f=\sum_i f_i O_i\) and \(\mu_{O_f}(B)=\|1_B(H-E_0)O_f\Omega\|^2\), subtracting expectations when necessary. Let \({\cal J}=-i\partial_\theta\) on the angular orbit and let \(\Pi_m\) denote the projection onto total target charges \(+m,-m\) for \(m\ge1\). The rotation commutes with the dynamics. Since
\[
 P_i=-\log(1-\rho_i^2)-2\sum_{m\ge1}\operatorname{Re}(z_i^m)/m,
 \qquad Q_f\Omega=-i{\cal J}P_f\Omega ,
\]
the following holds for **every** Borel energy set \(B\):
\[
 \mu_{Q_f}(B)=\mu_{(Y-1)_f}(B)
 =\sum_{m\ge1}m^2\,
 \|1_B(H-E_0)\Pi_m P_f\Omega\|^2.
\]
The equality with the inverse-height measure follows by rotating the sine harmonic through angle \(\pi/(2m)\) separately on each orthogonal charge pair. Finite second moments of \(Y,Q\) at fixed cutoff make the coefficient sums norm convergent and put \(P_f\Omega\) in the domain of \({\cal J}\). The generator differentiates only the simultaneous target rotation.

These harmonics have independently measurable energy moments. Use \(H=-A\sum_i\Delta_i+V_{\rm bond}\) and its positive ground-state transform. On one disk, \(\|\nabla_{\mathbb H^2}\operatorname{Re}z^m\|^2=
m^2(1-\rho^2)^2\rho^{2m-2}/4\), with the same expression for the imaginary part. Hence the first energy moment of the \(m\)-th component of \(P_f\Omega\) is
\[
 A\sum_i f_i^2\,\langle(1-\rho_i^2)^2\rho_i^{2m-2}\rangle .
\]
That of \(Q_f\) is \(m^2\) times this expression. Summing yields \(A\sum_i f_i^2\langle s_i\rangle\) for \(Q_f\). For \(P_f\), the total first moment from target charges above \(M\) is exactly \(A\sum_i f_i^2\langle(1-\rho_i^2)\rho_i^{2M}\rangle\), bounded by \(A\sum_i f_i^2/(M+1)\). For \(A=1/(2Ia)\) and \(f_i=a f(ia)\), this tail bound is uniform under spatial refinement at fixed \(I>0\). It controls escape in target angular charge. Energy can still escape through excitations within a fixed charge.

## A bounded single-time test at fixed coupling

The \(m=1\) component of \(Q_f\) has total weight \(v_1=2\langle|\sum_i f_i z_i|^2\rangle\) and first energy moment \(b_1=A\sum_i f_i^2\langle(1-\rho_i^2)^2\rangle\). Markov's bound in this **single orthogonal sector** gives
\[
 \mu_{Q_f}([0,E_*])\ \ge\
 2\sum_{ij}f_i f_j
 \left\langle\frac{s_i s_j-\cosh d_{ij}}{(1+s_i)(1+s_j)}\right\rangle
 -\frac{A}{E_*}\sum_i f_i^2\langle(1-\rho_i^2)^2\rangle .
\]
The first term is \(v_1\), expressed entirely through measured distances from the common pin and between pairs. Its integrand is \(\operatorname{Re}(z_i\overline z_j)\in[-1,1]\). Therefore a positive limit inferior of this one-time, bounded alignment statistic is sufficient for uniform positive finite-energy weight in the original horizontal reading. Each \(m=1\) vector is orthogonal to the nondegenerate finite-chain vacuum. The inequality does not exclude collapse of weight towards zero energy in a refinement limit.

For an asymmetric finite graph with bonds \(1.1,0.8,1.4\) and two mobile vertices the three independent averaged inverse entries are \(0.5984370,0.1948070,0.5119449\). Direct integration of the height products reproduces them to \(1.2\,10^{-16}\). For the continuum-time quantum Hamiltonian with one mobile shape, two pins, \(A=0.5,\ J=1\), diagonalizing the centrifugal sectors gives horizontal weight \(0.326126\) below excitation energy 3, out of total \(0.355381\). The charge-one bound alone gives \(0.139270\). This verifies the mechanism at finite coupling and finite spatial size. A cutoff-independent lower bound on the bounded alignment statistic, or another way to control the energy distribution, is still needed for the fixed-coupling spatial continuum. [Reproduce the graph and spectral checks](scripts/tensor_gowdy_angular_spectral_ward.py)
