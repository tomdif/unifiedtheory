# A positive local collar for the outgoing Gowdy scalar on a spacelike graph

Consider a real polarized Gowdy field on the circle with areal time \(T>0\), angle \(Z\), measure \(dZ/(2\pi)\), and local infrared regulator \(m>0\). The wave equation and outgoing mode normalization come from the separate uniform-time construction,

\[
 \partial_T(T\partial_T\phi)-T(\partial_Z^2-m^2)\phi=0,\qquad
 u_n(T,Z)=\frac{\sqrt\pi}{2}H_0^{(2)}(q_nT)e^{inZ},\qquad
 q_n=\sqrt{n^2+m^2}.
\]

For every smooth positive periodic \(f\) with \(\|f'\|_\infty<1\), the positive static, local, one-particle Hamiltonian below has a kernel reproducing exactly the outgoing Cauchy data at \(T=f(Z)\). Its coefficients specify an additional imaginary-time evolution. Identifying them with a physical inhomogeneous operation of the original real half-space pin would require a further derivation. [Uniform half-space construction](scripts/tensor_gowdy_harmonic_extension.py) and [Cauchy clock construction](GOWDY_LOCAL_CLOCK_WAVE.md).

## Analytic extension and positive bulk norm

Write \(z=Z,\ y\geq0\). Use the same contour for every mode,

\[
 F=\sqrt{f(z)^2+y^2},\quad w=F-iy,\quad
 d=F_y=y/F,\quad b=F_z=ff'/F,\quad J=1+id.
\]

Each extended field \(\Phi_n=u_n(w,z)\) decays exponentially as \(y\to\infty\) and obeys

\[
 \nabla\!\cdot(A\nabla\Phi_n)-m^2 M\Phi_n=0,\quad
 A=w\begin{pmatrix}(1-b^2)/J&-ib\\-ib&J\end{pmatrix},\qquad M=wJ.
\]

Indeed the horizontal Wick variable \(\tau=i(w-T_{\rm ref})\) gives \(\partial_\tau(w\partial_\tau\Phi)+w(\partial_Z^2-m^2)\Phi=0\). Pullback of its divergence form with \(\tau_y=J,\tau_z=ib\) gives \(A\), with Jacobian \(J\). This only requires smoothness of the real graph \(f\).

Let \(K=(A+A^\dagger)/2=\operatorname{Re}A\) and \(M_R=\operatorname{Re}M=F+yd\). Both are positive everywhere, including for large tilt,

\[
 K_{yy}=(1-b^2)\frac{F-yd}{1+d^2}>0,\qquad
 K_{yz}=-yb,\qquad \det K=f^2(1-f'^2)>0.
\]

The physical graph momentum density is \(\pi_f=f(\phi_T+f'\phi_Z)\), with \(\phi_Z\) evaluated at fixed \(T\). At the boundary \(\Phi_y=-i\phi_T,\ \Phi_z=\phi_Z+f'\phi_T\). The inward conormal is therefore

\[
 (A\nabla\Phi)_y\big|_{y=0}=-i\pi_f .
\]

For outgoing finite sums the Green identity is

\[
 i\int(\bar\phi\,\pi_\psi-\bar\pi_\phi\,\psi)\frac{dz}{2\pi}
 =2\int\left[(\nabla\Phi)^\dagger K\nabla\Psi+
        m^2 M_R\bar\Phi\Psi\right]dy\,\frac{dz}{2\pi}.
\]

Integrate the diagonal equation against \(\bar\Phi\), take its real part using the inward conormal with the minus sign from the lower endpoint, then polarize. The Klein–Gordon form on the left is conserved. On a constant graph the Wronskian gives \(iT(\bar u_n\partial_Tu_n-\partial_T\bar u_n\,u_n)=1\), and the spatial integral removes the cross terms. Thus the collar norm squared of an outgoing sum with coefficients \(c_n\) is \(\sum |c_n|^2\). For the scaled field \(\xi=\sqrt T\,\phi\) its graph data are \((\sqrt f\,\phi,\ \pi_f/\sqrt f+\phi/(2\sqrt f))\).

## A positive Hamiltonian and its complete kernel

Take the bosonic one-particle space \(L^2(dy\,dz/(2\pi);\mathbb C^2\oplus\mathbb C)\). For components \((v,h)\) set \(P=(2K)^{1/2}\), \(\Phi=h/(m\sqrt{2M_R})\). Define first-order local constraint rows by

\[
 R_1(v,h)=v-P\nabla\Phi,\qquad
 R_2(v,h)=\nabla\!\cdot(AP^{-1}v)-m^2M\Phi .
\]

Use the maximal distributional graph domain on \(y>0\) where both rows are in \(L^2\), with free boundary trace at \(y=0\). The operator \(R=(R_1,R_2)\) is densely defined and closed. Interior smooth compactly supported triples give density, and convergence in the graph norm passes to the distributional equations on compact subsets. The positive self-adjoint pin is \(R^\dagger R\). Its zero modes are exactly the finite-energy weak solutions encoded as \((P\nabla\Phi,m\sqrt{2M_R}\Phi)\). The boundary field and momentum are the trace \(\phi\) and the flux \(i(AP^{-1}v)_y\), interpreted distributionally.

1. **A trace fixes at most one finite-energy solution.** On bounded strips the bulk energy controls \(H^1\), including the \(H^{1/2}\) boundary trace. At large \(y\) it is comparable, with graph-dependent positive constants, to the integral of \(y^{-1}|\Phi_y|^2+y|\Phi_z|^2+m^2y|\Phi|^2\). Rescaling the derivatives by \(y^{\mp1/2}\) and using the determinant bound proves this comparison. For zero trace test the weak equation with \(\chi_R\bar\Phi\), where the cutoff is one on \([0,R]\), supported in \([0,2R]\), with \(|\chi_R'|\le C/R\). On \([R,2R]\), \(|A_{yy}|\le Cy,\ |A_{yz}|\le C\). Cauchy–Schwarz with the weighted tail bound makes the cutoff error tend to zero at each fixed \(m>0\). The real part then gives zero total energy and \(\Phi=0\). Zero-trace density on bounded strips justifies the test.

2. **Every \(H^{1/2}\) trace has an outgoing extension.** Evolution between a positive constant slice and the graph is bounded and invertible on \(H^{1/2}\oplus H^{-1/2}\). Apply the hyperbolic energy estimate on \(H^1\oplus L^2\), duality using symplectic flux for \(L^2\oplus H^{-1}\), and interpolation. With \(T_0<\min f\), the interpolating graphs \(T=(1-s)T_0+s f(z)\) are uniformly spacelike. The initial Hankel positive/negative decomposition is bounded in these norms by its large-\(|n|\) asymptotics and Wronskian, with \(m>0\) controlling \(n=0\). On the graph use \(a,b=(\omega^{1/2}\phi\ \mathbin{\pm}\ i\omega^{-1/2}\pi_f)/\sqrt2\), \(\omega=(1-\partial_z^2)^{1/2}\). The conserved form is \(\|a\|^2-\|b\|^2\). If \((\alpha,\beta)^t\) is the outgoing column of the symplectic transport, preservation of the form by it and its inverse gives \(\alpha^\dagger\alpha\ge I,\ \alpha\alpha^\dagger\ge I\). Hence \(\alpha\) is invertible. On this subspace \(b=S a,\ S=\beta\alpha^{-1}\) satisfies \(I-S^\dagger S=(\alpha^{-1})^\dagger\alpha^{-1}\), giving \(\|S\|<1\). The outgoing trace \(\omega^{-1/2}(I+S)a/\sqrt2\) reaches all of \(H^{1/2}\). Approximation of its outgoing coefficients by finite sums converges in collar energy by the isometry, preserving the weak equation and trace.

Subtract the extension in the second step and apply the first. This proves that the closed span of the specified modes is the entire zero band. The result holds at fixed \(m>0\) without a uniform spectral gap assumption. The ordinary Fock vacuum and these one-particle readouts give the outgoing Gaussian. Adding a positive constant chemical potential before second quantization selects the empty state as the unique ground state while preserving these one-particle eigenvectors.

## Graph transport and the zero harmonic

Let \(E_f\) map the normalized outgoing coefficient sequence isometrically into the collar at \(f\). Physical Cauchy transport of the given wave identifies its solution coefficients at different graphs, giving \(E_gE_f^\dagger\) between bands. Composition obeys \(E_hE_g^\dagger E_gE_f^\dagger=E_hE_f^\dagger\), and Fock second quantization preserves composition. The uniform-time physical readouts evaluated at several times give spacelike-graph correlations directly. Inferring the same transport from adiabatic motion of the new pin would require computing its connection. Local proper-time constraints and autonomous selection of the graph also remain open.

Keep all harmonics for causality. In this Fourier convention the zero oscillator gives

\[
 \lim_{m\downarrow0}2\,\operatorname{Im}
       [u_0(T_1)\bar u_0(T_2)]=\log(T_2/T_1).
\]

Finite-speed propagation makes the full commutator vanish at spacelike separation. Deleting \(n=0\) leaves the negative of the displayed term there in the massless limit. The outgoing zero-mode variance grows as \((\log m)^2/\pi\). A regular homogeneous massless state can independently be prepared for the canonical pair \(Q+P\log(T/T_*)\), \([Q,P]=i\), by matching its covariance with an \(m\)-dependent squeezed state on the slice \(T_*\). This changes the zero-mode two-point function while preserving the same causal commutator. Exact collar completeness above was proved with the regulator in place.

The executable checks the conormal, positive determinant, divergence equation, mixed bulk Gram matrix, and zero-harmonic cancellation. [Numerical reproduction](scripts/tensor_gowdy_graph_collar.py).
