# A signed lapse measurement on the finite spin parent

The original scalar constraint already contains the flat trace-reversed lapse Hessian. Its coefficient in a local clock is undetermined by the uniform Hamiltonian, even when every local energy density must be positive. An explicit odd coframe measurement distinguishes the choices at finite spin capacity.

## Finite local densities with the same total energy

Write the [spin parent](TENSOR_WAVE_VOLUME_LIMIT.md) as a fast positive form plus its wave energy. For each site set
\[
 A_x=(bB)_x,\qquad X_x=(A_x+A_x^\dagger)/\sqrt{2}=(bQ)_x .
\]
Here \(B\) has the finite-spin lowering normalization, \(Q=(B+B^\dagger)/\sqrt{2}\), and \(b\) is the real-space scalar row of the original constraint operator \(C=\begin{pmatrix}G^\dagger\\b\end{pmatrix}\). All the statements below hold for every capacity \(R\ge1\) and periodic volume unless a specific test is named. The scalar row has zero sum and \(bG=0\) exactly. Therefore \(\sum_x A_x=0\). For \(d_0>0\) and \(|\zeta|\le 1\), assign the scalar slot a positive density
\[
 h_x(\zeta)=\tfrac{1+\zeta}{2}(A_x+d_0)^\dagger(A_x+d_0)
          +\tfrac{1-\zeta}{2}(A_x-d_0)^\dagger(A_x-d_0)
 =A_x^\dagger A_x+d_0^2+\sqrt{2}\,\zeta d_0 X_x .
\]
Keep the other densities fixed. Every positive lapse gives a positive scalar energy. Uniform summation gives exactly the original scalar penalty plus the same constant for all \(\zeta\). Restoring the original fast multiplier multiplies this whole slot by \(R^2\). If \(P\) projects onto the exact fast kernel, then \(A_x P=0\) and \(P h_x(\zeta)P=d_0^2 P\). This identity controls a single compression. A probe which excites the normal directions can distinguish the choices.

## Flat Hessian and its exact normal meter

Take physical-position Fourier components, with \(d_i=2\sin(q_i/2)\) and \(\ell=d^Td\). Undo the placement phases \(\exp[i(q_i+q_j)/2]\) when passing from site labels to physical components. In the Frobenius basis \((h_{xx},h_{yy},h_{zz},\sqrt2 h_{xy},\sqrt2 h_{yz},\sqrt2 h_{zx})\), the [native stencil](COMPACT_TENSOR_CONSTRAINTS.md) has symbol
\[
 b(q)h=(dd^T-\ell I):h,\qquad b(q)b(q)^\dagger=2\ell^2.
\]
The matrix \(dd^T-\ell I\) has eigenvalues \(0,-\ell,-\ell\), so its Frobenius norm squared is \(2\ell^2\). Since \(bG=0\), \(C^\dagger Cb^\dagger=2\ell^2 b^\dagger\). With spacing \(a\), on fixed smooth Fourier modes
\[
 -\frac{b^\dagger N}{2a^2}\longrightarrow
 \tfrac12(\partial_i\partial_jN-\delta_{ij}\Delta N).
\]
This is the flat force covector \(-dV[N]\) in [the curved-clock test, §21](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#21-which-time-metric-does-a-spatially-varying-quantum-clock-select), if \(V[N]\) assigns coefficient \(+1/(2a^2)\) to \(\sum_x N_x(bh)_x\) with the same lattice integration convention. Here \(h=\langle Q\rangle\), so the first moment and its derivative follow directly from the finite operator. The family of local densities leaves its coefficient and sign free. It supplies no choice of a nonlinear extension to curved metrics.

For \(X_N=\sum_xN_xX_x\), the empty occupation preparation \(\Omega\) obeys \(B_jB_k^\dagger\Omega=\delta_{jk}\Omega\). Identifying the normalized one-particle vectors \(B_j^\dagger\Omega\) with coordinate unit vectors gives
\[
 X_N\Omega=b^\dagger N/\sqrt2,\qquad
 \|X_N\Omega\|^2=\sum_q\ell(q)^2|\widehat N(q)|^2,\qquad
 \operatorname{Re}\langle\Omega,Q_jX_N\Omega\rangle=(b^\dagger N)_j/2 .
\]
The Fourier transform here is unitary. The meter vanishes at constant lapse, and for each nonzero momentum its excitation lies in the fast eigenspace of eigenvalue \(2\ell^2\). The mixed matrix element sets the sign with respect to an independently calibrated orientation of the coframe probe.

## What even observables can see

Occupation parity \(Z=(-1)^{\sum_xN_x^{\rm occ}}\) commutes with the uniform parent, and \(Z h_x(\zeta) Z=h_x(-\zeta)\). Every sequence of density insertions evolved under the uniform parent has identical expectation at \(\pm\zeta\) in a parity-invariant state. Other homogeneous Hamiltonian data also agree since the total operator is the same. Density correlations can distinguish different absolute gains. Requiring *every* inhomogeneous clock to commute with \(Z\) would set the odd improvement to zero.

A true ground state \(\Psi_0\) of the uniform \(H\) permits an independent signed dynamical test. Define \(K_\pm=\sum_x N_xh_x(\pm\zeta)\) in scalar-density units, \(E_0=\inf\operatorname{spec}H\), and \(\Delta K=K_+-K_-=2\sqrt2\,\zeta d_0 X_N\). The nested commutator has the exact ground expectation
\[
 \langle [[H,\Delta K],X_N]\rangle_0
 =-4\sqrt2\,\zeta d_0\langle X_N\Psi_0,(H-E_0)X_N\Psi_0\rangle .
\]
Strict negativity at positive gain requires weight at positive excitation energy. The [executable test](scripts/tensor_lapse_improvement.py) evaluates both sides independently for the two-site periodic carrier with the original \(U=1,r=0.4,g=0.2\) wave energy, \(H=R^2D+F\), \(d_0=0.3,\zeta=0.7\), and positive lapse \(N=(1+1/\sqrt2,1-1/\sqrt2)\). It separately checks the empty meter, fast-kernel compression, parity conjugation, and the full three-dimensional staggered Fourier stencil.

| Capacity | Dimension | Fast kernel dimension | Native ground energy | Empty meter squared | Signed double commutator |
|---:|---:|---:|---:|---:|---:|
| 1 | 49 | 13 | 3.6538238 | 16 | −16.12729786 |
| 2 | 784 | 82 | 4.3602118 | 16 | −252.67699706 |

The result identifies a finite-range ambiguity in assigning the uniform spin energy to proper lapse. Measuring a signed, inhomogeneous response couples to the normal sector. A complete microscopic derivation would have to identify what physical apparatus or dynamical term fixes that response and its curved-background dependence.

## Reading the sign with a dynamical clock

On the native two-site periodic carrier the scalar rows are exact opposites, \(A_1=-A_0\). The two even energies \(A_x^\dagger A_x+d_0^2\) therefore coincide as operators. Let \(m=(1,-1)/\sqrt2\) and couple a two-level clock of gap \(\Delta>0\) through the two positive lapse operators \(1+\lambda m_x\tau_z\), with \(|\lambda|<\sqrt2\). Apply these lapses specifically to the scalar energy densities, with their native multiplier \(R^2\). Other spin energies have uniform lapse. Relative to the common additive constant, the exact Hamiltonian in the clock's \(\tau_x\) basis is
\[
 \mathbb H(g)=H+\tfrac{\Delta}{2}(1-\tau_x)+gX_m\tau_z
 =\begin{pmatrix}H&gX_m\\gX_m&H+\Delta\end{pmatrix},
 \qquad g=R^2\sqrt2\,d_0\lambda\zeta .
\]
This cancellation uses the two-site domain and the designated scalar coupling. Lapsing the other densities on a larger lattice can introduce additional terms. The finite model is real in the occupation basis, and its signed meter \(X_m\tau_z\) is real and symmetric.

For an energy \(E<E_0+\Delta\), eliminating the excited clock component from an eigenvector \((\psi,\eta)\) gives the exact reduced operator and recovered component
\[
 H_{\rm eff}(E)=H-g^2X_m(H+\Delta-E)^{-1}X_m,
 \qquad \eta=-g(H+\Delta-E)^{-1}X_m\psi .
\]
The reduced operator loses the sign at every order. Spin parity conjugates \(\mathbb H(g)\) to \(\mathbb H(-g)\) while leaving all clock-only operators invariant. Hence even the full time histories of clock-only correlations in corresponding initial states cannot distinguish the signs.

In a normalized joint eigenstate the recovered component instead gives
\[
 \langle X_m\tau_z\rangle=-2g\langle X_m\psi,(H+\Delta-E)^{-1}X_m\psi\rangle .
\]
At the ground energy this has sign opposite to \(g\) whenever the bare ground \(\Psi_0\) obeys \(X_m\Psi_0\ne0\). Indeed, \((\Psi_0,0)\) has energy expectation \(E_0\) and is not an eigenstate at nonzero \(g\). Its variational upper bound is strict. If \(X_m\psi=0\) in a joint ground, elimination would then imply \(H\psi=E\psi\) with \(E<E_0\), a contradiction. Thus the ground itself supplies a signed **relative** reading when the orientations of the rod and clock domains are specified.

One can read the same sign spectroscopically near zero gain using independent static fields \(u X_m+v\tau_z\). Denote the resulting ground energy by \(E(g,u,v)\) and suppose the finite bare ground is simple. At \(g=0\) the first gain derivative factors as \(\langle X_m\rangle_u\langle\tau_z\rangle_v\). Differentiating in the two biases gives
\[
 \left.\partial_g\partial_u\partial_v E\right|_{0}
 =\frac4\Delta\langle X_m\Psi_0,(H-E_0)^{-1}_{\perp}\,X_m\Psi_0\rangle>0 .
\]
Here parity gives \(\langle X_m\rangle_0=0\). Four ground-energy readings at biases \((\pm u,\pm v)\) determine the mixed response to leading order. The response changes sign on reversing the gain. This uses independently oriented rod and clock biases and does not extract net work from a reversible cycle.

The [dynamical clock test](scripts/tensor_lapse_dynamical_clock.py) uses \(\Delta=1.25,d_0=0.30,\lambda=0.60,\zeta=0.70\). It constructs the clock coupling from the two positive densities, checks the exact eliminated component, and compares the mixed response at weak gain to the bare-spin resolvent. It also compares the mixed susceptibility with the four-energy measurement at \(R=1\).

| Capacity | Gain \(g\) | Energy lowering | Joint covariance | Mixed slope from bare resolvent | Mixed slope from coupled ground |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.178190909 | 0.000382443 | −0.004329069 | 0.039660817 | 0.039660839 |
| 2 | 0.712763635 | 0.020974261 | −0.065430212 | 0.120363707 | 0.120363760 |

If \(\zeta\) is a free classical dial with \(|\zeta|\le1\) and zero bare dial energy, minimizing the joint ground energy selects maximal absolute gain. The ground energy is even and concave in \(g\), and strictly below \(E(0)\) for every nonzero \(g\), so it decreases strictly with \(|g|\). The two signs remain exactly degenerate. For a two-state quantum dial with \(\zeta=\zeta_0\sigma_z\) and unbiased tunneling proportional to \(1-\sigma_x\), the symmetry \(\sigma_x Z\) forces zero mean dial sign in every nondegenerate ground. A signed energy preference at weak coupling requires a rod-clock correlation or a relative orientation supplied by additional dynamics. The endpoint magnitude in the free-dial example depends on the chosen allowed interval and bare dial energy.
