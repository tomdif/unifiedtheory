# A microscopic flux clock for colliding polarized cylindrical waves

A positive radial oscillator chain, two local phase-space loops and a massive matter probe give the classical polarized Einstein–Rosen metric, including overlapping incoming and outgoing pulses. The loops turn the physical energy current into a clock phase using the same linear gain that sets the strain. An exact finite-cell identity fixes the relative factor of two. There is also a positive candidate transfer operator for proper time at infinity. The construction assumes cylindrical symmetry, an areal radial coordinate, one polarization, and a particular apparatus for reading the metric. The relation between free cylindrical waves and vacuum GR in this sector is established physics. [Ashtekar and Pierri](https://arxiv.org/abs/gr-qc/9606085)

## Local microscopic operations

Let \(b_j,p_j\) be radial canonical oscillators. In laboratory time take
\[
 H_0=\sum_j {p_j^2\over2w_j}+\sum_j {s_j\over2}(b_{j+1}-b_j)^2,\qquad
 w_j=\rho_j a,\quad s_j=\rho_{j+1/2}/a,\quad \rho_j=(j+\tfrac12)a .
\]
Here \(a>0\) is the radial spacing; the regular axis has zero incoming flux. Use an outer boundary preparation to launch a coherent pulse, or take regular incoming scattering data. A distant fixed end gives a positive finite Hamiltonian with a Gaussian vacuum. In the continuum \(b_{tt}=b_{\rho\rho}+b_\rho/\rho\). This is the ordinary radial wave equation of a cylindrical laboratory medium. It places no Einstein equation on a clock.

On each link set \(v_j=p_j/w_j,\ \bar v_j=(v_j+v_{j+1})/2,\ d_j=(b_{j+1}-b_j)/a\), and define two orthonormal chiral combinations \(F_\pm=\sqrt{\rho_{j+1/2}/2}(\bar v_j\pm d_j)\). Assign half the energy of this link to the region on its left. Its exact energy current into that region is \(J_j=(s_j/2)\{b_{j+1}-b_j,\bar v_j\}\). The lattice Hamiltonian commutator gives \(\dot H_{\rm left}=J_j\) when there are no interior sources. The elementary square identity gives \(F_+^2-F_-^2=2J_j\) with the indicated operator ordering. The canonical flux vanishes in the static time-reversal-invariant vacuum. All subsequent energy measurements refer to excess above that vacuum.

Choose one measured linear strain gain \(\lambda\) so that \(\psi=\lambda\langle b\rangle\). In a clock tick of length \(\tau\) let the **same** gain apply displacements of length \(\lambda\sqrt{\tau}\,F\) in two conjugate directions \(X,P\) of an independent meter, \([X,P]=i\). The closed unitary square
\[
 e^{i uP} e^{i uX}e^{-i uP} e^{-i uX}=e^{i u^2},\qquad
 u=\lambda\sqrt{\tau}\,F,
\]
returns the auxiliary oscillator to its state for every spectral value of \(F\). Control this square on one arm of an interferometer. Use one positive square for \(F_+\) and one oppositely oriented square for \(F_-\) relative to the blank arm. The geometric phase uses \(\lambda^2\); choosing a different loop area, number of turns or relative gain would change the result. None of these changes follows from the oscillator Hamiltonian alone.

There is a controlled way to read the current of a quantum source. Use \(N\) independent identically prepared copies and scale each square side by \(1/\sqrt N\), measuring the mean of the squares across copies. At a fixed finite mesh and finite number of ticks the single-copy conditional amplitude is \(1+(i\lambda^2/N)\sum_n\tau\langle F_+^2(t_n)-F_-^2(t_n)\rangle+O(N^{-2})\). This follows by expanding the ordered product on Gaussian states with finite fourth moments of the quadratic forces. The free evolution sets the time arguments. Products on the same copy need not commute. Raising the amplitude to the \(N\)th power gives unit visibility and the indicated accumulated phase in the limit. The norm disturbance of the joint branch after removing that phase is \(O(N^{-1/2})\) on pure inputs at fixed setup. The same argument applies to a finite number of local meters and reference branches. Then take the time-step limit. For coherently displaced vacuum states the excess flux is exactly that of the classical displacement. This derivation does not replace the stress operator by the square of a quantum expectation on arbitrary states.

In this order of limits the phase \(\gamma\) reported at radius \(\rho\) obeys
\[
 \gamma_t=\lambda^2(F_+^2-F_-^2)_{\rm excess}
           =2\rho\psi_t\psi_\rho .
\]
A phase can be followed continuously, or read within an unambiguous small-signal chart. Start with a blank interior and no recorded phase there. Equivalently require zero enclosed energy and phase at each finite cut in the incoming remote past. Local energy conservation now implies the other equation
\[
 \gamma(t,\rho)=\int_0^\rho r(\psi_t^2+\psi_r^2)\,dr,\qquad
 \gamma_\rho=\rho(\psi_t^2+\psi_\rho^2).
\]
An arbitrary preload adds an arbitrary time-independent function of radius. Regularity fixes the axis value \(\gamma(t,0)=0\) but would not remove a wrong preload throughout an already excited interior. The nonlocal spatial energy reading in this solution was accumulated by a time-local current at each cut.

## Metric and optical comparison

Specify a massive probe port by its locally measured relative dispersion
\[
 E^2=p_\rho^2+e^{2\gamma-4\psi}p_z^2+
 {e^{2\gamma}\over\rho^2}p_\varphi^2+
 m^2e^{2(\gamma-\psi)} .
\]
One implementation away from the axis uses the corresponding three coefficients as symmetrized Dirac hopping speeds and \(m e^{\gamma-\psi}\) as a rest-energy port, with a constant number-dependent offset large enough for a positive one-particle lattice Hamiltonian on a bounded readout chart. Only the relative band dispersion is used. To use measured phases as classical controls, repeat/average over local readouts and work in the large-copy limit above. This coupling of massive rods and clocks to the recorded values is an input. The mass determines the metric scale, which the light cone alone leaves open.

The measured metric is
\[
 ds^2=e^{2(\gamma-\psi)}(-dt^2+d\rho^2)+e^{2\psi}dz^2+
                  \rho^2 e^{-2\psi}d\varphi^2 .
\]
Its two fiber Ricci equations vanish by the radial wave equation. Direct differentiation gives
\[
 R_{t\rho}=\gamma_t/\rho-2\psi_t\psi_\rho,\qquad
 R_{tt}+R_{\rho\rho}=2\gamma_\rho/\rho-2(\psi_t^2+\psi_\rho^2).
\]
The remaining difference is fixed by \(\gamma_{tt}-\gamma_{\rho\rho}=\psi_\rho^2-\psi_t^2\), which follows from the two clock readings and the same wave equation. Thus all Ricci components vanish on the regular exterior chart for arbitrary smooth polarized radial waves with compatible initial records. The clock responds during an overlap of both directions even when the instantaneous net flux vanishes. In contrast, substituting an independent multiple of the measured phase generally gives nonzero Ricci already at quadratic order in the incident waves.

For radial light write \(D_\pm=\partial_t\pm\partial_\rho\). Along \(\rho(t)=\rho_1\pm(t-t_1)\), \(D_\pm\gamma=\pm\rho(D_\pm\psi)^2\). Constancy of the coordinate null covector gives the ratio between frequencies measured by static receivers:
\[
 {\omega_2\over\omega_1}
 =\exp\left[\psi_2-\psi_1\mp
                 \int_{t_1}^{t_2}\rho(t)(D_\pm\psi)^2dt\right].
\]
The orbit area density is \(\rho\), with unit-determinant shape \(S=\mathrm{diag}(e^{2\psi}/\rho,\rho e^{-2\psi})\). Its comparison along an affinely parametrized null ray obeys \((\sqrt{\rho})''=-(\sqrt{\rho}/4)[2\psi'-\rho'/\rho]^2\). The cylindrical coordinates themselves contribute a shear to this congruence even in flat space. This frequency comparison need not be a permanent time shift at a fixed receiver.

For a regular finite-energy colliding pulse take \(b(t,\rho)=\operatorname{Re}[(1+it)^2+\rho^2]^{-1/2}\). Its enclosed energy vanishes as \(t\to-\infty\) at fixed radius. The current integral and the independent spatial energy integral agree; at \(t=0\) the current vanishes and \(\gamma=\lambda^2\rho^4/[4(1+\rho^2)^2]\). At \(\lambda=0.62,\ \rho=1.2\) the stored phase is \(0.0334710024\). Numerical differentiation of the matter metric at \(t=0.6,\rho=1.3\) gives maximum absolute Ricci component below \(10^{-9}\); a 25 percent increase of the flux gain gives \(0.0103163\). A separate outgoing probe frequency comparison gives \(0.798972189\). The finite-chain and single-square checks use the microscopic current and unitary displacements; the continuum pulse and curvature checks use the experimentally specified limiting response. [Executable checks](scripts/tensor_cylindrical_flux_clock.py)

## Boundary proper time at the quantum level

For the regular finite-energy classical sector with \(\psi_\infty=0\), write \(\gamma_\infty=cH_0\) in the chosen energy normalization (\(c=2\lambda^2\) for one classical chain and \(c=2\lambda^2/N\) if \(H_0\) denotes total energy of \(N\) identical copies). A clock at spacelike infinity reads \(d\tau=e^{cH_0}dt\); the corresponding spatial asymptotics are generally conical per unit axial length. If the boundary Hamiltonian is a function \(f\) of the canonical laboratory generator, its classical Hamiltonian velocity is multiplied by \(f'(H_0)\). The recorded proper clock and a zero vacuum offset give \(f(E)=(1-e^{-cE})/c\). This is the familiar nonlinear energy relation of the reduced Einstein–Rosen theory, in the present normalization.

There is a positive quantum transfer that realizes exactly this function of a nonnegative vacuum-subtracted \(H_0\). At Euclidean proper time \(\tau\), sum the free Euclidean transfer over \(n\) clock jumps of laboratory duration \(c\), with \(n\) Poisson distributed of mean \(\tau/c\):
\[
 T(\tau)=e^{-\tau/c}\sum_{n=0}^\infty {(\tau/c)^n\over n!}e^{-ncH_0}
        =\exp[-\tau(1-e^{-cH_0})/c].
\]
This is a positive semigroup with a bounded self-adjoint generator. It determines a unitary real proper-time evolution by spectral calculus. A nonnegative clock process with stationary independent increments and this exact energy response has this same distribution, by uniqueness of its Laplace transform. A real-time stochastic average of unitaries would instead dephase a superposition. For a laboratory gap \(\omega\) above \(E\) the proper-time gap is \(e^{-cE}(1-e^{-c\omega})/c\), which can be tested independently of a classical redshift. This extension assumes the same energy function acts on the quantum spectrum and supplies a common boundary clock. The local phase-meter experiment alone does not derive that global quantum prescription.

This gives an explicit mechanism for the nonlinear lapse of a colliding cylindrical wave, after specifying the microscopic circle, one polarization, a unit displacement loop, a common linear gain and the material readout. It does not establish an unrestricted local quantum Hamiltonian constraint, both interacting polarizations on arbitrary backgrounds, or a four-dimensional continuum quantum vacuum.

An exchange measurement using the full transverse precision extends the flux readout to both interacting polarizations. [Two-polarization measurement and flat calibration](CYLINDRICAL_TWO_SHEAR_VACUUM_CLOCK.md)
