# Proper volume as a clock for a compact vacuum wave

A nonzero Fourier shape on a marked three-torus admits both transverse area and total proper volume as intrinsic clocks. The volume-time Hamiltonian is positive, the wave evolves, and no negative volume sum rule acts on its physical Hilbert space. Its stationary time generator has infimum zero and **no normalizable ground**. This is a quantization after restricting the classical vacuum equations to a symmetry sector. It does not implement a constraint on the unreduced microscopic spin Hilbert space. A separate standing-wave calculation below treats a genuinely spatially inhomogeneous volume profile. [Microscopic motivation and signed volume sum rule](VOLUME_SCREEN_INDUCED_CURVATURE.md) · [Earlier full polarized area-clock quantization](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#17-the-closed-spatial-slice-in-the-quantized-polarized-sector)

## A rotating transverse shape with a nonlinear amplitude

Use the calibrated target metric on transverse area \(A>0\), longitudinal log length \(\rho\), and unimodular transverse metric \(M\). In hyperbolic polar coordinates for shape it is
\[
 G=\alpha\left[-2dA\,d\rho-\frac{dA^2}{2A}
            +\frac A2(dr^2+\sinh^2r\,d\vartheta^2)\right],\qquad\alpha>0 .
\]
Normalize the spatial integral to one and let \(z\) have period \(2\pi\). Choose \(A,\rho,r,\theta\) depending only on the evolution parameter, with \(\vartheta=\theta+nz,\ n\in\mathbb Z\setminus\{0\}\). Concretely
\[
 M=\cosh r\,I+\sinh r
 \begin{pmatrix}\cos\vartheta&\sin\vartheta\\ \sin\vartheta&-\cos\vartheta\end{pmatrix}.
\]
The target angle shift is an isometry, the spatial shape speed has squared norm \(n^2\sinh^2r\), and the local translation constraint is \(n p_\theta=0\). With \(p_\theta=0\) the angle equation is satisfied, the area and longitudinal equations have spatially constant sources, and the radial equation contains the full \(n^2\sinh r\cosh r\) restoring force. No other Fourier component is sourced. For \(\dot r\sinh r\ne0\), the target image has rank two, though there is just one independent shape amplitude after translation reduction. The transverse coframe rotates by half the target angle. The spatial data are locally of Bianchi VII\(_0\) type; the associated continuous rotation generally does not descend to the marked transverse torus. These data do not represent an independently adjustable wave packet. [Axial target and normalization](EXCHANGE_CLOCK_SPATIAL_SHIFT.md)

The local densitized normal constraint (its area improvement vanishes in this sector), multiplied by \(\alpha A\), is
\[
 C=-A p_A p_\rho+\frac14p_\rho^2+\mathcal K+
                \frac{\alpha^2n^2 A^2}{4}\sinh^2r,\qquad
 \mathcal K=p_r^2+\frac{p_\theta^2}{\sinh^2r}.                         \tag{1}
\]
For a direct spacetime check set \(A=t,\ -p_\rho=\alpha\) and choose zero shift and proper lapse \(e^\rho\). Then
\[
 r''+r'/t+n^2\sinh r\cosh r=0,\qquad
 \rho'=-1/(4t)+t(r'^2+n^2\sinh^2r)/4 .
\]
The checker constructs \(g=e^{2\rho}(-dt^2+dz^2)+tM_{ab}dy^a dy^b\) and its full coordinate Ricci tensor. On a changing finite-amplitude \(n=2\) solution the largest of all Ricci components was \(7.8\times10^{-16}\).

## Area time gives a first-order constraint

Set \(u=\log A,\ k=-p_\rho>0\). Multiplication of (1) by \(1/k\) gives \(p_u+H_u=0\), with \(p_u=A p_A\) in these variables and
\[
 H_u(k)=\frac k4+\frac{B(u)}k,\qquad
 B(u)=\mathcal K+\frac{\alpha^2n^2}{4}e^{2u}\sinh^2r .
\]
Quantize \(\mathcal K\) by the Friedrichs Laplace–Beltrami operator \(-\hbar^2\Delta_{H^2}\). Rigid translations act by \(\theta\mapsto\theta+n\delta\); averaging leaves the azimuthally invariant space \(\mathcal H_r=L^2(\mathbb R_+,\sinh r\,dr)\) with the regular radial domain at the origin. This ordering is a choice. The Hamiltonian is positive for every \(k>0\). Its closed kinetic and potential forms share a time-independent form domain on compact \(u\)-intervals. Their derivatives are bounded by the forms there, yielding unitary time evolution by the quadratic-form evolution theorem. Taking direct integrals gives the positive physical space \(L^2(\mathbb R_+,dk;\mathcal H_r)\) for the *rescaled* first-order constraint. The weight associated to other choices of constraint multiplier must be accounted for separately.

This representation can be obtained by imposing the first-order constraint. Multiplication by the propagator on histories conjugates \(p_u=-i\hbar\partial_u\) to \(p_u+H_u\) on its transported self-adjoint domain. Since \(u\in\mathbb R\), the reference momentum has no half-line boundary. The constant histories in the transported representation are distributional constraint solutions with finite physical initial-data norm.

The normalized proper volume is \(W=Ae^\rho\). Classically \(d\log W/du=1-\partial_k H_u=3/4+B(u)/k^2>0\). A quantum measurement at fixed \(k\) uses states \(\psi_k(u)\) prepared with the same initial shape and phase at nearby \(k\). For smooth packets in the common form domain,
\[
 \frac{d}{du}\left[u-i\hbar\langle\psi_k,\partial_k\psi_k\rangle\right]
        =\frac34+\frac{\langle B(u)\rangle_{\psi_k}}{k^2}.               \tag{2}
\]
The identity follows by differentiating the Schrödinger evolution. A time-independent change of the initial relative phase alters only the integration constant. This is a volume-rate signal from the evolving shape. It uses no self-adjoint operator \(-i\hbar\partial_k\) canonically conjugate to a momentum restricted to a half-line. A finite radial calculation gave log-volume phase change \(0.64182294\) both from two neighboring \(k\) evolutions and from integrating (2); the physical mean \(\langle\sinh^2r\rangle\) changed from \(0.6885262\) to \(0.7309833\).

## Total-volume time and its exact unitary propagator

Use canonical coordinates \(T=\log W=\log A+\rho,\ x=\log A-2T/3\). Then \(p_x=A p_A-p_\rho\) and \(P_T=p_\rho+2p_x/3\), and (1) becomes
\[
 C=-\frac34P_T^2+\frac13 p_x^2+\mathcal K+
       \frac{\alpha^2n^2}{4}e^{2x+4T/3}\sinh^2r .
\]
On the expanding branch \(P_T<0\) the reduced generator is
\[
 H_T=\frac2{\sqrt3}
       \sqrt{\tfrac13p_x^2+\mathcal K+\tfrac14\alpha^2n^2e^{2x+4T/3}\sinh^2r}.
\]
The square root of the positive Friedrichs operator defines this ordering on \(L^2(\mathbb R,dx)\otimes\mathcal H_r\). It gives an explicit exact propagator. Let \(S(T)=\exp[i(2T/3)p_x/\hbar]\), so \(H_T=S(T)H_0S(T)^\dagger\). In the translated frame the stationary generator is \(K=H_0+2p_x/3\), the classical conserved \(-p_\rho\). The square-root operator inequality \(H_0\ge(2/3)|p_x|\) gives \(K\ge0\) on \(\operatorname{Dom}H_0\). Take its nonnegative Friedrichs extension \(K_F\). Then
\[
 U(T,T_0)=S(T)e^{-i(T-T_0)K_F/\hbar}S(T_0)^\dagger
\]
is a unitary propagator with the indicated Schrödinger generator on the common differentiable tests. The construction uses translation on the full \(x\)-line. A finite Dirichlet-box test separately evolved the instantaneous positive square root and retained unit norm; halving the time step changed the final wave by \(2.31\times10^{-5}\).

There is no passive normalizable ground of \(K_F\). For regular compact radial tests the integral of \(|f'+f/2|^2\sinh r\) gives \(-\Delta_{H^2}|_{m=0}\ge1/4\). Thus
\[
 K_F\ge\sqrt{(2p_x/3)^2+\hbar^2/3}+2p_x/3 ,
\]
as a form bound, by closure of the initial Friedrichs form. The right side has positive expectation on every nonzero vector in its form domain. To see that the infimum is nevertheless zero, multiply a fixed, real, normalized compact smooth wave by \(e^{-iPx/\hbar}\). The potential expectation stays fixed. Cauchy–Schwarz bounds the expectation of \(K_F\) above by \(\sqrt{(2P/3)^2+C_*}-2P/3\) with \(C_*\) independent of \(P\). It tends to zero. Positive physical evolution and the existence of a microscopic lowest-energy constraint state are different requirements here.

Reduction before quantization matters. For a solution of \((p_T+H_T)\Psi=0\), one has \(p_T^2\Psi=H_T^2\Psi+i\hbar\,\dot H_T\Psi\) on smooth tests. Squaring the moving Hamiltonian without this term gives a different constraint. The two intrinsic-clock constructions are consistent with the same classical dynamics; equivalence of all their quantum observables has not been assumed.

## The volume sum rule

The proper unit-lapse density integrated on this unit coordinate volume is \(C/(\alpha W)\). On the kinematic space any symmetric ordering with the same quadratic principal part gives
\[
 [F(W),[H_{\rm proper},F(W)]]
       =-\frac{3\hbar^2}{2\alpha}W F'(W)^2 .
\]
The coefficient matches the full ADM volume test for \(\alpha=2a\). Yet kinematic multiplication by \(F(W)\) fails to preserve physical solutions of the volume-time constraint, since \([p_T+H_T,F(e^T)]=-i\hbar e^T F'(e^T)\). On a physical slice at reading \(T\) the clock volume is \(e^T I\); the independently measured shape still has the nontrivial dynamics above. Consequently the negative double commutator is not a ground-state spectral sum for the positive physical generator.

## A genuinely inhomogeneous standing-wave volume

For comparison take the normalized polarized area-time equations \(c_z=\pi\phi_z\), \(\partial_A c=-1/(4A)+(\pi^2/A+A\phi_z^2)/2\) from the full polarized sector. A single reflected standing mode \(\phi=\sqrt2\,q\cos nz,\ \pi=\sqrt2\,p\cos nz\) is dynamically consistent because the polarized shape equation is linear. It obeys the integrated momentum constraint at every time. Direct spatial integration gives
\[
 c(z)=\bar c+\tfrac12pq\cos(2nz),\qquad
 \frac{W}{A e^{\bar c}}=I_0(pq/2).
\]
The ratio compares proper volume with the geometric mean of the longitudinal rod and is invariant under translating the origin. After fixing a standing-wave origin a residual half-period shift sends \((q,p)\mapsto(-q,-p)\). The even oscillator space accommodates the following observable and its vacuum. Choose symmetric product \(D=(qp+pq)/2\); it is the self-adjoint dilation generator. Spectral calculus gives a positive observable \(I_0(D/2)\). This quantization of a finite-mode ratio is not a construction of a pointwise metric operator for the full continuum field.

For a centered Gaussian oscillator ground \(\langle e^{i\tau D/\hbar}\rangle=(\cosh\tau)^{-1/2}\), directly from overlap with the dilated wavefunction. At \(\hbar=1\), the necessary continuation for \(s=\cos\theta/2\) is integrable even in squared norm. Consequently the mean ratio is
\[
 \langle I_0(D/2)\rangle=\frac1{\pi}\int_0^\pi
             \frac{d\theta}{\sqrt{\cos(\cos\theta/2)}}=1.03308669\ldots .
\]
The numerical check also evaluated the Gaussian overlap by independent quadrature. No assertion about the unresolved homogeneous factor \(e^{\bar c}\) is needed for this normalized measurement. [Polarized Gowdy quantization](https://arxiv.org/abs/gr-qc/0603006) · [Four-curvature, intrinsic-clock propagation and volume checks](scripts/tensor_intrinsic_torus_wave_clock.py)
