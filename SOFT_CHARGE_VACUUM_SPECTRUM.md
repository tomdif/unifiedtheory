# The same matter Ward charge at finite time resolution

For the ordinary onsite normal-ordered quartic of the [elastic collision test](LATTICE_SOFT_GRAVITON_COLLISIONS.md), improving the one-particle dispersion controls low-energy scattering. Virtual high-energy states give a different test. Here all response statements are coefficients of perturbation theory at finite cutoff; comparison with the [filtered-interaction result](INTERACTING_VACUUM_SPATIAL_CHARGE.md) requires keeping the choice of microscopic Hamiltonian fixed.

Let \(Q_0=\sum_p f_R(ap_i)n_p/a\) for one spatial direction, \(H=H_0+\lambda H_1\), and \(B=[H_1,Q_0]\). Let \(dW(\omega)\) be the free-vacuum spectral measure per volume of \(B\Omega\). With \(\theta=ap\), \(\omega=\sum_j E_j\), the norm after time smearing has the explicit four-creation integral
\[
 \int |\widehat g(\omega)|^2dW=
 \frac1{4!}\int\prod_{j=1}^4\frac{d^3p_j}{(2\pi)^3 2E_j}
 (2\pi)^3\delta_{\mathrm{BZ}}\!\left(\sum_jp_j\right)
 \left|a^{-1}\sum_j f_R(\theta_{j,i})\right|^2
 |\widehat g(\textstyle\sum_j E_j)|^2 .
\]
The periodic delta allows a reciprocal lattice vector. At fixed physical volume replace the integrals by the corresponding normalized sums. For a fixed Schwartz time test, the norm per square root of volume is \(O_R(a^{2R})\). In the normal sector use the Taylor error bound on the sum. In a folded sector \(\sum E_j\gtrsim1/a\), and rapid frequency decay beats any fixed power. Uniform lower control \(E_R\gtrsim m+|p|\) in the principal zone follows because \(s_R\), a degree-\(R\) polynomial in \(z=\sin^2(\theta/2)\), is the Taylor truncation of \(4(\arcsin\sqrt z)^2\) at order \(R\). All its coefficients are positive and \(s_R\ge4z\).

At sharp time a small open patch of three independent momenta near \((\pi/2,0,0)\) in lattice angles gives a fourth in the same patch up to a fixed enlargement. Here all four positive spatial charges along \(x\) are bounded below by \(c/a\) and the gaps are of order \(1/a\). For fixed \(R\) this gives \(\int dW\ge c_R a^{-7}\) in the momentum integral. The bound is uniform for increasing \(R\) as well: near \(\pi/2\) the loss \(x-f_R(x)\) is at most \(x^{2R+1}/[(2R+1)\binom{2R}{R}]\), decreasing in \(R\) on that small patch. At first order in \(\lambda\), the matrix element of the bare \(Q_0\) between the interacting vacuum and such states is \(\lambda B_{n0}/\omega_n\). Consequently the order-\(\lambda^2\) coefficient of its positive frequency-subtracted inertia per volume is
\[
 2\int\frac{dW(\omega)}{\omega^3(\omega^2+\nu^2)}\ \ge\ c a^{-2}
\]
at fixed physical \(\nu\). Thus low frequency in a virtual response and smooth frequency selection on an external state have different cutoff limits.

## A finite-range first-order correction with the original Hamiltonian

Choose \(W_0>4a\max E_R\), uniformly bounded for small \(a\), and
\[
 w(\omega)=\left[\frac{\sin(N\arcsin(a\omega/W_0))}
 {N a\omega/W_0}\right]^{2k},\qquad k=R+2 .
\]
This is a real even polynomial in \(\omega\) on writing the squared sine ratio as a Fejér polynomial, with \(w(0)=1\). Only four oscillator energies can change in a quartic matrix element. Set \(g_N(\omega)=(1-w(\omega))/\omega\), taking the polynomial value at zero, and
\[
 Q_1=-g_N(\operatorname{ad}H_0) B.
\]
It is Hermitian, and has hopping support of diameter \(O(kNR)\) in lattice units by the nested commutators. Exactly at first order, \([H,Q_0+\lambda Q_1]=\lambda w(\operatorname{ad}H_0)B+O(\lambda^2)\). An exact elastic resonance retains the bare commutator matrix element.

Write \(e_j=aE_j\), \(\rho=\sum e_j\). The dimensionless measure \(\prod d^3\theta_j/e_j\) with three momentum constraints assigns mass at most \(Cs^5\) to \(\rho\le s\). For small \(s\), scale each of the three independent momenta by \(s\); the remaining product of four inverse distances is locally integrable by convolution or Cauchy–Schwarz. On the full zone \(|\sum f_R|\le C_R\rho^{2R+1}\), including the folded sector since \(\rho\) is bounded below there. Also \(|w|^2\le\min(1,(W_0/(N\rho))^{4k})\). Dyadic summation gives
\[
 \int \omega^{-j}|w(\omega)|^2 dW(\omega)
 \le C_R a^{-7+j} N^{-(4R+7-j)},\qquad j=0,2,3,5.
\]
Taking \(R=1,N\asymp(am)^{-3/4}\) makes the spatial support shrink as \(O(a^{1/4})\), and the squared first-order commutator on the vacuum per volume falls as \(O(a^{5/4})\) at fixed mass. The order is sharp for this filter: a pass band with three independent momenta near \(\epsilon\hat x/(aN)\) and their fourth near \(-3\epsilon\hat x/(aN)\) has nonzero cubic charge loss and measure of the matching power. The positive inverse moments for the static and temporal susceptibilities fall at least as \(O(a^2)\) and \(O(a^{5/2})\), respectively. The fixed-box discrete estimates have the same powers when the pass band contains growing numbers of modes.

This repair has a cost in the original Fock representation. On the initial hard four-particle patch, the correction has \(\|Q_1\Omega\|^2/V\ge c a^{-5}\) as \(N\to\infty\). More generally every correction shrinking the norm of the first-order residual on this patch to \(o(\sqrt V a^{-7/2})\) has this lower bound: multiplication of its four-particle component by \(H_0-E_0\) can enlarge it by at most \(W_0/a\). On the perturbative interacting vacuum the divergent charge and state corrections cancel to first order. At second order an elastic matrix element with common free energy \(E\) obeys
\[
 [H_1,Q_1]_{fi}=(Q_f-Q_i)\langle f|H_1 g_N(H_0-E)H_1|i\rangle ,
\]
by inserting intermediate states and using the oddness of \(g_N\). This identity alone gives no all-orders conservation.

The finite-volume four-creation sum with a smooth compact frequency window gave powers 2.010, 3.998 and 7.995 for the norm at ranges 1, 2 and 4, respectively. The numerical checks also test the pass-band scaling, the sharp-time folded sector, and the polynomial commutator on an exactly degenerate pair. [Reproduction script](scripts/tensor_soft_vacuum_ward.py)
