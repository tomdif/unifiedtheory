# Finite-duration measurements of a spatially varying energy density

What can a detector measure when a spatially varying instantaneous lapse has no vacuum vector in the fixed free Fock representation? In three spatial dimensions a free massless scalar gives a particularly simple answer. At each fixed spatial Fourier transfer the vacuum pair spectrum of its energy density is constant above threshold. A temporal resolution therefore specifies exactly how much vacuum noise and energy the measurement admits. A positive-energy autonomous probe can also enforce a finite bandwidth through recoil.

## Exact spectral density and resolution cost

Set wave speed to one, use \(T_{00}=\tfrac12:(\dot\phi^2+|\nabla\phi|^2):\), and smear spatially with \(e^{i\boldsymbol q\cdot x}\), \(q=|\boldsymbol q|>0\). Results for one complex Fourier component are vacuum squared norms per unit spatial volume. A real cosine gives half the result. Write \(w\) for a real integrable time profile and \(\widehat w(\nu)=\int e^{i\nu t}w(t)\,dt\). The exact answer on infinite flat space, including the conventional improvement \(T_{00}^{(\xi)}=T_{00}-\xi\Delta:\phi^2:\), is
\[
 {1\over V}\|H^{(\xi)}_{\boldsymbol q,w}\Omega\|^2
  =C_\xi q^4\int_q^\infty|\widehat w(\nu)|^2\,d\nu,\qquad
 C_\xi={\hbar^2\over240\pi^2}\big[1/6+30(\xi-1/6)^2\big].
\]
Here \(V^{-1}\) is the thermodynamic spectral-density convention. For a square-integrable spatial test \(N\), replace the expression at fixed \(\boldsymbol q\) by its integral against \(|\widehat N(\boldsymbol q)|^2\,d^3q/(2\pi)^3\), giving the squared norm itself. For smooth \(N\) these expressions also define a positive spacetime-smeared vacuum distribution.

For the derivation write \(p=|\boldsymbol k|\), \(p'=|\boldsymbol q-\boldsymbol k|\), \(\nu=p+p'\). Canonical quantization gives the squared pair norm measure
\[
 {\hbar^2\over8(2\pi)^3}
 { [pp'+\boldsymbol k\cdot(\boldsymbol q-\boldsymbol k)-2\xi q^2]^2\over pp'}
 \,d^3 k.
\]
At fixed \(\nu>q\), let \(\mu=(p-p')/q\) so that \(-1\le\mu\le1\). Integrating the angle relative to \(\boldsymbol q\) gives \(d^3k\,\delta(\nu-p-p')/(pp')=\pi\,d\mu\) after azimuthal integration. The unimproved numerator becomes \(q^2(1-\mu^2)/2\). The remaining angular integral yields \(C_\xi\) and leaves no dependence on \(\nu\). The conformal value \(\xi=1/6\) minimizes the noise and retains one sixth of its minimally coupled value at every frequency above threshold.

A real integrable response has finite vacuum norm precisely when \(w\in L^2\). The norm of \([H_1,H_{\boldsymbol q,w}]\Omega/(i\hbar)\), where \(H_1\) is the freely propagating constant-lapse generator, has an additional \(\nu^2\) in the squared-norm integral. It is finite precisely when \(w\in H^1\). A rectangular time gate thus gives a finite vacuum readout and an infinite graph norm. For \(w_T(t)=T^{-1}w(t/T)\) and \(N\in H^2\) the sharp-resolution law is
\[
 \lim_{T\downarrow0}T\|H^{(\xi)}_{N,w_T}\Omega\|^2
   =\pi C_\xi\|w\|_2^2\|\Delta N\|_2^2 .
\]
This follows by Plancherel and dominated convergence. Even allowing the normalized real pulse shape to vary with resolution cannot remove the divergence. If its support has length \(T\), then \(|\widehat w|^2\le T\|w\|_2^2\). Plancherel and \(\int w=1\) therefore give \(\int_q^\infty|\widehat w|^2\ge\pi/T-q\) whenever \(qT<\pi\). This includes pulses of both signs. For a normalized \(H^1\) pulse with the same support, \(\int|w'|^2\ge12/T^3\) by Cauchy–Schwarz applied to \(\int w=-\int (t-t_{\rm mid})w'\). The parabola vanishing at the interval endpoints saturates the bound. The \(\nu<q\) contribution to the squared graph-norm integral is at most \(q^3 T^3\|w'\|^2/(3\pi^2)\) by the Dirichlet Poincaré bound. Thus the leading optimal graph-noise cost grows as \(12\pi/T^3\) in this normalization.

These results address the plane-vacuum vector of one stress insertion. General finite hypersurface changes have a separate unitary-implementability problem. Probability distributions of time-and-space-averaged quadratic observables provide related primary examples. [Torre and Varadarajan on functional evolution](https://arxiv.org/abs/hep-th/9811222) · [Fewster and Ford on spacetime averaging](https://arxiv.org/abs/1909.07295)

### Physical transverse polarizations

For the free Maxwell energy density \((|\boldsymbol E|^2+|\boldsymbol B|^2)/2\), the spectrum per transfer is exactly \(2C_0q^4\) above threshold. Put \(z=\hat k\cdot\hat l\) for the two outgoing momenta, choose in-plane transverse unit vectors and one common perpendicular polarization. For the two matched bases the electric and magnetic contraction \(e\cdot f+(\hat k\times e)\cdot(\hat l\times f)\) is \((1+z)I_2\). Both diagonal entries give the scalar pair kernel and the mixed entries vanish.

For the two-helicity flat gravitational **readout** \(\tfrac12\sum_{ij}:[(\dot h^{\rm TT}_{ij})^2+|\nabla h^{\rm TT}_{ij}|^2]:\), normalize plus and cross tensors to Frobenius norm one. The pair kernel gains the overlap of the two TT tensors. Squared and summed over the polarizations this factor is \(S(z)=(1+6z^2+z^4)/4\), since its two overlap eigenvalues in the real matched bases are \((1+z^2)/2\) and \(z\). The exact density at given \(\nu/q>1\), divided by the minimal scalar density, is
\[
 {15\over16}\int_{-1}^1(1-\mu^2)^2\,S\!\left(
              1-{2(\nu^2-q^2)\over\nu^2-q^2\mu^2}\right)d\mu .
\]
It lies in \([1/4,2]\), and tends to \(2\) because \(z\to-1\) uniformly as \(\nu/q\to\infty\). The same \(L^2\) temporal threshold and the same sharp-resolution cost, with double the scalar coefficient, therefore hold for this two-helicity readout. At \(\nu/q=1.5,3,10,100\) the numerical ratios were \(0.32672,1.33624,1.93226,1.99931\). The TT projection is spatially nonlocal, and the quadratic energy chosen here is an explicit free-field readout. Identifying it as a microscopic nonlinear gravitational constraint requires additional dynamics. [Earlier TT detector for hypersurface evolution](QUANTUM_CAUCHY_GRAPH_TRANSPORT.md#1-an-exactly-soluble-normal-displacement)

## The midpoint harmonic lattice and simultaneous limits

Use the existing [positive nearest-neighbor wave register](QUANTUM_CAUCHY_GRAPH_TRANSPORT.md#4-reading-the-momentum-shift-from-a-local-lattice-vacuum) on a periodic spatial torus of side \(2\pi\). The lapse multiplies the onsite kinetic energy at its site and the spring at the bond midpoint. Hold the single homogeneous coordinate apart. This is a local free reference for one Cartesian wave field. The native calculation below uses minimal coupling, \(\xi=0\).

Let \(d_a(k)_i=2\sin(ak_i/2)/a\), \(j=k-q\), and \(\omega_k=|d_a(k)|\), writing the vector transfer as \(q\) inside subscripts. The midpoint pair mismatch in the measured register is exactly
\[
 A_a(k)={d_a(k)\cdot d_a(j)-\omega_k\omega_j\over\sqrt{\omega_k\omega_j}}.
\]
The sine vectors are evaluated on the unfurled labels; the bond midpoint phase supplies the corresponding sign when a component wraps across the periodic Brillouin zone. The squared norm per volume is \(\hbar^2[8(2\pi)^3]^{-1}\sum |A_a(k)|^2|\widehat w(T(\omega_k+\omega_j))|^2\). The numerator is minus one half of \(|d_a(k)-d_a(j)|^2-(\omega_k-\omega_j)^2\). Since componentwise \(|d_a(k)_i-d_a(j)_i|\le |q_i|\), and \(\omega_k\ge2|k|/\pi\) for folded labels, \(|A_a(k)|\le C_q/(1+|k|)\) outside a fixed low-mode ball.

For a smooth rapidly decreasing time filter in frequency and fixed \(T>0\), dominated summation gives strong convergence on the plane vacuum to the corresponding **torus** continuum sum. On a finite-mode, finite-particle input the creation part has the same tail bound up to its bounded particle-number factor. The number-preserving part at fixed transfer connects each initially occupied mode to a single mode and the annihilation part has finite input support. This proves convergence on that core. One may include a fixed number of powers of the free generator using the rapid temporal decay.

With \(n=2\pi/a\) sites per axis, let \(a,T\to0\) with \(a/T\to0\), holding a nonzero torus transfer fixed. Then
\[
 {T\over(2\pi)^3}\|H^a_{\boldsymbol q,w_T}\Omega_a\|^2
 \ \longrightarrow\ \pi C_0 q^4\|w\|_2^2 .
\]
Indeed on any annulus \(0<\epsilon\le |y|\le K\), \(y=Tk\), the rescaled coefficient \(A_a(k)/T\) tends uniformly to \(-[q^2-(\hat y\cdot\boldsymbol q)^2]/(2|y|)\), while \(T(\omega_k+\omega_j)\to2|y|\). The annular sum is a Riemann sum. The omitted small ball costs \(O_q(\epsilon)\) by the lattice shell count and the mismatch bound, and rapid decay gives a uniformly small exterior tail. The remaining angular and radial integrals reproduce the coefficient above. More generally for a fixed smooth profile with \(\widehat w(0)=1\), the vacuum variance grows as \(\Theta_q(\min(a^{-1},T^{-1}))\) on every joint removal of the two cutoffs. For a lower bound restrict to momenta on a fixed cone away from the transfer axis, between a fixed large radius and a sufficiently small constant times \(\min(a^{-1},T^{-1})\). There the transverse mismatch is uniformly bounded below by \(c_q/|k|\) by expansion of the sine difference, and \(|\widehat w|\) is bounded away from zero. The shell upper bound gives the reverse inequality. No sequence with both resolutions vanishing has bounded fixed-vacuum norm.

At \(T=.25\) the \(191^3\) lattice gave \(T\|H\Omega\|^2/V=0.00020152\), versus the continuum torus sum \(0.00020149\). Along \(T=.27\sqrt a\) the measured fraction of the universal short-time limit rose from \(0.7913\) at \(31^3\) to \(0.9086\) at \(191^3\). These finite values use a Gaussian time profile of integral one and transfer \(q=1\).

## An autonomous detector with finite incoming energy

The temporal gate can also arise from an actual passing system. Take \(\hbar=1\), a one-dimensional pointer with local positive kinetic energy \(P^2/(2M)\), an incoming right-moving normalized packet \(\chi(p)\) supported in \(0<p_0\le p\le P_{\max}\), and a static interaction \(g(Q)H_{\boldsymbol q}\) with \(g\) real, integrable and bounded. A real energy measurement uses the cosine and sine quadratures of the displayed complex transfer, or a Hermitian pair of conjugate ports. Spatial Fourier smearing still specifies the field array that the probe reads. This is an autonomous passage in the pointer coordinate and does not supply a local mechanism for collecting signals from separated spatial sites.

To first order in the interaction, an outgoing pointer momentum \(p'\) and a field pair of total energy \(\nu\) have amplitude proportional to
\[
 {M\over p}\chi(p)\widehat g(p'-p),\qquad p=\sqrt{p'^2+2M\nu}.
\]
Plane waves are normalized by \(dp\). The full time integral of the static matrix element produces \(2\pi\delta(\nu+(p'^2-p^2)/(2M))\), cancelling the \(1/(2\pi)\) in the spatial matrix element of \(g\); the derivative of the delta function argument gives \(M/p\). Equivalently this is the first scattering coefficient evaluated on wave packets. Reflection and transmission are both retained. The field can receive at most \(P_{\max}^2/(2M)\). At fixed torus volume this permits only finitely many lattice pairs, uniformly in the lattice spacing, since the two outgoing frequencies are positive and grow at least linearly with their folded momentum norms. For smooth compactly supported incoming packets and smooth \(g\), dominated convergence gives the unprojected continuum limit of this first-order outgoing vector under the momentum-label identification.

On infinite flat space the inclusive squared Born amplitude per unit volume for the complex transfer, at unit coupling, is exactly
\[
 C_\xi q^4\!
 \int_{p\ge\sqrt{2Mq}}{M\over p}|\chi(p)|^2
 \int_{|p'|\le\sqrt{p^2-2Mq}}\!
                   |\widehat g(p'-p)|^2\,dp'\,dp
 \ \le\ 2M C_\xi q^4\|g\|_1^2 .
\]
The change of variables from pair frequency to incoming momentum uses \(d\nu=p\,dp/M\). For \(p\) below threshold this response vanishes. In the numerical example \(M=q=1\), \(p\in[1.6,2.8]\), and \(|\widehat g(d)|^2=e^{-d^2/2}\). Direct integration over final energy and over incoming momentum both gave \(0.334963390\,C_0\), with maximum outgoing pair energy \(3.92\). [Independent quadratures and native mode sums](scripts/tensor_spacetime_clock.py)

The outgoing energy ceiling also holds for the full scattering operator at each finite spatial lattice. Take \(g\in C^\infty_c(\mathbb R)\), a real spatial lapse \(N\), and a real coupling \(\epsilon\) with \(|\epsilon|\|g\|_\infty\|N\|_\infty<1\). Before vacuum subtraction the kinetic and spring energies are positive local squares, so the added form is relatively bounded by this constant times the field energy. Normal ordering changes the interaction by a bounded pointer potential at fixed cutoff. This defines a self-adjoint semibounded Hamiltonian. Both scattering wave operators exist by Cook's estimate on a dense set. Use finite sums of unperturbed oscillator energy eigenvectors and a smooth, compactly supported pointer-momentum wavefunction separated from \(p=0\). On the spatial support of \(g\), repeated integration by parts in pointer momentum gives arbitrarily fast decay in \(|t|\) of the free packet. The field factor \(\|H_Ne^{-itH_{\rm field}}v\|\) stays bounded for each such finite sum. Thus the interaction acting on the freely evolving test vector has integrable norm, in both time directions. Density extends the wave operators as isometries.

The scattering contraction \(W_+^\dagger W_-\) intertwines the unperturbed energy. Hence its outgoing free channels have total energy bounded by the incoming energy support, at every coupling in the indicated range and every finite lattice. Incoming field vacuum and a nonnegative pointer kinetic energy then give the same field ceiling without any postselection. This argument does not require asymptotic completeness. The Cook constants can diverge with the lattice cutoff, so this proof alone does not construct a continuum scattering operator.

### A virtual pointer potential survives the energy ceiling

An actual detector can have bounded outgoing energy and still have cutoff-dependent dynamics. Use the normalized real cosine readout and write \(C=C_\xi q^4/2\) per unit field volume. Let \(K=P^2/(2M)\), let \(z<0\) be a real resolvent energy, and impose a pair-frequency cutoff \(\Lambda>q\) in the infinite-space calculation. The vacuum-to-pair-to-vacuum second-order self-energy coefficient, divided by field volume (equivalently using a volume-normalized collective readout), is exactly
\[
 \begin{split}
 \Sigma_\Lambda(z)
 &=C\,g(Q)\int_q^\Lambda (z-K-\nu)^{-1}\,d\nu\,g(Q)\\
 &=-C\,g(Q)\!\left[\log(\Lambda+K-z)-\log(q+K-z)\right]\!g(Q).
 \end{split}
\]
This is the spectral theorem for the free intermediate field and pointer; no asymptotic on-shell restriction is placed on the intermediate pair. The leading divergence is the local pointer potential \(-C\log(\Lambda/\mu)\,g(Q)^2\) for any positive reference frequency \(\mu\). Subtracting a single scalar leaves a divergent matrix element difference between pointer states with different \(\langle g^2\rangle\). Adding the opposite potential at this order yields the form limit \(C\,g(Q)\log[(q+K-z)/\mu]g(Q)\) on smooth compact pointer test functions, by dominated convergence in the pointer spectral measure. Changes of \(\mu\) change the finite calibration of \(g^2\). Differences \(\Sigma_\Lambda(z)-\Sigma_\Lambda(z_0)\) converge in operator norm without a subtraction, with tail bounded by \(C\|g\|_\infty^2|z-z_0|/\Lambda\) for negative \(z,z_0\).

For the native midpoint lattice with minimal coupling the coefficient of \(\log(1/a)\) is the same. In the annulus \(1\ll |k|<\delta/a\) the angular high-momentum kernel in \(|A_a|^2/(\omega_k+\omega_j+c)\) differs from its leading homogeneous function of degree \(-3\) by \(O_q(|k|^{-3}[(a|k|)^2+|k|^{-1}])\) for any fixed \(c>0\) and small fixed \(\delta\). This follows by expanding the bounded sine difference in the transfer and \(\omega_k+\omega_j=2|k|[1+O((a|k|)^2+|k|^{-1})]\). The sum of this error stays bounded. The remaining outer zone contributes \(O_{q,\delta}(1)\) by the shell upper bound. Lattice summation of the smooth angular leading function has the same logarithmic coefficient as its radial integral, since the integral of its spatial gradient outside a unit ball is finite. At cutoffs \(127^3,191^3\) the virtual-loop slope for \(c=.7\) was \(0.998873\) of the predicted coefficient. A separate pointer quadrature with \(\mu=1\) gave \(0.653836\) at \(\Lambda=1000\), converging to \(0.654785\) after calibration.

The detector Hamiltonian and spatial readout are explicit model inputs. The cutoff support theorem controls the outgoing spectrum; the self-energy identifies one virtual calibration needed for the continuum dynamics. A nonperturbative continuum detector, a dynamically selected gravitational state and the sharp constraint algebra remain open.

### Repeated pair creation and return in a restricted continuum model

The calibration suffices for a model that retains the vacuum and the particular continuum pair combination excited at each \(\nu\). Keep the full pointer space \(\mathcal H=L^2(\mathbb R)\) on both sides. The field-pointer Hilbert space is \(\mathcal H\oplus L^2([q,\infty),d\nu;\mathcal H)\). Discard number-preserving scattering within the pair sector and transitions to higher particle numbers. The exact block Hamiltonian in this model is
\[
 H_\Lambda=
 \begin{pmatrix}
 K+C\log(\Lambda/\mu)\,g^2&v_\Lambda^\dagger\\
 v_\Lambda&K+\nu
 \end{pmatrix},\qquad
 (v_\Lambda u)(\nu)=\sqrt C\,{\bf1}_{[q,\Lambda]}(\nu)\,gu .
\]
The overall squared coupling can be included in \(C\ge0\). At each finite cutoff the off-diagonal interaction is bounded. Assume \(g\) is real with bounded value and bounded derivative, as for the compact switch above.

For \(c>2\mu\) and sufficiently large \(\Lambda\) the vacuum Schur form of \(H_\Lambda+c\) is
\[
 F_\Lambda=K+c+C\,g\log\!\left({\Lambda(q+K+c)\over
                                     \mu(\Lambda+K+c)}\right)g.
\]
It dominates \(K+c\) since the scalar log is nonnegative for \(\Lambda\ge\max(q,2\mu)\). Let \(F_\infty=K+c+Cg\log[(q+K+c)/\mu]g\) on the \(H^1\) form domain. As quadratic forms,
\[
 0\le F_\infty-F_\Lambda
  =C\,g\log[1+(K+c)/\Lambda]g
  \le (C/\Lambda)\,g(K+c)g .
\]
Multiplication by \(g\) is bounded on the kinetic form domain, so \(F_\Lambda^{-1}\) converges in operator norm to \(F_\infty^{-1}\), with error \(O(\Lambda^{-1})\). Set \(D=K+\nu+c\) on the pair space. Also \(B_\Lambda=D^{-1}v_\Lambda\) converges in operator norm. Its squared tail is bounded by \(C\|g\|_\infty^2/(\Lambda+c)\) by integrating the squared resolvent. The full inverse is obtained by conjugating \(\operatorname{diag}(F_\Lambda^{-1},D^{-1})\) with the lower triangular matrix having identity diagonal and off-diagonal \(-B_\Lambda\), and its adjoint. It converges in norm at rate \(O(\Lambda^{-1/2})\). The limiting bounded positive inverse is injective and has dense range, as follows from this same factorization. It therefore defines a self-adjoint semibounded continuum Hamiltonian in norm-resolvent sense.

More explicitly, \((B_\infty u)(\nu)=\sqrt C(K+\nu+c)^{-1}gu\). The limiting closed form is
\[
 (h_{\rm ren}+c)[u,\Phi]=\|F_\infty^{1/2}u\|^2+
                              \|D^{1/2}(\Phi+B_\infty u)\|^2
\]
on \(u\in H^1(\mathbb R)\) with \(\Phi+B_\infty u\in\operatorname{Dom}D^{1/2}\). Here the left side includes \(c(\|u\|^2+\|\Phi\|^2)\). The operator domain is \(u\in H^2(\mathbb R)\) and \(\Phi+B_\infty u\in\operatorname{Dom}D\). Indeed \(g\log[(q+K+c)/\mu]g\) is bounded from \(H^1\) to \(L^2\), hence is infinitesimally \(K\)-bounded on \(H^2\). For both cutoff and limit the triangular transformation has norm at most \(1+\sqrt{C/(q+c)}\,\|g\|_\infty\). The operators are bounded below by \(-c+c[1+\sqrt{C/(q+c)}\,\|g\|_\infty]^{-2}\) under the stated cutoff restriction. If \(C>0\) and \(gu\ne0\), the undressed vector \((u,0)\) lies outside the limiting form domain: the squared energy norm of \(B_\infty u\) contains \(C\int_q^\infty\langle gu,(K+\nu+c)^{-1}gu\rangle\,d\nu\), which diverges even on any bounded kinetic spectral interval of positive \(gu\)-mass. Finite energy in the interaction region thus requires a compensating pair tail. This statement is compatible with finite asymptotic incoming and outgoing energies.

This construction sums arbitrarily many returns from the pair sector and keeps the noncommutation of \(K\) and \(g(Q)\) throughout. On a six-site pointer a direct inversion of the complete discretized pair matrix gave vacuum-resolvent errors \(0.0164576,0.0055611,0.0017727\) at cutoffs \(8,25,80\) against the continuum formula. The restricted model omits the other channels of the full microscopic stress and uses the explicit finite calibration \(\mu\). [Block-resolvent checks](scripts/tensor_spacetime_clock.py)
