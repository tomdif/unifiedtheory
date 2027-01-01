# Real-time vacuum dynamics of the reduced two-polarization chain

Consider the pinned hyperbolic shape chain on a segment of length \(L\) at a fixed areal clock reading. Set the wave speed and \(\hbar\) to one. There are \(N\) bonds, \(a=L/N\), kinetic coefficient \(A=(2I_N a)^{-1}\), and bond coefficient \(J=I_N/a\). Use \(K_N=H_N-E_{0,N}\) for microscopic time evolution. The Euclidean vacuum estimates imply survival in a finite energy band at logarithmically increasing inertia and free real-time wave evolution at superlogarithmic inertia. A three-time test addresses the separate fixed-inertia question. [Euclidean comparison and hypotheses](GOWDY_INTERACTING_CONTINUUM_WINDOW.md)

## Localization in energy

Take the centered reading \(O=\sum_i f_i(P_i-\langle P_i\rangle)\), where \(P_i=\log(X_{0i}+X_{1i})\) and \(f_i=a\sqrt{2/L}\sin(\pi m i/N)\), for \(1\le m<N\). Let \(d\mu(E)\) be the spectral measure of \(O\Omega_N\) for \(K_N\). The ground-state transform and unit target gradient of \(P\) give the exact first moment
\[
 b=\int E\,d\mu=A\sum_i f_i^2=1/(2I_N).
\]
The corresponding free mode has energy \(e=2\sin(\pi m/(2N))/a\) and variance \(b/e\). Define the probability measure \(d\nu=E\,d\mu/b\) and \(y=E^2/e^2\). For \(t>0\),
\[
 \frac{c_N}{1+t}\ \le\ \int\frac{d\nu}{y+t}\ \le\ \frac{1}{1+t},
 \qquad c_N=\exp(-3M_N),\qquad
 M_N=\frac{1}{2I_N}\max_i (L_D^{-1/2})_{ii}.
\]
Indeed the Euclidean comparison holds for all time smears of \(O\). The stationary covariance has Fourier density \(2\int E/(E^2+\omega^2)\,d\mu\) away from \(\omega=0\). It is continuous there by the finite first moment. Taking real test functions localized in Fourier space at \(\pm e\sqrt{t}\) gives the inequalities. The centered vector is orthogonal to the unique finite-chain ground state. Monotone convergence also gives \(\int y^{-1}d\nu\le1\). [Microscopic first-moment identity](GOWDY_INTERACTING_VACUUM_MEASURE.md)

For \(0<u<v\), partial fractions give
\[
 \frac{(y-1)^2}{(y+u)(y+v)}
 =1+\frac{1}{v-u}\left(\frac{(1+u)^2}{y+u}-\frac{(1+v)^2}{y+v}\right).
\]
The expectation is at most \((1-c_N)(1+v)/(v-u)\). This nonnegative filter is bounded below by a positive constant outside every neighborhood of 1, including at arbitrarily high energies. At \(I_N/\log N\to\infty\), \(c_N\to1\), so the energy-weighted measures concentrate at the free frequency for every fixed \(m\). The normalized vector \(O\Omega_N/\|O\Omega_N\|\) has the same concentration. Indeed \(d\mu=(b/e)y^{-1/2}d\nu\), and the contribution to its rescaled norm squared from \(y<d\) is at most \(\sqrt d\int y^{-1}d\nu\). On the complement \(y^{-1/2}\) is bounded. Consequently the norm error in evolving this state by its free phase tends to zero uniformly on compact time intervals.

Even if \(c_N\) stays below 1, the fraction of the first moment in
\[
   e\sqrt{c_N/8}\ \le E\le\ e\sqrt{8/c_N-1}
\]
is at least \(c_N/4\). The integral of \(1/(1+y)\) is at least \(c_N/2\). Below the band its contribution is at most \(\Pr(y<c_N/8)\le c_N/8\), and above the band its contribution is at most \(c_N/8\). This proves survival in a physical energy interval bounded away from zero and infinity when \(\liminf I_N/\log N>0\), for the canonically normalized reading \(\sqrt{I_N}O\). At fixed inertia the estimate deteriorates under refinement.

## Real-time evolution of multi-particle states

Suppose \(I_N/\log N\to\infty\). For two orthogonal tangent directions to the target at the common pin, let \(W_N(F)\) be the exponential of \(i\) times the sum of their centered, \(\sqrt{I_N}\)-scaled log-length readings, smeared against a pair of real smooth spatial functions \(F\). At equal time these are bounded commuting unitaries, with \(W_N(F)W_N(G)=W_N(F+G)\). Let \(W(F)\), \(K\), and \(\Omega\) denote their analogues in the Schrödinger representation of the two Dirichlet massless free fields with frequencies \(m\pi/L\). Then vacuum correlations of any finite sequence of the measured unitaries evolved to fixed real times converge to the corresponding free correlations. Finite products of these unitaries and real-time propagators acting on the vacuum have convergent Gram matrices. This yields approximants to free multi-particle wave packets and their unitary evolution.

1. Match \(W_N(F)\Omega_N\) to \(W(F)\Omega\) and extend by finite linear combinations. Equal-time convergence gives convergence of all norms and inner products. The limiting span is dense in the two-field Gaussian Hilbert space. A vector orthogonal to every exponential has a density against the vacuum Gaussian measure whose Fourier transform vanishes on every finite-dimensional projection. Uniqueness of Fourier transforms and convergence of conditional expectations on increasing projections give the zero vector.
2. Say a sequence represents \(\psi\) if, for every tolerance, one such finite combination approximates both \(\psi\) and the microscopic sequence in limiting upper norm to that tolerance. For \(\tau>0\), \(e^{-\tau K_N}\) takes represented sequences to sequences representing \(e^{-\tau K}\psi\). On elementary combinations its inner products with test combinations converge by the two-time Euclidean limit at separation \(\tau\). Its squared norm converges by the same limit at \(2\tau\). Approximate the limiting evolved vector by the dense span and expand the squared norm of the difference. Contractivity extends the result to every represented sequence. Multiplication by \(W_N(F)\) also preserves representation, by the equal-time product identity and unitarity.
3. Fix \(\tau>0\) and let \(x=e^{-\tau E}\). The spectral measures on \([0,1]\) in a represented sequence converge weakly. All polynomial moments converge by step 2, including the zeroth moment, and polynomials are uniformly dense on the interval. The free limit gives no mass to \(x=0\), since \(e^{-\tau K}\) is injective. The microscopic spectral weight near zero therefore becomes arbitrarily small in limiting upper norm squared as that neighborhood shrinks. Away from zero, \(x^{it/\tau}\) is continuous. Extend it continuously across a small deleted interval with modulus at most one, then approximate the extension by polynomials. The cutoff costs at most twice the square root of the corresponding spectral weight in norm. Thus \(e^{-itK_N}\) takes represented sequences to sequences representing \(e^{-itK}\psi\). Iteration gives the real-time correlations. Uniformity on bounded time intervals follows by uniform approximation of the family on the retained energy interval, using a finite time net.

Centered, scaled squared lengths in the actual transverse metric give the same limiting Weyl operators. On the vacuum, replacing the log length in a smeared exponential by its squared-length reading costs at most the root mean square difference of the centered, scaled readings, which vanishes by the earlier metric variance estimate. On a finite combination of elementary Weyl vectors the same bound applies times the sum of the absolute coefficients, since the corresponding multiplication functions have modulus one. Density and uniform boundedness extend this identification to represented states. The limiting density statement concerns the free Hilbert space generated by the two measured polarizations. Other degrees of freedom and four-dimensional constraint dynamics require separate estimates.

## Fixed-inertia measurements

With \(C(s)=\langle O\Omega_N,e^{-sK_N}O\Omega_N\rangle\), a positive band test is
\[
 W(h)=\frac{C(h)-2C(2h)+C(3h)}{hb}
      =\int\Phi(hE)d\nu(E),\qquad
 \Phi(x)=e^{-x}(1-e^{-x})^2/x .
\]
The filter is positive for \(0<x<\infty\) and tends to zero at both endpoints. Thus a uniform positive lower bound at fixed physical \(h>0\) is equivalent to retention of a positive fraction of the first moment in some compact subinterval of \((0,\infty)\). For the forward implication choose both tail suprema smaller than half the lower bound, then divide the remainder by \(\sup\Phi\). For the reverse use the minimum of \(\Phi\) on the interval. A zero-energy component contributes zero.

The numerical calculation uses \(I=1.3,\ L=1,\ m=1,\ h=1/e\), so \(h\to1/\pi\). It discretizes the one-site hyperbolic Laplacian and projects onto low-energy one-site orbitals. Ground-state diagonalization and Lanczos quadrature give the spectral measure of the actual projected log-length excitation. The exact continuum-target first moment \(b\) is an independent normalization. Projection can give a first moment on either side of \(b\).

| Spatial bonds | One-site grid per axis | Orbitals per mobile site | Computed first moment divided by \(b\) | \(W(1/e)\) |
|---:|---:|---:|---:|---:|
| 2 | 45 | 34 | 0.9916 | 0.12500 |
| 3 | 41 | 24 | 0.9937 | 0.12025 |
| 4 | 43 | 24 | 0.9951 | 0.11676 |
| 5 | 41 | 18 | 1.0079 | 0.11487 |
| 6 | 33 | 12 | 1.0263 | 0.11065 |

The free value is 0.146996. Repeating the five-bond calculation with 16 orbitals and a \(39\times39\) grid gives 0.11474. These finite bases provide no certified lower error bound. The trend leaves the limit at fixed coupling unresolved. [Hamiltonian calculation](scripts/tensor_gowdy_spectral_window.py)
