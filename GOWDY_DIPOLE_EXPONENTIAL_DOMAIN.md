# When a smeared Gowdy proper-lapse factor acts on the inherited vacuum

For a smooth spatial dipole of the reconstructed log metric, its self-adjoint charge exists at each positive areal time. The vacuum selected by the standard massless coordinates on one reference slice has a finite charge variance on every later slice. Nevertheless, at generic later times its expectation of *either* exponential of this dipole is infinite, even for arbitrarily small real coupling. At the reference time there is instead a nonempty interval of finite exponential moments. The oscillatory ultraviolet tail created by evolving a specific vacuum distinguishes these results.

Use the nonzero Gowdy harmonics on the \(2\pi\) circle, with normalized spatial integration and \(\hbar=1\), as in §17. Write \(c_f=\langle c(z)\cos z\rangle_z\), so \(c_f=-D_T[\sin z]\). This test concerns the exponential of the smeared log metric; a pointwise exponential or an exponential smeared after quantization would be a different operator. A marked origin specifies the dipole. For a translation-invariant state, averaging its positive exponential moment over the origin gives the same result. [Original field and normalization, §17](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#17-the-closed-spatial-slice-in-the-quantized-polarized-sector) · [Corichi, Cortez and Mena Marugán on unitary Gowdy evolution](https://arxiv.org/abs/gr-qc/0603006)

## The measurable charge as a unitary conjugate

In the scaled variables, \(D_T=\{\Pi,\xi'\}/2-h\xi\xi'\), where \(h=1/(2T)\). The canonical shear \(W_h=\exp[i h\langle:\xi^2:\rangle_z/2]\) implements \(\Pi\mapsto\Pi-h\xi\). Its negative-frequency coefficients have magnitude \(h/(2n)\), square summable. Equivalently its Wick-square phase exists as a Gaussian configuration-space multiplication operator. As \(v=\sin z\) has zero spatial average, normal-ordering constants drop out. Thus \(D_T[v]=W_hD_0[v]W_h^\dagger\), where \(D_0[v]\) is the undeformed spatial diffeomorphism charge.

For the dipole there are no pair-creation terms in \(D_0[v]\): two positive integer momenta cannot sum to one. On each of the right and left one-particle spaces define
\[
 L_0|n\rangle=n|n\rangle,\quad L_+|n\rangle=\sqrt{n(n+1)}|n+1\rangle,\quad
 L_-=L_+^\dagger,\quad K=(L_+-L_-)/(2i),\quad K_2=(L_++L_-)/2 .
\]
The group from \(D_0[v]\) is second quantization of the same real orthogonal group \(U(t)=e^{itK}\) on both chiralities, up to the overall sign of the spatial generator. This follows directly from \(\sin z\,\partial_z e^{\pm inz}\) and oscillator normalization. The tridiagonal generators are essentially self-adjoint on the finite sequences, for instance by the divergent sum of reciprocals of their off-diagonal coefficients. This gives a self-adjoint realization of the finite-time measured charge by conjugation. For coefficients \(X_{ij}\) of a state with one right quantum and one left quantum the real group sends \(X\) to \(U(t)XU(t)^\dagger\); hence the generator acts by commutator. The signs of all exponential-domain tests below can also be reversed by a rigid rotation through \(\pi\).

## Evolving the reference vacuum

At \(t_0>0\) choose the massless vacuum on the scaled \(\xi,\Pi\). Its positive-frequency mode \(u_n\) has \(\dot u_n(t_0)=-in u_n(t_0)\) and solves \(\ddot u_n+(n^2+V)u_n=0\) with \(V(T)=1/(4T^2)\). The Schrödinger Gaussian precision is \(A_n=-i\dot{\bar u}_n/\bar u_n\). Its squeezed pair coefficient \(\lambda_n=(n-A_n)/(n+A_n)\) satisfies
\[
 \dot\lambda_n=-2in\lambda_n-\frac{i V}{2n}(1+\lambda_n)^2,\qquad\lambda_n(t_0)=0.
\]
First use the integral equation on a compact positive-time interval to obtain \(\lambda_n=O(n^{-1})\). Integrating its term linear in \(V\) by parts and bounding its nonlinear remainder then improves this to \(O(n^{-2})\) uniformly. A second integration by parts on the smooth \(V\) gives
\[
 \lambda_n(T)=\frac{V(t_0)e^{-2in(T-t_0)}-V(T)}{4n^2}+O(n^{-3}).
\]
Undoing the instantaneous shear by \(W_h^\dagger\) adds \(ih\) to \(A_n\). The normalized squeezed state in which the number-preserving generator is measured has diagonal pair kernel
\[
 X_n=-\frac{ih}{2n}
      +\frac{-h^2-V(T)+V(t_0)e^{-2in(T-t_0)}}{4n^2}
      +O(n^{-3}).
\]
The sector with exactly one pair is a nonzero constant times \(X\) viewed as a Hilbert–Schmidt matrix. The first commutator \([K,X]\) is Hilbert–Schmidt because its two diagonals are \(O(n^{-1})\). The full squeezed state lies in the domain of the first charge as well: its kernel is a strict Hilbert–Schmidt contraction, and the map from such kernels to squeezed Fock vectors is differentiable in Hilbert–Schmidt norm on a small neighborhood. Applying it to the differentiable orbit \(U(t)XU(t)^\dagger\) proves the claim.

If the state were in the domain of the squared charge, its one-pair projection, which commutes with \(D_0\), would be too. The \((n+2,n)\) entry of the formal second commutator is
\[
 K_{n+2,n+1}K_{n+1,n}\big(X_n-2X_{n+1}+X_{n+2}\big).
\]
Testing against finite matrix units makes every one of these entries necessary for a vector in the operator domain. Its modulus tends to
\[
 \frac{V(t_0)}{4}\sin^2(T-t_0).
\]
The nonoscillatory \(1/n\) tail cancels in the second difference, whereas the oscillatory \(1/n^2\) endpoint term survives the \(n^2/4\) factor. Even an arbitrarily oscillatory \(O(n^{-3})\) error contributes \(O(n^{-1})\). At \(T-t_0\notin\pi\mathbb Z\) the displayed entries cannot be square summable. The evolved vacuum therefore fails to belong to the domain of \(c_f^2\).

Rigid rotation by \(\pi\) fixes the evolved vacuum and reverses \(c_f\). Finiteness of either one-sided exponential on this vector would imply finiteness of both sides with the same coupling, which implies finiteness of every polynomial moment by the spectral theorem. It follows that \(\|e^{-s c_f}\Omega(T)\|=\infty\) for each real \(s\ne0\) at these times. Even the positive form expectation of \(e^{-s c_f}\) diverges, since it would require the half-exponent to act. This obstruction uses a specific finite-time reference preparation. At \(T-t_0\in\pi\mathbb Z\) the tail test vanishes and gives no verdict.

## A different domain on the reference slice

At \(T=t_0\) the diagonal kernel is exactly \(X=-i b(L_0+i b)^{-1}\), \(b=1/(4T)>0\). At an imaginary boost parameter \(s\), put
\[
 B_s=\cos s\, L_0-i\sin s\,K_2,\qquad X_s=-i b(B_s+i b)^{-1}.
\]
Reversing the boost orientation reverses \(s\). For \(|s|<\pi/2\) the resolvent is well defined by its sectorial form. Indeed \(L_0^{-1/2}K_2L_0^{-1/2}\) has nearest-neighbor entries \(1/2\); factoring out \(L_0^{1/2}\) leaves a bounded middle operator with real part \(\cos s\,I\). The two factors \(L_0^{-1/2}\) in the inverse are Schatten-four, hence \(X_s\) is Hilbert–Schmidt and \(\|X_s\|\le b/\cos s\).

To identify this resolvent with the exponential on the state, continue the real boost conjugation of \(L_0\) using the three displayed generators. On compact subregions of \(|\operatorname{Im}t|<\pi/2\), the real part of its continued form is bounded below by a positive multiple of \(L_0\), from \(-L_0\le K_2\le L_0\) in form sense. The resulting pair matrix is holomorphic there in Hilbert–Schmidt norm. On each sector with a fixed number of pairs, the symmetrized product of these matrices analytically continues the actual unitary orbit. Applying bounded spectral cutoffs of the generator and then letting the cutoffs increase identifies the continuation with its spectral exponential sector by sector. Summing the positive norms of the sectors gives the exact criterion
\[
 \|e^{-s c_f}\Omega(t_0)\|^2
 =\frac{\det(1-X^\dagger X)}{\det(1-X_s^\dagger X_s)}
 \quad\text{if }\ \|X_s\|<1 ;
\]
the sector sum diverges when \(\|X_s\|\ge1\). The determinants are Fredholm determinants. At \(s=1\), \(T>1/(4\cos1)\) suffices for finiteness. A converse example follows by testing \(B_s+i b\) on \((|1\rangle+|2\rangle)/\sqrt2\) for \(0<s<\pi/2\). Its squared norm minus \(b^2\) is \(5(1+\cos^2s)/4-\sqrt2\,b\sin s\). A negative value forces divergence. The exact criterion covers the interval between these simple bounds.

There is also an absolute upper limit on the reference slice. If the one-pair sector admitted the exponential at \(s=\pi/2\), its matrices inside the strip would converge in Hilbert–Schmidt norm to a bounded \(X_*\), by the spectral theorem. Passing the resolvent identity to this limit on finite row test vectors would give \((b-K_2)X_*=-bI\). Essential self-adjointness on those tests turns this into a bounded right inverse. This is impossible: the spectral measure of \(|1\rangle\) for \(K_2\) has density \(2\lambda/\sinh(\pi\lambda)>0\) on the entire real axis (with its continuous value at zero). Its Fourier transform is \(\operatorname{sech}^2(t/2)\); this return amplitude follows by solving the nearest-neighbor evolution with amplitudes \(\sqrt n[i\tanh(t/2)]^{n-1}\operatorname{sech}^2(t/2)\). Exponents beyond the boundary would imply the boundary value; rigid rotation supplies the other sign. Thus at finite \(T=t_0\), \(|s|\ge\pi/2\) always gives divergence. [Positive discrete series and its spectral polynomials](https://arxiv.org/abs/math-ph/9807019)

Direct Bessel propagation from \(t_0=1\) reproduces the predicted constant second-charge tail on three distinct slices. At \(T=1.8\) the shell \(2048\le n<4096\) gives RMS \(0.03216250\), versus the limiting \(0.03216249\). On reference slices the resolvent test at \(s=1\) gives pair norm \(0.35561445\) for \(T=t_0=1\) and \(1.38072109\) for \(T=t_0=0.12\). The independent analytic bounds classify each case. [Reproduce the tests](scripts/tensor_gowdy_dipole_domain.py)
