# A spatially varying symplectic clock has a positive vacuum energy on flat space

For the full differential-form carrier, the flat vacuum energy vanishes at uniform lapse, including its first variation. At nonuniform lapse the same physical oscillators and occupied fermions give a strictly positive energy. The leading cost of a smooth lapse profile grows as \(a^{-2}\int|\nabla N|^2\) at spatial lattice spacing \(a\).

## An exact finite-matrix identity

On a flat cubic three-torus take \(h=d+d^\dagger+m\Gamma\), where \(\Gamma=(-1)^p\) on grade \(p\), \(m>0\), and \(d\) is the forward-difference exterior derivative. In Fourier space \(h^2=\omega_p^2 I_8\) with \(\omega_p^2=m^2+\sum_j|s_j(p)|^2\), \(s_j(p)=(e^{iap_j}-1)/a\). Here \(p\) in \(\omega_p\) denotes spatial momentum. A mirror pair of fermions with operators \(h,-h\) fills all negative levels. After weighting the fields on both ends by \(\sqrt N\), its combined energy is \(-\operatorname{Tr}|\sqrt N h\sqrt N|\).

For an oscillator pair the coordinate stiffness becomes \(\sqrt N h^2\sqrt N\) and the momentum stiffness becomes \(N\). The symplectic frequencies are the square roots of the eigenvalues of \(Nh^2N\). At each mass \(m_j\) write \(b_{p,j}\) for the number of physical oscillator pairs per grade component and \(k_j\) for the number of complete fermion mirror pairs. Realizing the target signed coefficients \(w_{p,j}=\alpha_j(\mathbf 1_{p=1}-3\mathbf 1_{p=0})\) at unit lapse requires \(b_{p,j}=k_j+w_{p,j}\). Since \(\sum_p\binom 3p w_{p,j}=0\), there are exactly \(8k_j\) flat scalar oscillator pairs. The full energy is \(\sum_j k_j L_{m_j}(N)\) with

\[
 L_m(N)=\|hN\|_1-\operatorname{Tr}|\sqrt N h\sqrt N|.
\]

The two matrices have the same real eigenvalues by similarity. For any matrix \(A\) with real eigenvalues,

\[
 \|A\|_1-\sum_i|\lambda_i(A)|
 \ \ge\ \frac{\|A-A^\dagger\|_{\rm HS}^2}{8\|A\|}.
\]

To prove this, choose a unitary Schur basis for \(A\). Let \(V\) be diagonal with the signs of its diagonal entries, choosing either sign at zero. Then \(\operatorname{Re}\operatorname{Tr}V^\dagger A=\sum|\lambda_i|\). Polar decomposition bounds \(\|A-V|A|\|_{\rm HS}^2\) by \(2\|A\|(\|A\|_1-\operatorname{Re}\operatorname{Tr}V^\dagger A)\). On the other hand \(\|V^\dagger A-A^\dagger V\|_{\rm HS}^2\le4\|V^\dagger A-|A|\|_{\rm HS}^2\). In the Schur basis the left side is twice the sum of the strictly upper triangular squared moduli, exactly \(\|A-A^\dagger\|_{\rm HS}^2\). Applying this to \(A=hN\) gives

\[
 L_m(N)\ge\frac{\|[h,N]\|_{\rm HS}^2}{8\|hN\|}.
\]

Equality to zero holds precisely for commuting \(h,N\). Multiplication by a scalar lapse commutes with the connected lattice exterior derivative only at constant lapse. The Hilbert–Schmidt norm in the numerator is \(8\sum_{x,j}|D_j^+N(x)|^2\). This follows from the orthogonality of the raising and lowering exterior-algebra incidence entries and lattice translation, or from the Fourier identity below. At fixed \(m\) and bounded \(N\), \(\|hN\|\le \sqrt{m^2+12/a^2}\|N\|_\infty\). Thus the lower bound applies at arbitrary positive lapse amplitudes, including when the finite profile has ceased to be a small perturbation.

## The measured quadratic gradient coefficient

Let \(N=1+t n\), and let \(h|i\rangle=\lambda_i|i\rangle\). The exact Hessian for one mirror is

\[
 L_m''(1)[n,n]=\frac12\sum_{i,j}
       \frac{|(\lambda_i-\lambda_j)n_{ij}|^2}{|\lambda_i|+|\lambda_j|}.
\]

One elementary derivation uses unitary invariance under independent eigenbasis phase rotations: only \(|n_{ij}|^2\) for isolated off-diagonal pairs can contribute, since a purely diagonal \(n\) costs zero. For a pair of eigenvalues \(u,v\), write \(x=t^2|n_{ij}|^2\). The squared sum of singular values of \(hN\) in this pair is \((|u|+|v|)^2+(|u|-|v|)^2x\). The sum of absolute eigenvalues of the similar Hermitian matrix is \(|u|+|v|\) for like signs, and \(\sqrt{(|u|+|v|)^2-4|uv|x}\) for opposite signs. Both cases give Hessian \((u-v)^2|n_{ij}|^2/(|u|+|v|)\). The mass gap ensures differentiability.

Use \(n(x)=\sum_q n_q e^{iqx}\) with Fourier coefficients normalized by the number of sites. For every \(p,q\),
\(\operatorname{tr}_{8}|h(p+q)-h(p)|^2=8\widehat q^{\,2}\), where \(\widehat q^{\,2}=4\sum_j\sin^2(aq_j/2)/a^2\). Indeed the difference of the complex forward symbols has magnitude \(|s_j(q)|\) in each direction, and exterior multiplication and contraction obey the Clifford anticommutator. Consequently

\[
 L_m''(1)[n,n]=4\sum_q |n_q|^2\,\widehat q^{\,2}
                   \sum_p\frac1{\omega_p+\omega_{p+q}} .
\]

For a fixed physical wave vector \(q\) and mass, the coefficient per unit spatial volume of \(|n_q|^2\widehat q^{\,2}\), multiplied by \(a^2\), tends to the positive mass-independent constant

\[
 2\int_{[-\pi,\pi]^3}\frac{d^3\theta}{(2\pi)^3}
    \frac1{\sqrt{4\sum_j\sin^2(\theta_j/2)}} .
\]

At fixed box one can use Riemann sums off a ball of radius \(\epsilon\) in the rescaled momentum \(\theta\). The small ball contributes \(O(\epsilon^2)+O(a^2)\) since the forward symbol is comparable to \(|\theta|\) and the zero mode is massive. The same leading result holds for the infinite-volume integral. For \(\alpha=(-1,3,-3,1)\) nonnegative oscillator counts require \(k_j\ge(1,9,3,3)_j\). Thus at least sixteen positive coefficients add. Direction-reflected copies preserve this sign.

There is also a finite subtraction identity. Replacing \(1/(\omega_p+\omega_{p+q})\) in the sum by \(1/(2\omega_p)\) gives the purely local lattice gradient term. The exact Hessian minus this term is

\[
 -\sum_q |n_q|^2\widehat q^{\,2}\sum_p
 \frac{(\omega_p-\omega_{p+q})^2}
      {\omega_p\omega_{p+q}(\omega_p+\omega_{p+q})}.
\]

This follows by adding the identical translated sum and taking the harmonic-mean difference. At small wave vector and nonzero mass the remainder begins at fourth order. A new local subtraction would remove the leading Hessian term; it is absent in the prescribed symplectic clock Hamiltonian.

For \(ds^2=-N(x)^2dt^2+\delta_{ij}dx^idx^j\) with smooth periodic \(N>0\), the spacetime scalar density is \(\sqrt{-g}R=-2\Delta N\), whose spatial integral vanishes. The two-derivative squared-gradient energy measured above therefore obstructs a static Einstein action for this clock, despite the correct first clock insertion. Prescribing a different nonlinear lapse coupling requires another measurement or microscopic argument.

On a \(3^3\) periodic cochain lattice, direct boson and fermion diagonalization gives a finite-amplitude excess \(1.01945652\) and rigorous lower bound \(0.63772295\). A centered lapse difference gives Hessian \(9.18738956\) versus \(9.18732189\) from the exact mode sum. The rescaled coefficient for one mirror approaches \(0.90985\) on a \(96^3\) lattice at \(m=0.8\). [Executable verification](scripts/tensor_hodge_static_lapse.py)

## A local positive-Hilbert-space companion cancels the excess exactly

The distinction between the two trace norms gives a constructive change of clock. On each full original fermion mirror at its mass, add these independent carriers on the same form space:

- A real oscillator pair, with unit kinetic matrix and squared-frequency matrix \(G^2\), where \(G=\sqrt N h\sqrt N\). Its total zero-point energy is \(\operatorname{Tr}|G|\).
- A complex fermion with doubled single-particle space and hopping
  \[
   H_c=\begin{pmatrix}0&hN\\Nh&0\end{pmatrix}.
  \]
  Chiral symmetry pairs every singular value of \(hN\) at positive and negative energies. Filling the negative levels gives \(-\|hN\|_1\).

Both Hamiltonians are local at a fixed lattice stencil; the oscillator stiffness extends at most two hoppings. They are self-adjoint in the densitized cochain basis. For real geometric inner products this basis and the oscillator matrices can be taken real. At finite cutoff and positive \(\min N\), all added carriers have gaps at least \(m\min N\), from \(\|G^{-1}\|,\|(hN)^{-1}\|\le1/(m\min N)\). The negative many-fermion contribution is ordinary filling of a finite lower-bounded band in a positive-norm Hilbert space.

Their exact combined ground energy is \(-L_h(N)=\operatorname{Tr}|G|-\|hN\|_1\) for **any** curved finite cochain metric. The norm argument proves \(L_h\ge0\) and \(L_h(1)=0\) at each metric. The gap and matrix smoothness imply \(L_h'(1)=0\) for every lapse direction, identically as a function of the geometry. Thus this addition preserves both the unit-lapse static energy and the complete first lapse insertion, including geometry derivatives of that insertion.

Because \(h^2=\bigoplus_p(\Delta_p+m^2)\) and multiplication by \(N\) preserves degree, the repaired physical ground energy for any positive static lapse is exactly

\[
 E_{\rm repaired}(q,N)=
 \sum_{p,j}w_{p,j}\operatorname{Tr}
       \sqrt{N(\Delta_p(q)+m_j^2)N}.
\]

In particular it vanishes at flat \(q\) for *every* \(N\) at finite spacing, before any mass combination or continuum limit. At unit lapse, differentiating each square-root trace by cyclicity gives precisely \(\operatorname{Tr}[n\sqrt{\Delta_p+m_j^2}]\). The companion realizes a different temporal coupling microscopically; the unchanged lower-order measurements do not select between the two clocks. This is a statement about static external clocks and their gapped matter vacuum. The signed trace inertia, lapse constraint on dynamical geometry and physical-time refoliation algebra require additional tests. [Four-dimensional static lift and Einstein limit](HODGE_STATIC_CLOCK_LIFT.md)

For one mass with weights \((-3,1,0,0)\), direct diagonalization of the additional oscillator stiffness and doubled fermion hopping gives a repaired flat finite-lapse energy of \(-1.1\times10^{-13}\). On the same \(3^3\) cell with conformal density \(q=e^{2\phi}\delta\), \(\phi=0.18 n\), and \(N=1+0.48n\), the original and repaired vacuum energies are \(3.70046628\) and \(0.58009851\). Both first lapse derivatives at \(N=1\) are \(1.61619\). The script checks them against the independently computed local trace. [Curved finite-carrier check](scripts/tensor_hodge_static_lapse.py)
