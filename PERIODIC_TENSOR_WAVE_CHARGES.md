# Energy and momentum of a tensor wave on a closed flat slice

The spatially constant scalar and vector constraints test different properties of a proposed gravitational self-interaction. A homogeneous expansion can compensate positive wave energy. A traveling wave also requires an opposite momentum. Both tests apply to the vacuum Einstein constraints on a smooth flat three-torus with zero cosmological constant. The original spin model has exact lattice translations and a periodic difference operator, so these tests have counterparts measurable before assuming its continuum equations. The older volume-rate test treats a standing wave on a conformally flat initial slice. [Volume-rate test](TENSOR_PACKET_SELF_GRAVITY.md#110-a-volume-rate-test-in-the-original-periodic-spin-vacuum) · [Brill and Deser](https://doi.org/10.1007/BF01645610) · [Fischer, Marsden and Moncrief](https://www.numdam.org/item/AIHPA_1980__33_2_147_0.pdf)

## Four compatibility conditions at second order

Expand the spatial metric and extrinsic curvature as
\[
 q_{ij}=\delta_{ij}+\epsilon h_{ij}+O(\epsilon^2),\qquad
 K_{ij}=\epsilon(k_{ij}+\tau\delta_{ij}/3)+O(\epsilon^2)
\]
with periodic transverse traceless \(h,k\) and spatially constant \(\tau\). Write \(V\) for the physical coordinate volume of the reference torus and define the quadratic wave charges
\[
 E=\int (k:k+\tfrac14\partial_i h:\partial_i h),\qquad
 P_i=\int k:\partial_i h .
\]
These are geometric charges in the stated normalization. With the vacuum constraint \(R+(\mathrm{tr}K)^2-K:K=0\), the coefficient of \(\epsilon^2\) in \(\int\sqrt q\,R\) is \(-\frac14\int|\partial h|^2\). Indeed its first variation against a covariant metric perturbation is \(-\int\sqrt q\,G^{ij}h_{ij}\), and the flat TT variation of \(G_{ij}\) is \(-\Delta h_{ij}/2\). An arbitrary second-order periodic metric perturbation contributes only an integrated divergence. Thus the scalar condition is
\[
                \tfrac23V\tau^2=E .
\]
The exact momentum constraint smeared by a constant translation is \(\int\pi^{ij}\partial_a q_{ij}=0\) with \(\pi^{ij}=\sqrt q(K^{ij}-q^{ij}\mathrm{tr}K)\). Its second coefficient is \(P_a\). In particular \(\mathbf P=0\) is necessary for each periodic vacuum family.

These four conditions suffice to solve the constraints **through second order** in the displayed class. Each residual then has zero mean. A scalar correction \(\delta q_{ij}=\varphi\delta_{ij}\) gives \(\delta R=-2\Delta\varphi\). An independent momentum-density correction \(\delta\pi^{ij}=\partial_iW_j+\partial_jW_i-\delta_{ij}\partial\cdot W\) gives \(\partial_j\delta\pi^{ij}=\Delta W_i\). The periodic Poisson equations have smooth solutions. The homogeneous part of \(K\), including a constant traceless shear, makes zero contribution to the integrated momentum. Lorentz boost lapses \(b_ix^i\) do not descend to the torus. An asymptotically flat slice instead admits boundary charges.

## Compensation for a moving packet

For unit \(n\), \( |n\cdot P|\le\int[|k|^2+|\partial_n h|^2/4]\le E\). For two packets whose charge cross terms vanish, a compensator has energy at least \(|P_{\rm packet}|\). For an axial superposition let \(h=H_++H_-\), \(k=(H_+'-H_-')/2\); both polarizations are allowed. Then
\[
 E=\tfrac12\int(|H_+'|^2+|H_-'|^2),\qquad
 P_x=\tfrac12\int(|H_+'|^2-|H_-'|^2).
\]
For a single traveling packet, a reverse packet of equal energy saturates the bound. The pair requires twice the wave energy and \(\sqrt2\) times the expansion magnitude computed for the first packet alone. Choosing expanding or contracting initial data changes the sign of \(\tau\) alone.

## Exact two-polarization initial data

There is a nonlinear check independent of the truncated constraint calculation. Take fields periodic in \(x\) and independent of \(y,z\), and write
\[
 q=dx^2+G_{AB}(x)dy^A dy^B,\quad G>0,\quad\det G=1,\qquad
 K^i{}_j=\operatorname{diag}(a,bI_2+S),\quad A=\tfrac12 G^{-1}G'.
\]
Here \(S\) is traceless and self-adjoint for \(G\). The slice scalar curvature is \(-\mathrm{tr}A^2\), since the cross-sectional mean curvature \(\mathrm{tr}A\) vanishes. The spatial mixed-index momentum divergence yields \(-2b'-\mathrm{tr}(AS)\) in the \(x\) component; the other two components vanish. The full constraints reduce to
\[
 b'=-\tfrac12\mathrm{tr}(AS),\qquad
 4ab=\mathrm{tr}(A^2+S^2)-2b^2 .
\]
The exact obstruction to solving the first equation periodically is \(\oint\mathrm{tr}(AS)=0\). Once it vanishes, choose the integration constant so that \(b\) stays nonzero and solve for \(a\) algebraically.

To preserve a given linear wave, choose any smooth traceless symmetric periodic transverse matrices \(H,S_1\) with \(\langle\mathrm{tr}(H'S_1)\rangle=0\), where brackets denote spatial averages. Put \(G=e^{\epsilon H}\) and define
\[
 A_*=\tfrac12G^{-1/2}G'G^{-1/2},\quad
 S_*=\epsilon S_1-\alpha A_*,\quad
 \alpha=\epsilon\frac{\langle\mathrm{tr}(A_*S_1)\rangle}
                         {\langle\mathrm{tr}A_*^2\rangle},\quad
 S=G^{-1/2}S_*G^{1/2}.
\]
The symmetric derivative of the matrix exponential gives \(A_*=\epsilon H'/2+O(\epsilon^3)\), including for noncommuting polarizations. Thus \(\alpha=O(\epsilon^2)\) for \(H'\not\equiv0\). If \(H'=0\), take \(\alpha=0\). Then \(\langle\mathrm{tr}(AS)\rangle=0\) exactly. For nonzero wave charge set
\[
 b_1^2=\tfrac16\langle\mathrm{tr}(H'^2/4+S_1^2)\rangle,\qquad
 b=\epsilon b_1-\tfrac12\partial_x^{-1}\mathrm{tr}(AS)
\]
with the zero-mean primitive. Small enough nonzero \(\epsilon\) keeps \(b\) away from zero at every point on that slice. The leading term \(a=\epsilon a_1+O(\epsilon^2)\) obeys \(\langle a_1\rangle=b_1\). Its inhomogeneous part \(a_1-b_1\) is the second derivative of a periodic function and is removable to first order by a normal deformation of the slice about flat spacetime. Up to this linear gauge choice, the tangent data are exactly the original two TT polarizations with homogeneous expansion \(\tau=3b_1\). This constructs exact nonlinear **initial constraints** in the axial sector. It leaves the microscopic time generator to be determined. Periodic momentum constraints also arise in the Gowdy reduction. [Torre](https://doi.org/10.1103/PhysRevD.66.084017)

## Two tests in the spin parent

First, the native scalar row \(B Q\) and vector row \(D P\) vanish identically at zero momentum for every spin configuration. In the physical normalization of the proposed shifted Gaussian penalties, their prescribed centers are \(-ga^{3/2}\rho\) and \(\pm ga^{3/2}j\). The two row weights in clock units are \(R^2/2\) and \(4R^2/2\), and the conversion to physical energy supplies \(a^{-1}\). A normalized Fourier zero mode gives the exact additional energy from these centers,
\[
 \frac{g^2(aR)^2}{2V}\big(E_{\rm src}^2+4|P_{\rm src}|^2\big),\qquad
 E_{\rm src}=a^3\sum_x\rho_x,\quad P_{\rm src}=a^3\sum_x j_x .
\]
The geometric charges above refer to a prospective self-source; the equality of their normalization to a specific spin stress is an additional measurement. With prescribed commuting sources this term is a source-dependent constant. A charge operator squared is state dependent. At fixed physical side \(\mathcal L\), \(n\) cells per side, spacing \(a=\mathcal L/n\), and capacity \(R=n^{32}\), its coefficient scales as \(n^{62}/\mathcal L\). Adding the signed expansion term needed by the closed scalar constraint would change the source. [Six-component exchange](SIX_COMPONENT_CAUSAL_EXCHANGE.md) · [Source and time normalization](TT_MATTER_CAUSALITY.md)

Second, the exact finite-volume translation projector annihilates every single nonzero-momentum tensor excitation above a translation-invariant vacuum. A standing one-graviton superposition at opposite nonzero momenta has zero momentum expectation and also has zero invariant component. In the Gaussian sector with two occupations at \(\pm k\), projection onto equal occupations gives
\[
 \mathcal P_0|\alpha,\beta\rangle
   = e^{-(|\alpha|^2+|\beta|^2)/2}
     \sum_{r\ge0}\frac{(\alpha\beta)^r}{r!}|r,r\rangle .
\]
The invariant pair operator \(a_ka_{-k}\) retains the eigenvalue \(\alpha\beta\). At finite lattice size the occupation difference is constrained modulo the order of the character. For a primitive axial mode this gives exactly the average of \(\exp[|\alpha|^2(e^{2\pi i j/n}-1)+|\beta|^2(e^{-2\pi i j/n}-1)]\) over \(j=0,\dots,n-1\) for the Gaussian coherent-state projection probability. Lattice translations alone define a symmetry of the parent. Requiring invariant physical states adds the closed-gravity interpretation of those translations.

## What survives in a larger box

At fixed balanced wave energy, \(\tau\to0\) as \(V^{-1/2}\) while \(\sqrt V|\tau|=\sqrt{3E/2}\) stays finite. There is a separate local diagnostic on a slice with \(h=0\). For compact TT extrinsic-curvature data \(k\), put \(q=(1+\epsilon^2 u)^4\delta+O(\epsilon^3)\). Then \(-8\Delta u=|k|^2-E/V\) at the order considered. Every fixed ball enclosing the packet therefore measures
\[
 -8\int_{\partial B}\partial_nu=E-\frac{|B|}{V}E .
\]
The local flux approaches the isolated packet value while the whole-box source still integrates to zero. A compensating wave can likewise leave a fixed laboratory region. For free massless modes restricted to \(|k|\le\delta\), compensation of sharp nonzero momentum \(-P\) requires at least \(|P|/\delta\) quanta and at least \(|P|\) energy. As \(\delta\to0\), the compensating states are orthogonal to every fixed finite-particle sector and have no strong limit as unit vectors in a common vacuum Fock space. This last statement requires the standard embedding preserving particle number. It places no zero-momentum condition on an asymptotically flat system with an ADM boundary flux.

[Reproducible constraint and translation checks](scripts/tensor_torus_wave_momentum.py) independently evaluate the three-metric Ricci tensor and covariant divergence for two noncommuting polarizations. The script also checks the traveling-wave charge identities and the finite translation projector against the Gaussian limit.
