# How local flavor mixing changes the shear measured by a mobile clock

Three locally coupled Dirac orbitals can change a massive probe's measured shear while keeping every hopping amplitude fixed. The model reduces the vacuum shear inertia's cutoff dependence from quadratic to logarithmic. A closing internal flavor splitting gives a finite-inertia example in a specified order of limits, with finite matter propagation speed and a nonzero rest gap. The momentum range where its light probe feels the shear shrinks in the same limit. [Microscopic spectrum and full-zone tests](scripts/tensor_dirac_hybrid_clock.py)

## A clock built from three propagating branches

Use \(\hbar=1\), with reference velocity one. Each site has three four-component flavors. Let \(C_j=c\,1+d\,|j\rangle\langle j|\) with \(c,d>0\), and take four Dirac generators \(\alpha_j,\beta\). A fifth Hermitian Clifford generator \(\Gamma_W\) supplies an optional Wilson regulator. The flat spatial hopping and onsite mass give the one-particle matrix
\[
 D_a(p,h)=\sum_j\alpha_j\otimes C_j\frac{\sin(ap_j)}a+
 \Gamma_W\otimes1\,\frac{\sum_j(1-\cos(ap_j))}{a}
 +\beta\otimes M(h),
\quad
 M(h)=M\,1+(m-M)|w(h)\rangle\langle w(h)|.
\]
Here \(m>0\), \(M>m\), \(w=(1,1,1)/\sqrt3\), \(t=(1,-1,0)/\sqrt2\) and \(w(h)=w\cos h+t\sin h\). Only \(M(h)\) changes with the plus strain. The other two flavor directions are local auxiliary orbitals. Permuting the coordinate axes and their flavor labels preserves the unstrained cubic carrier. The specific tangent \(t\) changes sign under \(x\leftrightarrow y\).

The unregulated matrix in the basis of \(\beta\) has diagonal blocks \(M(h),-M(h)\) and Hermitian off-diagonal hopping. The Schur complement excludes the interval \((-m,m)\); the orthogonal Wilson term adds a positive square for uniform \(h\). The same-mass static partner made of two filled fermion copies and real oscillators with stiffness \((D_a)_{\mathbb R}^2\) is positive after combining their physical vacuum energies. Those energies sum to zero on every time-independent background with traceless \(D_a\). For bounded smooth time-dependent \(h\), the continuum one-particle equations are hyperbolic with speeds bounded by \(c+d\). For the oscillator this follows on augmenting \((Q,\dot Q)\) by \(D Q\); its evolution couples \((D Q,\dot Q)\) through the same first-order principal symbol, and \(\dot DQ\) in the derivative of \(D Q\) contributes the onsite source \((\partial_t D)Q\) in addition to \(D\dot Q\). At the lattice cutoff the Hamiltonians have finite range and bounded propagation speeds in the usual lattice sense, permitting small exterior tails. There is no instantaneous time evolution through a ball of fixed physical radius. [Local squared-Dirac oscillator](DIRAC_SQUARED_OSCILLATOR_VACUUM.md)

At \(p=0\) the light positive doublet has gap \(m\). Second-order perturbation mixes the light state with negative-energy light and heavy states, at gaps \(2m\) and \(m+M\). If \(q_j=|w_j(h)|^2\), then
\[
 E_{\rm light}(p,h)^2=m^2+\sum_j c_j(h)^2 p_j^2+O_{M-m}(|p|^4),
 \qquad c_j^2=(c+d q_j)^2+\frac{2m}{m+M}d^2q_j(1-q_j).
\]
To obtain the first term, sandwich \(C_j\) with the light flavor projector. Its fluctuations into the heavy flavor space give the second term. The mixed spatial contributions vanish by the Clifford anticommutation relations and reality of the symmetric flavor products. The orthogonal Wilson contribution to the squared energy starts at fourth order in \(p\). The error estimate is for a fixed positive flavor splitting. For \(c=.8,d=.6,m=1,M=2\), the matter speed squared is \(1.05333333\), and the physical plus gain \(g=|\partial_h c_x^2|/(2c_x^2)\) is \(0.49609919\). The \(y\) derivative has the opposite sign and the \(z\) derivative vanishes.

## The vacuum inertia and an onsite velocity connection

The homogeneous vertex is now \(V=\beta\otimes M'\), where \(M'=(m-M)(|t\rangle\langle w|+|w\rangle\langle t|)\) is momentum-independent. Write \(n=p/|p|\), \(r_i=|((c+d\,\delta_{ij})n_j)_j|\) for flavor \(i\)'s directional speed, and \(u_i=((c+d\,\delta_{ij})n_j)_j/r_i\). The coefficient of \(\log(1/(am))\) in the two-sea–oscillator inertia at a single Wilson cone is
\[
 C_{\rm all}=\int\frac{d\Omega}{(2\pi)^3}\,
 2\sum_{ij}\frac{|M'_{ij}|^2}{r_i r_j(r_i+r_j)}.
\]
The two fermions alone contribute
\[
 C_F=\int\frac{d\Omega}{(2\pi)^3}\,
 4\sum_{ij}\frac{|M'_{ij}|^2(1+u_i\cdot u_j)}{(r_i+r_j)^3}>0 .
\]
For the first identity insert the high-momentum absolute energies \(|p|r_i\) into the exact paired vacuum metric. In the second, \(\operatorname{tr}(P_-^i\beta P_+^j\beta)=1+u_i\cdot u_j\) supplies the interband spin sum. The eight equivalent nodes contribute if the Wilson term is omitted. In the annulus \(m+M\ll |p|\ll a^{-1}\), rescaling \(D_a\) by \(|p|\) gives the continuum principal matrix with error \(O(M/|p|+a|p|)\). The normalized spectral sums are Lipschitz there because the positive and negative clusters stay separated and the inverse absolute energies are uniformly bounded. Multiplying this relative scale by \(d|p|/|p|\) yields a bounded error in the log coefficient integral. Below a fixed physical scale the gap controls the integral. Outside a fixed small nodal neighborhood in lattice angles the orthogonal Wilson term keeps the rescaled matrix gapped, also giving a bounded remainder. Both errors carry the overall factor \(\|M'\|^2\). [Exact finite-matrix spectral identity](WEYL_SEA_COFRAME_RESPONSE.md#what-the-statically-cancelling-vacuum-measures-in-time)

Allow now any *fixed onsite orbital velocity connection* in the fermions, so the drive adds \(\dot h\,G\) with Hermitian \(G\). The residual interband numerator is the matrix element of \(V-i[D_a,G]\); it follows by going into the rotating orbital basis. Avoiding a quadratic ultraviolet cost requires \(G\) to commute with the sign of the continuum principal matrix for every direction. Otherwise the commutator has an order-\(|p|\) interband transition throughout an open angular neighborhood, also at lattice scales in a sufficiently small nodal annulus. At the three axis directions the principal sign is \(\alpha_j\otimes1\), so each flavor block of \(G\) commutes with all three \(\alpha_j\). For two distinct anisotropic flavors choose \(n\) with \(u_i\ne u_j\); the Clifford difference \(\alpha\cdot(u_i-u_j)\) is invertible. This forces \(G_{ij}=0\). In the representation \(\alpha_i=\tau_x\otimes\sigma_i,\ \beta=\tau_z\otimes1\), every remaining spin block is \(G_{ii}=b_i1+e_i(\tau_x\otimes1)\) with real coefficients.

Such a connection commutes with all principal hoppings. In diagonal flavor block \(i\) the residual scalar mass tangent \(M'_{ii}\beta\) survives because the only available mass commutator is a separate \(\beta(\tau_x\otimes1)\) quadrature. Its real interband cross term with \(\beta\) vanishes. The \(x,y\) flavor entries have nonzero \(M'_{ii}\). Integrating even the mesoscopic shell \(1\ll |p|\ll a^{-1/3}\), where the Wilson term is uniformly \(o(1)\), gives a positive logarithmic lower bound from the physical fermions alone. The proof covers a fixed onsite Hermitian connection and fixed masses. An extended momentum-dependent control, coupling to a different interacting vacuum, or a singular family of clocks would change the hypotheses. [Transitionless orbital connections](DIRAC_STRAIN_CLOCK_HOLONOMY.md) · [Berry's transitionless driving construction](https://michaelberryphysics.wordpress.com/wp-content/uploads/2013/07/berry415.pdf)

## A bounded-speed escape in the ordered infrared limit

Let \(M=m+\delta(a)\), with \(m\) fixed and \(\delta(a)=\kappa/\sqrt{\log(1/(am))}\), \(\kappa>0\). In these units \(\kappa\) has dimensions of mass. All vacuum particle–hole gaps stay above \(2m\), and the finite hopping speeds are unchanged. Since \(M'=-\delta(|t\rangle\langle w|+|w\rangle\langle t|)\), the proved estimate gives
\[
 I_a=C_0\,\delta(a)^2\log(1/(am))+O(\delta(a)^2)\longrightarrow C_0\kappa^2,
\]
where \(C_0=C_{\rm all}/\delta^2>0\) is independent of both masses. Uniformity follows by bounding the positive mass matrices between \(m\) and \(m+\kappa\) for all sufficiently small \(a\). The coefficient \(g\) extracted at \(p\to0\) for *each fixed \(a\)* tends to a positive limit. This uses a local onsite interaction and two causal auxiliary branches. It circumvents the earlier range bound by inducing the low-energy metric through the internal flavor eigenvector. [Bound for a common microscopic spatial shear vertex](DIRAC_SHEAR_MATTER_CLOCK.md)

The order of limits has an operational consequence. At fixed nonzero physical \(p\), the energy derivative of any normalized eigenstate has magnitude at most \(\|\partial_hD\|=\delta(a)\). The shear tends to zero there. Perturbative separation of the positive light and heavy bands requires the momentum-induced shifts of order \(p^2/m\) to be small relative to \(\delta\). Spectroscopically resolving the internal flavors costs a duration of order \(1/\delta\) or longer. The finite inertia in the model comes from ultraviolet virtual transitions. At any fixed temporal frequency the difference \(I_a(\nu)-I_a(0)\) tends to zero: its extra gap factor is \(O(\nu^2/|p|^2)\) at high momenta, and the finite-momentum part is bounded by \(O(\delta^2)\). These estimates explain how a finite induced kinetic coefficient can coexist with a vanishing force on a probe of fixed physical momentum.

The equal-mass paired construction has identically zero static vacuum energy, including under spatially varying onsite masses whenever the regulated oscillator ground exists. An externally supplied spring for a shear coordinate can give it a wave speed. This calculation fixes neither that spring nor a static Newton interaction; it establishes the kinetic mechanism and the shrinking momentum interval in which this matter measures it.

For fixed masses a full Wilson-zone cubature at \(a=.000625\) gives joint and fermion logarithmic slopes \(0.109413,0.107777\), compared with \(0.109417,0.107782\) on the same angular mesh. An independent finer angular integration gives \(0.10944962,0.10781560\). With closing splitting and \(\kappa=m=1\), the integrated inertia at \(a=10^{-3},10^{-5},10^{-8}\) was \(0.117498,0.114629,0.112843\), approaching \(0.109417\) on that mesh. At \(\delta=.001\) a direct energy-vertex measurement gives \(g=0.498959\) at \(p=\delta/4\) and \(g=0.002496\) at \(p=.55\).

## A finite response at fixed momentum resolves the probe's charge

Hold \(M=M(0)\) and the hopping fixed and drive the onsite flavor density \(V=\lambda\,1\otimes T\), \(T=\operatorname{diag}(1,-1,0)\), so \(D_a(h)=D_a(0)+hV\). Take \(|\lambda h|<m\) near the unstrained gapped vacuum. At *every momentum and spacing*, \([D_a,V]=\lambda\beta\otimes[M,T]\). For the two filled copies the exact zero-frequency inertia density is consequently
\[
 I_{2F}=4\int_{\mathrm{BZ}}\sum_{i<0,j>0}
 \frac{|\langle i|\lambda\beta\otimes[M,T]|j\rangle|^2}
 {(e_j-e_i)^5}\,\frac{d^3p}{(2\pi)^3}.
\]
Here \(i<0,j>0\) label energy signs. For fixed masses the Wilson symbol without the onsite term has minimum absolute energy bounded below by \(b|p|\), \(b>0\), throughout the centered physical zone. This follows from compactness of the angle cube and the single zero of \(\sqrt{c^2|\sin x|^2+(\sum_j(1-\cos x_j))^2}\); near zero the ratio to \(|x|\) stays positive. Adding the bounded mass changes each ordered level by at most \(M\), and the separate uniform gap covers the low momenta. Thus the physical integrand, extended by zero outside each zone, is bounded by \(C(1+|p|)^{-5}\). Dominated convergence gives the actual finite continuum coefficient with no time or spatial averaging device. The ordinary fixed-inertia squared oscillator still contributes a logarithm. The ordered-pair formula for the entire combined system gives the positive angular coefficient \(\int d\Omega\sum_i\lambda^2 T_{ii}^2/r_i^3/(2\pi)^3\).

The light *particle* detects this density as a shear. Put \(P=ww^T\), \(R=P/(2m)+(1-P)/(m+M)\), and \(\delta=M-m\). At \(p=0\) its energy derivative vanishes because \(w^T T w=0\). Its flavor vector has derivative \(-\lambda T w/\delta\). In second-order momentum perturbation the opposite-sign intermediate block gives the resolvent \([m_+(h)+M-\lambda hT]^{-1}\), of derivative \(\lambda RTR\) at zero. The resulting light-particle coefficient is
\[
 \partial_h c_j^2 =
 2m\lambda\left[-\frac{2}{\delta}
 \langle Tw,C_j R C_jw\rangle+
 \langle w,C_j R T R C_j w\rangle\right].
\]
The \(x,y\) answers are opposite and the \(z\) answer is zero. For the parameters above and \(\lambda=1\), direct band differentiation gives \(\partial_h c_x^2/(2c_x^2)=-0.274262\). At fixed physical momentum \(p_x=.55\), the measured ratio \(\partial_h E^2/(2c_x^2p_x^2)\) is \(-0.290533\).

Its conjugate hole has exactly the opposite response. For \(U=\tau_x\otimes1\otimes1\) the full finite Wilson matrix obeys \(UD_a(p,h)U^\dagger=-D_a(-p,-h)\). This implies \(E_{\rm hole}(-p,h)=E_{\rm particle}(p,-h)\) for conjugate branches, including away from the small-momentum expansion.

There is also an exclusion within this model. Allow an arbitrary fixed onsite Hermitian tangent \(V\) and a fixed onsite Hermitian velocity connection \(G\). Finiteness of the two-fermion inertia first requires \(G\) to commute with every principal sign, by the order-\(|p|\) transition test above. In this model its allowed blocks then commute with the whole continuum principal Hamiltonian. The residual continuum vertex \(R_V=V-i[\beta\otimes M,G]\) is constant. If it fails to preserve a principal sign, it has a nonzero order-one interband matrix element for an open set of directions, giving a positive logarithm. The same necessity holds with the orthogonal Wilson cutoff by examining \(1\ll |p|\ll a^{-1/3}\). Hence any ultraviolet-finite choice must have \(R_V\) diagonal in flavor with each spin block \(b_i1+e_i(\tau_x\otimes1)\), and in particular \(U R_V U^\dagger=R_V\). For the continuum matrix the difference between \(V\) and \(R_V\) is a commutator with the full Hamiltonian. Its compression to each eigenspace vanishes exactly, also for degenerate levels. The first derivatives of particle and hole excitation energies are therefore opposite for all conjugate fixed-momentum probes. A nonzero, equal-sign response for both charges forces a divergence in this finite-branch, onsite class. A one-charge experiment can miss this failure of universal coupling.

Numerically, the two-sea inertia at \(a=.01,.0025,.000625\) was \(0.00138717,0.00138819,0.00138828\) on the same angular mesh. The summed system with fixed-inertia oscillators instead has successive-cutoff logarithmic slope \(0.113035\) at the finest spacing. The finite-matrix test also verifies exact charge conjugation including the Wilson term and measures the hole shift independently.

A two-copy extension restores the same spatial shear for the light particle and hole, with exactly fixed rest energies. A general spectral estimate bounds how large the common light-sector shear can be if every other band is sent to high energy. [Charge-paired example, partner bound and general spectral estimate](ISOLATED_MATTER_SHEAR.md)
