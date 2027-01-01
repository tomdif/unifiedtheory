# Fixed-volume refinement of the squeezed Lorentz packet

A reciprocal Gaussian squeeze preserves the signed Palatini first moment and gives finite overlaps between distinct, unscaled homogeneous geometries at fixed quantum of action. The limit has a Poisson number of active ports. Its unrestricted transfer on a noncompact space of geometric labels is unbounded. A separate centered limit has six finite magnetic strengths and an isolated transverse transfer gap. The distinction depends on which degrees of freedom and volume are held fixed.

## The active port becomes a shear

Use \(M_2(\mathbb C)=H\oplus iH\) as a real inner-product space, with Hermitian \(H\) and the real Frobenius inner product. Put
\[
 S=a^{-1},\qquad R=a^{-1/2},\qquad
 D_a=\sqrt S\,P_H+S^{-1/2}P_{iH},\qquad w=a^3 .
\]
The active port has center \(R q\in H\) and momentum \(R p\in iH\) in physical coordinates. Here \(q=U\) and \(p=i\widetilde V\) are the unscaled rods of the original port. Squeezing the Gaussian by \(D_a\) gives position probability variances \(S/2,1/(2S)\) in the two summands. In the whitened variables \((h,z)=D_a^{-1}Z\) its normalized wavefunction is
\[
 f_{q,p}(h,z)=\pi^{-2}\exp[-(|h-q|^2+|z|^2)/2+i p\cdot z] .
\]
For a smooth link \(g=\exp(aX)\) let \(L_X\) denote left multiplication by \(X\) and \(B_X=P_{iH}L_X|_H\). The \(H\)-to-\(iH\) block of \(aD_a^{-1}L_XD_a\) is \(B_X\), its reverse block is \(O(a^2)\) and its diagonal blocks are \(O(a)\). Its limiting matrix squares to zero. Hence carried packets converge, with their derivatives on compact label sets, to the pullback under \((h,z)\mapsto(h,z+B_Xh)\). For spatial loops \(1+a^2F+O(a^3)\) the limiting map is the identity and the first shear is \(aB_F\).

For two carried ports set \(D=B_Y-B_X,\ \bar q=(q+q')/2,\ \bar p=(p+p')/2\). Integrating first in \(z\) gives the exact limiting active overlap
\[
 r=\exp[-(|q-q'|^2+|p-p'|^2)/4]\,
 {\mathbb E}_{h\sim{\cal N}(\bar q,I/2)}
       \exp[-|Dh|^2/4-i\bar p\cdot Dh].
\]
This expression also covers bare and spatial ports by putting \(D=0\). The sign follows from the original left pullback \(f(g^{-1}Z)\).

## The true lower energy and its first variation

For a real, centered Gaussian envelope the expectation of the infinitesimal transport comes entirely from its plane-wave phase. The integral of the differentiated envelope vanishes by unitarity. Thus \(i\langle f,dT(X)f\rangle=R^2(p,Xq)\) for every \(a\) and generator \(X\). Varying the rods with the squeeze fixed still gives zero rod Berry form since \(H\perp iH\). The temporal Berry term has exactly the original coefficient \(wR^2=a^2\).

For a smooth spatial loop, its active Gaussian overlap is \(1-ia(p,Fq)+O(a^2)\), and its real loss is \(O(a^2)\). This follows by differentiating the whitened shear at the identity. The tagged overlap \(c\) then satisfies \(1-|c|^2=O(a^5)\). In the exact two-level port with gap \(\Delta=a^{-4}\), the oriented diagonal is \(\operatorname{Im}c/a\), the squared mixing is \(O(a^3)\), and the true lower level is
\[
 E_a=-a^3(p,Fq)+O(a^4),\qquad
 E_a-\operatorname{Im}c/a=O(a^7).
\]
Both estimates hold with one smooth variation: the finite Gaussian matrices and their inverses are uniformly bounded near the identity in the whitened coordinates. The true spatial ground differs from its tagged input by \(O(a^{11/2})\) in norm. Replacing these product grounds across a fixed volume changes the overlap by at most \(O(a^{5/2})\). These bounds concern fixed smooth geometries and an energy measured by the given oriented hopping.

## The finite-intensity kernel and a sharp occupation bound

On a fixed volume \(V\), with \(K\) fixed independent copies per cell and a finite list of port families, there are \(V/a^3\) cells. Each tagged factor is \(1+a^3(r_a-1)\), \(r_a\to r\). Therefore the full unscaled homogeneous overlap is
\[
 \mathcal K(X,Y)=\exp\!\left(KV\sum_i[r_i(X,Y)-1]\right).
\]
For smooth position-dependent labels the exponent is the corresponding spatial integral. For each family the exponential series is precisely the inner product in the superposition of tensor powers of the active Gaussian with \(\mathrm{Poisson}(KV)\) occupation probabilities. It yields a continuous positive kernel. Its zero-occupation component is a positive constant kernel of weight \(e^{-KV n_{\rm ports}}\). All the remaining summands are positive kernels, so on any noncompact label domain of infinite Lebesgue volume the unrestricted transfer has unbounded Rayleigh quotients on normalized indicators of expanding sets. No unrestricted global Lebesgue-space spectral gap follows.

There is a sharp modification for the homogeneous symmetric triad perturbations \(h_{ij}\) and symmetric boosts \(k_{ij}\) in the nine-port cell of the [ground-ray check](scripts/tensor_packet_intrinsic_band.py). Condition the total tag count in **each of the three carried temporal port families** on being at least \(m\). For \(\lambda=KV>0\), the normalized factor is the Poisson average of \(r^n\) over \(n\ge m\). Its modulus is at most \(|r|^m\). At fixed \(m\) the selection has positive probability independent of the mesh. It is a global count projection.

For a boost row \(\kappa\), \(B_\kappa(q)=[\kappa\cdot\sigma/2,q]/2\) has two nonzero singular values \(|\kappa|/2\). Gaussian integration bounds its mark by
\[
 |r_i|\le
  \frac{\exp[-(|\delta q_i|^2+|\delta p_i|^2)/4]}
       {1+|\delta k_i|^2/16}.
\]
The three pairs of carried rods together measure all six symmetric triad components. Their numerator product decays as a nonsingular Gaussian in \(\delta h\). Assign the independent symmetric boost entries to rows in groups of three, two and one. Each denominator dominates \(1+|\text{group}|^2/16\), so the product of their inverse \(m\)-th powers is integrable in all six variables for \(m\ge2\). Schur's bound gives a bounded full transfer, including across the unscaled nonlinear coframe dependence in the phases.

For \(m=1\) the kernel remains unbounded on the full domain. Restrict both physical triads to a small open neighborhood of \(\varepsilon I\), with \(\varepsilon>0\) small. All carried \(q,p\) are then small, uniformly in the boost rows. With \(A=I+D^TD/4\), the phase of \(r\) has magnitude at most \(|\bar q|\,|\bar p|\) since \(\|DA^{-1}\|\le1\). Also \(|r_i|\ge c/(1+|\delta k_i|^2/16)\) there: \(DA^{-1}D^T\le4I\) bounds the extra momentum attenuation in the Gaussian integral. The conditional factor \((e^{\lambda r}-1)/(e^\lambda-1)=r H(r)\) has \(H>0\) on \([0,1]\), including the removable value at zero. Taking \(\varepsilon\) small makes the real part of the full product at least \(c'(1+|\delta k|^2)^{-3}\), since the other families' factors are positive on that coframe neighborhood. On the six-dimensional boost domain, normalized expanding-box indicators then give logarithmically divergent quadratic forms. Thus \(m=2\) is the minimum *common* threshold for boundedness in this conditioned family. Boundedness by itself gives no global spectral gap.

## Six tangent modes and the change of limits

For unit spatial triad and zero boost, center the unscaled parameters at this point and zoom differences as \(K^{-1/2}\) **after** forming the continuum kernel. In a single carried mark the logarithmic derivative of its normalized ket at the origin is
\[
 \delta q\cdot(h-q)+z\cdot B h+
 i(\delta p\cdot z-p\cdot B h).
\]
Here \(h-q,z\) are independent centered Gaussians of covariance \(I/2\). The Poisson kernel uses its uncentered second moment, including the square of its mean phase. For a boost the resulting real quadratic form is
\[
 \tfrac12|Bq|^2+\tfrac14\|B\|_{\rm HS}^2
 +\tfrac12|B^Tp|^2+(p\cdot Bq)^2 .
\]
In a carried port with outgoing row \(i\) and complementary spatial rods \(j,l\) this equals \(3|k_i|^2/8+5k_{ii}^2/4\). In the normalized basis (trace, two diagonal shears, three off-diagonal shears), summing the original three carried, three bare and three spatial ports gives, per unit volume,
\[
 g_h=5 I_6,\quad
 g_k=\mathrm{diag}(13/8,13/8,13/8,3/8,3/8,3/8),\quad
 g_{hk}=0,\quad F_{hk}=\mathrm{diag}(-2,1,1,1,1,1).
\]
The mixed imaginary part follows from \(p\cdot B\delta q+\delta p\cdot Bq\). Smooth expansion of the powered kernel after removing the one-point phases gives the magnetic Gaussian with log modulus \(-Vg(x-y,x-y)/2\) and triangle phase \(-VF(x,y)/2\). Its six normalized magnetic strengths are the singular values of \(g_h^{-1/2}F_{hk}g_k^{-1/2}\). The smallest is \(\sqrt{8/65}\). In the plane with strength \(f\), radial Landau-mode integration gives successive eigenvalue ratio \((2-f)/(2+f)\). For example, the radial moments are proportional to \(\int_0^\infty e^{-(2+f)s/4}L_n(fs/2)\,ds\), whose ratio follows from the Laguerre generating function. The full tensor-product Gaussian transfer therefore has normalized transverse gap \(2\sqrt{8/65}/(2+\sqrt{8/65})=0.29846839\). The calculation holds after the centered zoom and does not require an isolated level of the uncentered nonlinear transfer.

There is an obstruction to obtaining the same Gaussian mechanism with the original, unscaled coframes by increasing just the tag intensity and changing the uniform squeeze and rod size. Put \(\lambda=w/a^3,\ r=R/\sqrt S,\ s=aS\). A finite homogeneous coframe quantum metric requires \(\lambda r^2=O(1)\). For a nonzero Hermitian boost, left multiplication by its generator is symmetric. In whitened coordinates the mixed, centered quadratic fluctuation has coefficient \((aS+a/S)B\), independent of the mean rods. Gaussian orthogonality to the constant and linear fluctuations gives a positive metric contribution bounded below by \(c\lambda s^2\). Consequently a bounded boost metric with \(\lambda\to\infty\) needs \(s\to0\). The Palatini coefficient \(\lambda r^2 s=wR^2/a^2\) must then tend to zero. This argument assumes a common squeeze and rod gain acting on full coframes and the fixed Gaussian tag construction. Centering fluctuations about a separately scaled background changes those hypotheses.

The [independent finite-mesh and tangent test](scripts/tensor_packet_squeezed_limit.py) evaluates the full Gaussian integrals including the two-component spatial ground, as well as the limiting marks. On its pair of unscaled twelve-parameter backgrounds the continuum log overlap is \(-2.349820429-0.119318642 i\). Its error falls from \(6.98\times10^{-3}\) to \(1.02\times10^{-4}\) from \(8^3\) to \(64^3\) cells. It also checks the signed curvature energy, the six tangent strengths and the replica triangle phase.

## A common Hilbert space for the refining quantum cells

Let \(\mathcal D\) be the finite spatial volume and let \(\mathfrak m=L^2(H\oplus iH)\) be the whitened space of active Gaussian wavefunctions. For each independent port family and replica take one summand in
\[
 \mathfrak h=\bigoplus L^2(\mathcal D;\mathfrak m),\qquad
 \mathscr F=\Gamma_s(\mathfrak h).
\]
Embed a cell's inert state as its local Fock vacuum and an active vector \(\chi\) as its one-particle ket \(e_C\chi\), where \(e_C=|C|^{-1/2}1_C\). Tensor over cells. Under nested refinement these are isometric, compatible embeddings: a coarse constant splits into the normalized sum of the fine constants, and at most one particle in a coarse cell implies at most one in each child. Their union is dense. On any fixed particle sector, step-function approximation converges in \(L^2\), and the excluded coincidences of two particles in the same shrinking cell have measure tending to zero. Finite-particle vectors are dense in \(\mathscr F\).

For a bounded smooth parameter field \(X\) put \(f_X(x)=\chi_{X(x)}\) in each summand, where \(\chi\) is the appropriate sheared or bare normalized mark. Write \({\cal E}(f)=e^{-\|f\|^2/2}\bigoplus_{n\ge0} f^{\otimes n}/\sqrt{n!}\). The actual mesh vacuum converges in norm to \({\cal E}(f_X)\). To see this, first keep the mark constant in each cell at its mesh value and put \(v=|C|=a^3\). The local overlap with the corresponding normalized coherent state is \(e^{-v/2}(\sqrt{1-v}+v)=1-v^2/4+O(v^3)\). Multiplying gives a norm error \(O(\sqrt v)\) on fixed volume. Replacing the cell marks by their continuum field costs \(O(a)\) for smooth fields. The true spatial hopping grounds add the \(O(a^{5/2})\) error established above. In particular the Hilbert space of the overlap kernel is realized as the closed span of the vectors \({\cal E}(f_X)\); that span need not exhaust the Fock space of all possible excited states.

**An actual continuum generator of fast pin excitations.** For one cell, let \(U_C\) rotate its vacuum to \(\sqrt{1-v}|0\rangle+\sqrt v|e_C\chi\rangle\) in their two-dimensional plane and fix the orthogonal complement. The embedded product \(U_a=\prod_C U_C\) converges strongly on \(\mathscr F\) to the Weyl displacement \(W(f_X)\). For test coherent states with bounded spatial amplitudes \(g,h\), restrict those amplitudes to the cell. Dividing their matrix element with \(U_C\) inserted by their ordinary coherent overlap gives
\[
 1-\frac v2+\langle h_C,\sqrt v\,e_C\chi\rangle
             -\langle\sqrt v\,e_C\chi,g_C\rangle+O(v^2).
\]
This follows by expanding the explicit two-dimensional rotation: \(\|g_C\|+\|h_C\|=O(\sqrt v)\) and \(\sqrt{1-v}-1=-v/2+O(v^2)\). Multiplication and density give weak convergence to \(W(f_X)\). The limit is unitary, which gives strong convergence of both \(U_a\) and \(U_a^\dagger\).

On the physical mesh subspace the dimensionless sum of the bare pins equals \(U_a N U_a^\dagger\), with \(N\) the Fock particle-number operator. Use that same expression to extend the mesh operator off its embedded subspace. The spatial hopping part of the actual Hamiltonian divided by \(\Delta=a^{-4}\) has norm \(O(a^{3/2})\) after summing a fixed volume, even for rough loops. Indeed \(\|(T(W)-I)\Omega\|\le2\sqrt w\) uniformly and the oriented hopping has norm at most \(2\sqrt w/a\) per port. Extend this bounded perturbation by zero on the orthogonal complement. The true dimensionless Hamiltonians then converge in strong resolvent sense to
\[
 H_{\rm fast}(X)=W(f_X)N W(f_X)^\dagger .
\]
The fast evolutions converge strongly as well. This generator has a unique coherent vacuum and a gap of one for each fixed background \(X\). It describes the fast sector on physical times of order \(\Delta^{-1}\). The \(O(1)\) signed Palatini energy disappears upon division by \(\Delta\). This conditional excitation gap and the geometric transfer gap involve different operators.

## Which geometric generators survive at fixed intensity?

The limiting transport on one carried mark is \(T_{tB}\chi(h,z)=\chi(h,z-tBh)\). Fourier transforming \(z\) makes its self-adjoint generator the real multiplication operator \((Bh)\cdot p_z\) on its maximal domain. For bounded smooth spatially varying \(B\), the full unitary \(\Gamma_s(T_{tB})\) has generator \(d\Gamma((Bh)\cdot p_z)\) and preserves the hard-core cell sectors when \(B\) is piecewise constant. The whitened microscopic one-particle transports converge strongly on test wavefunctions by convergence of their finite matrices and changes of variables. Second quantization gives convergence on finite-particle vectors and then on all of \(\mathscr F\).

These unscaled limiting boost and rotation generators commute: all their multipliers use the commuting \(h,p_z\). The microscopic Lie bracket is still visible one order later. For \(A_a(X)=aD_a^{-1}L_XD_a\),
\[
 [A_a(X),A_a(Y)]/a=A_a([X,Y])\ \longrightarrow\
 \begin{pmatrix}0&0\\B_{[X,Y]}&0\end{pmatrix}.
\]
This distinguishes the curvature of the microscopic loop from the commutator of the limiting transport generators. A common shift of the coframes at every boost also fails to define a unitary on the original label rays. The overlap between two different boosts depends on the midpoint coframe. In the test a simultaneous coframe shift changed their log fidelity from \(-0.478011\) to \(-0.892835\). Any unitary, even with label-dependent phases, would preserve this number.

**A common nonlinear energy observable.** There is still a parameter-independent self-adjoint operator whose mean measures the full homogeneous potential in diagonal coframe and boost variables. Set \(\lambda=KV\) and pool \(K\) copies of each family. On a coherent vector the spatially integrated positions of its active marks form independent Poisson samples across families. In carried family \(i\), the real position variables obey \(h\sim{\cal N}(q,I/2)\), \(z=B_i h+\epsilon\), with \(\epsilon\sim{\cal N}(0,I/2)\) independent. In orthonormal Pauli coordinates \(2(B_i)_{kj}=b_i\) for cyclic spatial indices \((i,j,k)\). Each spatial length \(s_i\) appears as mean \(\sqrt2s_i\) in one of the distinct bare families. Define real multiplication operators in the symmetric particle coordinates by
\[
 \widehat b_i=\frac{2}{\lambda^2}\sum_{r\ne t}
     (z_{r,k}-z_{t,k})(h_{r,j}-h_{t,j}),\qquad
 \widehat s_i=\frac{1}{\sqrt2\,\lambda}\sum_r h_{r,i}.
\]
The first sum is over ordered pairs in carried family \(i\), the second over the corresponding bare family. Their means are \(b_i,s_i\): differencing independent marks gives \(2\operatorname{Cov}(z,h)=B_i\), and the expected number of ordered pairs is \(\lambda^2\). Distinct families are independent. Therefore
\[
 \widehat V=V\sum_{\rm cyclic}\widehat s_i\widehat b_j\widehat b_k,\qquad
 \langle\widehat V\rangle_X=V\sum_{\rm cyclic}s_i b_j b_k .
\]
The real multiplication operator is self-adjoint on its maximal domain; Gaussian and Poisson moments place the specified coherent states in the domain of every power. This constructs an observable from the native active coordinates. It uses samples across the whole homogeneous volume. Its unitary is specified by the spectral theorem; the fast pin Hamiltonian derived above does not generate this evolution.

At \(s_i=1,b_i=0\), its variance is
\[
 3V^2\left(1+\frac{5}{4\lambda}\right)
       \left(\frac4\lambda+\frac8{\lambda^2}\right)^2 .
\]
With \(n\) tags in a carried family the ordered difference sum is \(2n\sum_r(z_r-\bar z)(h_r-\bar h)\). At zero boost its conditional variance is \(n^2(n-1)\). Poisson averaging gives the stated \(\operatorname{Var}\widehat b_i\). The three energy summands have zero cross covariance there. Thus imposing the square of this observable would charge even the flat coherent geometry.

**A bound applying to every local readout.** Let two coherent geometry fields differ only in a region of volume \(L\); write \(J\) for the number of families including replicas. Their overlap has modulus \(c\ge e^{-2JL}\), since each mark is normalized. For any common self-adjoint observable with finite standard deviations \(\sigma_X,\sigma_Y\),
\[
 |\langle A\rangle_X-\langle A\rangle_Y|\,c
       \le(\sigma_X+\sigma_Y)\sqrt{1-c^2}.
\]
To prove it, subtract the two means in the mixed matrix element. Each centered vector is orthogonal to its own state, so the component of the other state available to pair with it has norm \(\sqrt{1-c^2}\). A reading required to distinguish two mean densities differing by \(\delta\) in this region thus has \(\sigma_X+\sigma_Y\ge|\delta|/\sqrt{e^{4JL}-1}\). This bound is independent of the chosen measurement or the preceding polynomial reconstruction. Absolute constraints cannot become simultaneous sharp, distinct eigenvalue readings on these nonorthogonal geometry vacua by taking the mesh spacing to zero at fixed volume and tag intensity.
