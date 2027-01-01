# Nonzero continuum fluctuations and a Gaussian limit from the interacting chain

The finite-chain ground measure gives more than an upper bound on quantum fluctuations. A change of variables by spatially and temporally varying target isometries gives a matching lower bound. On a fixed segment with pinned endpoints, the two bounds keep fluctuations of the canonically normalized shape fields nonzero when the inertia grows at least as fast as the logarithm of the spatial cutoff. If the inertia grows faster, the actual interacting ground histories converge to two independent Gaussian free fields. The statements use a frozen areal reading and normalized fields. They leave the spatial continuum problem at fixed nonzero quantum coupling open.

## A two-sided comparison on the finite spacetime graph

Use the exact positive finite graph for the native hyperbolic quantum chain, with a common origin for the pins. Denote its bare Dirichlet graph Laplacian by \(L_c\), its inverse by \(G\), and \(M=\max_i G_{ii}\) on the mobile vertices. Assign coordinate \(P_i=\log(X_{0i}+X_{1i})\) to a shape on the unit future hyperboloid, \(X_0^2-X_1^2-X_2^2=1\). The exact determinant reduction gives \(\operatorname{Var}(f^tP)\le v=f^tGf\), a centered sub-Gaussian bound with proxy \(v\), and the rotation identity \(\langle e^{-P_i}\rangle=1\). Hence \(0\le\langle P_i\rangle\le G_{ii}/2\). [Derivation from the interacting ground measure](GOWDY_INTERACTING_VACUUM_MEASURE.md).

For a real source \(f\) set \(h=Gf\), extended by zero at pins. On the *full* two-component measure move each shape by an independent boost of rapidity \(t h_i\) in the \((X_0,X_1)\) plane. It preserves each vertex measure and sends \(P_i\) exactly to \(P_i+t h_i\). Let \(D_h\) differentiate this transformation and \(S=D_h S_{\rm bond}\) be the derivative of the full bond action. Integration by parts gives
\[
 \langle S\rangle=0,\quad \langle S F\rangle=\langle D_h F\rangle,\quad
 \langle S(f^tP)\rangle=v,\quad
 \langle S^2\rangle=\langle D_h^2 S_{\rm bond}\rangle .
\]
These identities can first be cut off in hyperbolic radius; at fixed finite graph the pinning bounds the tails faster than all fixed exponentials in the maximum radius. For an edge the second variation equals \(c_{ij}(h_i-h_j)^2 U_{ij}\), where
\[
 U_{ij}=X_{0i}X_{0j}-X_{1i}X_{1j}\ge1 .
\]
The inequality follows by writing the two timelike pairs \((X_0,X_1)\) in rapidity coordinates. By common rotation and Cauchy–Schwarz,
\[
 \langle U_{ij}\rangle\le
 \sqrt{\langle X_{0i}^2+X_{1i}^2\rangle
            \langle X_{0j}^2+X_{1j}^2\rangle}\le e^{3M}.
\]
Indeed \(\langle X_{0i}X_{1i}\rangle=0\), so that \(\langle X_{0i}^2+X_{1i}^2\rangle=\langle e^{2P_i}\rangle\le e^{3G_{ii}}\). Since the weighted edge energy of \(h\) is exactly \(v\), it follows that
\[
 e^{-3M}v\le\operatorname{Var}(f^tP)\le v,\qquad
 \left\langle |S-(f^tP-\langle f^tP\rangle)|^2\right\rangle
              \le (e^{3M}-1)v .
\]
The lower bound follows by applying Cauchy–Schwarz to \(\langle S(f^tP-\langle f^tP\rangle)\rangle=v\). The second inequality expands the square. Both are nonperturbative and hold for signed spacetime sources. They can be much sharper than estimates on the equal-time Hamiltonian alone.

## Through continuous time to spatially refined ground states

At fixed spatial cutoff choose the trial cap wavefunctions in the ground-state construction strong enough to dominate the precision of the free comparison ground wavefunction. At the time-continuum level this requires \(\gamma I_{\rm mat}\succeq\sqrt{J/(2A)}L_D^{1/2}\), where \(I_{\rm mat}\) here denotes the identity matrix. The exact freely capped stationary Gaussian is the harmonic oscillator path measure with its ground wavefunction at both ends; increasing this cap precision reduces every variance. At fixed spatial cutoff the time-discrete Gaussian covariances converge uniformly over the finite time slab to these continuous-time covariances (diagonalize the spatial matrix and use the scalar nearest-neighbor recursion). One may also choose a strictly larger cap and compare to the time-discrete stationary oscillator directly. Thus, after taking continuous time and then the ground-state limit, the comparison constant may be taken to be
\[
 M_N=\sqrt{A/(2J)}\max_j(L_D^{-1/2})_{jj}
        \le C\,(1+\log N)/I_N ,
\]
where \(A=1/(2I_N a),\ J=I_N/a\), \(a=L/N\) and \(C\) is independent of the cutoff. This follows immediately from the sine eigenbasis. All estimates retaining only measured coordinates pass to limits under the sub-Gaussian moment bounds. The score estimates can be used as bounded-test identities on the finite graphs before taking the same limits. In particular the resulting bounds on characteristic functions do not require constructing a continuum score variable.

Normalize the physical field to \(\sqrt{I_N}(P-\langle P\rangle)\). Its free comparison spacetime covariance on the segment converges on spatially smooth sources at finitely many times to the Dirichlet massless scalar kernel
\[
 G_0(t,x;t',x')=
 \sum_{m\ge1}\frac{2}{L}\sin(k_m x)\sin(k_m x')
                   \frac{e^{-k_m|t-t'|}}{2k_m},\qquad k_m=m\pi/L .
\]
This is the explicit oscillator limit with energies \(2\sin(\pi m/(2N))/a\). The sub-Gaussian increment argument gives tightness of the normalized fields on compact time intervals in \(C_t H^{-s}_x\) for each \(s>0\), including for any finite number of target directions. [Tightness and time-reflection positivity](GOWDY_INTERACTING_VACUUM_MEASURE.md).

* If \(\liminf I_N/\log N>0\), \(M_N\) stays bounded. Every subsequential stationary limit has variance bounded below by a positive multiple of the free variance for every single-direction spacetime reading. Uniform sub-Gaussian bounds give convergence of its second moments along the subsequence. A difference of readings at two times has positive limiting variance too. Thus fluctuations and Euclidean time dependence both survive. These bounds allow multiple subsequential laws and do not decide Gaussianity in this window.
* If \(I_N/\log N\to\infty\), \(M_N\to0\). For the centered source variable \(Z\), the score identity gives \(\langle S\varphi(Z)\rangle=v\langle\varphi'(Z)\rangle\). Replacing \(S\) by \(Z\) costs at most \(\|\varphi\|_\infty\sqrt{(e^{3M_N}-1)v}\). Testing with \(e^{itZ}\) and integrating the resulting first-order equation for the characteristic function gives convergence to the centered Gaussian of variance \(v\) whenever \(v\) has a finite limit. This controls arbitrary collections of linear readings of a common shape direction by taking linear combinations.

For the two physical polarizations consider all unit tangent directions \(u\) at the common pin and \(P_u=\log(X_0+u\cdot\boldsymbol X)\). The generator \(K_u\) of a unit boost in direction \(u\) gives
\[
 K_u P_w-u\cdot w=
     \frac{[u-(u\cdot w)w]\cdot\boldsymbol X}
          {X_0+w\cdot\boldsymbol X} .
\]
The absolute value is at most \(e^r\sinh r\) for \(r=d(q,o)\). By rotation, \(\langle\sinh^2r\rangle=2(\langle e^{2P_u}\rangle-1)/3=O(M_N)\) for small \(M_N\), while \(\langle e^{2r}\rangle\le4\langle X_0^2\rangle=O(1)\). Thus the difference tends to zero in mean, uniformly in the vertices. For each of a fixed set of sources use its own optimal boost score and test with the joint characteristic function. In the mixed derivative the deterministic coefficient becomes \((u\cdot w) f_w^tG f_u\). The absolute error is bounded by \(O(\sqrt{M_N})\,|f_w|^tG|f_u|\) since \(G\) is entrywise nonnegative. This last quadratic pairing stays bounded for fixed smooth spatial test functions under the normalization above. Time slices and continuous-time limits can equivalently be taken after this finite-graph estimate. The resulting joint characteristic functions obey the Gaussian identities, giving the unique joint limit with covariance \((u\cdot w)G_0\). Orthogonal directions therefore give independent Gaussian free fields. The conclusion is about the interacting ground histories in the indicated limit, with a fixed spatial segment and external inertia.

## Direct control of both coordinate readings and the transverse metric

The graph integral gives a separate quantitative check using the original two commuting coordinate readings \(P,Q\). For \(d_P\) independent linear readings of \(P\), standardize their bare covariance to the identity and subtract their means. The optimal score identity for each reading says its projected score conditional on all readings is the negative derivative of the joint log density. The squared-distance estimate above and conditional Jensen therefore bound the relative Fisher information to a standard Gaussian by \(d_P(e^{3M}-1)\). The Gaussian logarithmic Sobolev inequality gives half this amount as an upper bound on relative entropy.

Conditional on the full field \(P\), a finite vector of \(d_Q\) horizontal readings has a centered Gaussian law with covariance \(R=F^tL_w^{-1}F\), where \(F^tGF=1\) denotes identity normalization. Write \(U_e=\sqrt{c_e}(\nabla GF)_e\) as a row, and \(\zeta_e=P_i+P_j\). Then \(\sum_e U_e^tU_e=1\). Reusing the bare minimizing edge current in the network with conductances \(w_e\) gives \(R\preceq\sum_e e^{-\zeta_e}U_e^tU_e\). Restricting the dual potential variational problem to the span of \(GF\) gives \(R^{-1}\preceq\sum_e e^{\zeta_e}U_e^tU_e\). The Ward and exponential bounds imply \(\mathbb E R\preceq e^{2M}1\) and \(\mathbb E R^{-1}\preceq e^{3M}1\). The Gaussian relative-entropy formula, concavity of log determinant, and conditioning now give
\[
 D_{\rm KL}\big(\text{joint standardized }P,Q\ \Vert\ 
                     \text{independent unit Gaussians}\big)
 \le \tfrac12 d_P(e^{3M}-1)+\tfrac12 d_Q(e^{2M}-1+3M).
\]
The effect of conditioning on unobserved \(P\)'s is an upper bound by convexity of relative entropy. This bound is independent of the signs of the source weights. It controls finite-dimensional joint probability laws in total variation as \((d_P+d_Q)M\to0\) by Pinsker's inequality. For a sequence of measured finite projections the inequality is retained under the ordered time limits by lower semicontinuity. It concerns measurements in the specified shape coordinates.

At one time the result can be strengthened to a statement about the **full quantum vacuum** under a more restrictive scaling. Take every site as a source in both coordinates, \(d_P=d_Q=N-1\). Map the positive interacting wavefunction to flat coordinate measure by multiplication by \(\exp(\sum_i P_i/2)\). The overlap with the positive square root of the comparison Gaussian density then equals the classical affinity \(\int\sqrt{d\mu\,d\gamma}\), which is at least \(e^{-D_{\rm KL}(\mu\Vert\gamma)/2}\) by Jensen. The pure-state trace distance is consequently at most \(\sqrt{1-e^{-D_{\rm KL}}}\). It tends to zero provided \(N\log N/I_N\to0\), for the Gaussian centered at the actual mean shape. For the ordinary harmonic ground centered at the pin, add the translation entropy \(\langle P\rangle^t V^{-1}\langle P\rangle/2\), with \(V=\sqrt{A/(2J)}L_D^{-1/2}\). Its smallest eigenvalue is at least \(\sqrt{A/(2J)}/2\), so the translation cost is at most \((N-1)M_N^2/[4\sqrt{A/(2J)}]\). In particular \(N(\log N)^2/I_N\to0\) suffices for convergence in trace distance to the ordinary two-component harmonic vacuum on the *same* refining lattice. Positivity and absence of a position-dependent ground-state phase make this inference possible. It would not follow for an arbitrary time-evolved state with the same configuration probabilities.

There is an additional result for the actual unit-area transverse metric
\[
 g_\perp=\begin{pmatrix}X_0+X_1&X_2\\X_2&X_0-X_1\end{pmatrix}.
\]
For a unit torus direction \((\cos\theta,\sin\theta)\), its squared-length reading is \(e^{P_u}\) with \(u=(\cos 2\theta,\sin 2\theta)\). On the finite graph the nonlinear Brascamp–Lieb variance bound on the \(P_u\) marginal implies
\[
 \operatorname{Var}\!\left(\sum_i f_i[e^{P_{u,i}}-P_{u,i}]\right)
 \le |f|^tG|f|\ \max_i\langle(e^{P_{u,i}}-1)^2\rangle
 \le (e^{3M}-1)|f|^tG|f| .
\]
Here \(G\) has nonnegative entries, and \(\langle e^{P_{u,i}}\rangle\ge1\). The last bound tends to zero for normalized smooth readings when \(M_N\to0\). Thus the *centered, scaled squared-length readings themselves* have the same joint finite-dimensional limit as the directional log shapes. In matrix form it is a traceless fluctuation \(\left(\begin{smallmatrix}X&Y\\Y&-X\end{smallmatrix}\right)\) with independent Dirichlet free fields \(X,Y\). At every microscopic site the unscaled matrix is positive and has determinant one. The spatial smoothing and mean subtraction in this limit matter.

For a numerical test of the wavefunctions, the two-endpoint one-mobile-site problem can be diagonalized directly in its rotation-invariant radial coordinate. Its normalized positive ground amplitude against the flat, unshifted free Gaussian has overlaps 0.9715951, 0.9920714, 0.9979502 and 0.9994815 at unit spacing for \(I=1,4,16,64\). This tests the finite graph and the change of Hilbert-space measure.

When \(I_N\) is fixed, the factor \(e^{-3M_N}\) in the lower bound can tend to zero. This proof then gives tightness but does not show nonzero continuum fluctuations. The superlogarithmic window is a weak-coupling limit. Interactions that survive at fixed quantum coupling and the gravitational constraint algebra require additional control. [Independent determinant, ground-overlap and one-site score checks](scripts/tensor_gowdy_interacting_vacuum_measure.py).

The spacetime comparison also gives an explicit positive finite-energy band at logarithmically increasing inertia. At superlogarithmic inertia it gives real-time convergence on the Hilbert space generated by the two measured polarizations. A three-time measurement tests the outstanding fixed-inertia limit directly. [Spectral bounds and Hamiltonian calculations](GOWDY_SPECTRAL_WINDOW.md)
