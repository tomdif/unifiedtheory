# A common propagation tensor selected by the complete quantum vacuum

In the mass-split Hodge Hamiltonian consider the choice with energy \(E_M=\mathrm{Tr}f_M(\Delta_1)-4\mathrm{Tr}f_M(\Delta_0)\). The sign is important. Here the scalar and one-form inner products are supplied. The two-form stiffness, which controls propagation of the transverse one-form modes, is allowed to vary independently. A fixed normalization of its total trace and a choice of spatial regulator suffice to derive its metric-compatible value in a flat microscopic vacuum. There is also a continuum statement for variable backgrounds. [Hamiltonian, mass filter and curvature term](HODGE_VACUUM_CURVATURE.md)

## A finite lattice with inhomogeneous stiffness

Take an \(N^4\) periodic grid with spacing \(a\), \(N\ge3\), in a flat orthonormal frame. Scalar and one-form norms are the ordinary grid norms. Let \(K_x\) be an arbitrary real symmetric positive six-by-six matrix on the independent oriented two-plane components. Assume only \(\sum_x\mathrm{tr}K_x=6N^4\) for the static minimization. With \(W_i z=e_i\wedge z\), use the first differences \(D_i^{(\sigma)}=\sigma_i(T_i^{\sigma_i}-I)/a\), where each \(\sigma_i=\pm1\). Each orientation defines a complex \(d_0=\sum e_i D_i,\ d_1=\sum W_iD_i\). The two operators are
\[
 X_\sigma(K)=d_0d_0^\dagger+d_1^\dagger K d_1,\qquad L=d_0^\dagger d_0 .
\]
For \(K=I\), \(X_\sigma(I)=L\otimes I_4\), since the discrete derivatives commute with each other's adjoints and exterior and interior multiplication satisfy the Clifford anticommutator. All orientations have the same scalar symbol \(\lambda(k)=4\sum_i\sin^2(k_i a/2)/a^2\), which has only one zero in the periodic Brillouin zone. Include the sixteen reflected orientations as equal physical copies. Below we divide their total energy by sixteen for convenience. The reflections avoid installing a preferred corner for couplings between different plaquette components.

**Exact minimization.** The fully occupied fermion and boson ground energy is bounded below by
\[
 E_M(K)-E_M(I)\ \ge\ \frac{\min_{0\le z\le B}f_M''(z)}{a^4}
             \sum_x\|K_x-I\|_{\rm HS}^2 ,
 \qquad B=\frac{16}{a^2}\max(1,\max_x\|K_x\|).
\]
In particular \(K_x=I\) at every site is its unique minimum. At fixed spacing and bounded \(K\) the coefficient is independent of the number of sites. Three ingredients give the result.

1. Put \(X_0=L\otimes I_4\). The averaged tangent term \(\langle\mathrm{Tr} f_M'(X_0)(X_\sigma-X_0)\rangle_\sigma\) vanishes. Translation invariance makes it depend only on the spatial sum of \(K-I\). Reflections and permutations force the corresponding coefficient on two-forms to be a scalar multiple of \(I_6\). In detail a coordinate sign flip distinguishes any two different coordinate planes, and permutations act transitively on the six diagonal entries. The trace normalization therefore cancels the entire term.
2. Both positive operators have spectra in \([0,B]\), by their quadratic forms. Let \(c=\min_{[0,B]}f_M''>0\), which follows directly from the positive mass-filter integral. The scalar tangent inequality for \(f_M-cz^2/2\) gives
\[
 \mathrm{Tr}[f_M(X)-f_M(Y)-f_M'(Y)(X-Y)]\ge(c/2)\|X-Y\|_{\rm HS}^2 .
\]
To see this for noncommuting matrices, sum the scalar inequality over pairs of eigenvalues weighted by the squared overlaps of their normalized eigenvectors.
3. For \(C_x=K_x-I\), the block of \(d_1^\dagger C d_1\) joining \(x+\sigma_i a e_i\) to \(x+\sigma_j a e_j\), \(i\ne j\), is \(\sigma_i\sigma_j W_i^TC_xW_j/a^2\). No other site or ordered pair gives this block on this stencil when \(N\ge3\). Summing squared norms of these blocks counts each squared entry \(C_{P,Q}^2\) exactly \(4-|P\cap Q|\ge2\) times, because \(i\in P,j\in Q,i\ne j\). Combining this bound with step 2 proves the result.

This shows that the transverse compatibility of the two-form stiffness can be a result of vacuum energetics. The budget is substantive. Without it, increasing a uniform transverse stiffness lowers the specified energy. The uniform flat scalar geometry and the four-dimensional cochain degrees were inputs.

**Dynamical stiffness.** At every site take as a slow quantum coordinate the trace-six matrix \(K_x\) in a fixed compact ball of positive matrices containing \(I\) in its relative interior. Add \(-\epsilon^2\sum_x\Delta_{K_x}/2\) with nonnegative kinetic boundary conditions to the fast Hamiltonian above. Use a fixed Hilbert trivialization in which the one-form stiffness block in the fermion Hamiltonian is \(K^{1/2}d_1\). For its joint ground state,
\[
 \frac1{N^4}\sum_x\big\langle\|K_x-I\|_{\rm HS}^2\big\rangle
 \ \le C(a,M)\epsilon
\]
for sufficiently small \(\epsilon\), with a constant independent of \(N\). The fixed-site trace here enforces the total trace assumed in the static theorem. For the lower bound use the exact fast minimum as a multiplication operator and retain the nonnegative slow kinetic energy. For the upper bound use the fast vacuum at \(K=I\) times independent symmetric smooth slow packets of width \(\sqrt\epsilon\) at each site. The packets cost \(O(\epsilon)\) kinetic energy per site. The boson potential changes linearly with \(K-I\), so its expectation change vanishes. The averaged fermionic hopping changes by \(O(\epsilon)\) in one-particle operator norm since the linear term in each square root averages to zero and the discrete derivative norm is bounded at fixed \(a\). Its contribution to the energy in the reference filled state is at most this norm times the finite number of orbitals per site summed over sites. The variational upper bound is consequently \(O(N^4\epsilon)\) above the reference, and the claimed estimate follows. This argument uses the actual joint quantum Hamiltonian and does not require a gap uniform in \(N\) for its slow sector. It does not supply a uniform estimate as \(a\to0\).

The executable takes traces of the full finite matrices with coefficients varying along one coordinate. On a \(3^4\) reflected-forward grid a constant pseudoscalar deformation \(K=I+0.34*\) raises the mean energy by \(0.04191736\) at \(M=1.2,\ a=1\). An off-diagonal constitutive perturbation lowers the energy of some individual orientation copies, while the mean rises by \(0.00538315\). [Finite spectral checks](scripts/tensor_hodge_stiffness_selection.py)

## What changes in a smooth four-dimensional continuum

Allow arbitrary positive local inner products \(G_p\), \(p=0,1,2\), with no common Hodge metric assumed for \(G_2\). The scalar propagation tensor is by definition \(g^{-1}=G_1/G_0\), a symmetric bilinear form on covectors. At each point define \(K\) by comparing \(G_2\) to \(G_0\Lambda^2g^{-1}\) as positive forms. In the scalar orthonormal frame, at unit covector \(n\) the symbol of \(\Delta_1\) is
\[
 L(n)=nn^T+W_n^TK W_n .
\]
The longitudinal eigenvalue is one by the incidence identity. The other three frequencies are eigenvalues of the compression of \(K\) to \(n\wedge n^\perp\).

For smooth coefficients on a closed four-manifold, the leading Weyl phase-space term in \(E_M\) is a positive constant times
\[
 M^5\int dV_g\,\left(\big\langle\mathrm{tr}L(n)^{-2}\big\rangle_{S^3}-4\right).
\]
This follows from the short-time leading symbol or by integrating \(f_M(|k|^2 L(n))\) radially. The trace is homogeneous at this order since \(f_M(z)=M f_1(z/M^2)\). The Weyl coefficient uses the metric of the scalar principal symbol, including when \(G_0\ne dV_g\). The angle-average of the transverse traces is \(\tfrac12\mathrm{tr}K\), because the average of the rank-three projections onto \(n\wedge n^\perp\) is \(I_6/2\) (coordinate reflections and permutations suffice). At the budget \(\int\mathrm{tr}K\,dV_g=6\,\mathrm{Vol}_g\), strict convexity of \(s^{-2}\), applied across points, directions and the three transverse eigenvalues, implies that this term is nonnegative. It vanishes precisely when **every transverse eigenvalue equals one at every point and direction**. This is a statement about minimizers of the leading coefficient and about smooth backgrounds with the common normalization. Minimization over arbitrarily rough fields in a joint continuum limit is a separate problem.

The real quadratic forms on two-forms left invisible by these principal-symbol measurements are exactly multiples of the wedge pairing. To verify this in a local frame, test \(W_i^T(K-I)W_i=0\) on each axis. Only entries between complementary coordinate pairs can remain. Testing \(n=e_i+e_j\) fixes their three relative signs to those of the Levi-Civita symbol, for example on the simple forms \((e_1+e_3)\wedge(e_2+e_4)\) and \((e_1+e_2)\wedge(e_3+e_4)\). Conversely any simple form wedges with itself to zero. Writing \(G_0=e^{-2\Phi}dV_g\), the resulting two-form pairing is the metric pairing with density \(e^{-2\Phi}dV_g\) plus \(\theta\,\alpha\wedge\beta\), with \(|\theta|<e^{-2\Phi}\). On this selected symbol manifold the next energy coefficient is
\[
 \frac{E_M}{c_R M^3}\ \longrightarrow\
 -\int R\,dV_g+\frac32\int e^{4\Phi}|d\theta|_g^2\,dV_g .
\]
On a closed background, varying the globally real \(\theta\) in the positive interior gives \(d\theta=0\) at a stationary point, by integration by parts. The density field \(\Phi\) drops out of the leading Einstein term. This establishes a Riemannian vacuum Einstein functional after the ordered selections with zero volume term. It supplies neither a unique density nor a Lorentzian quantum theory. Some nonconstant densities on a flat torus even leave all the measured spectra balanced. [Weighted Hodge calculation, with opposite overall energy convention](HODGE_EXTRA_FIELD_RESPONSE.md)

A constant \(\theta\) is exactly invisible to a continuum smooth de Rham complex on closed geometry because \(d\alpha\wedge d\beta\) is an exact form. A centered lattice complex with a real momentum covector preserves that degeneracy for constant coefficients, and has extra zeros in its infinite-lattice dispersion. The reflected forward regulator lifts the constant mode by its microscopic placement of the plaquette weights and has no extra zero. Its preference at fixed cutoff should not be inferred by taking the smooth limit of the continuum energy first. Predictions that depend on this choice require independent regulator control.
