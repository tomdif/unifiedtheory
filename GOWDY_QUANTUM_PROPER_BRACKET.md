# Quantum proper lapses on a marked Gowdy wave

Reconstructing the proper length from the wave and then multiplying the embedding momenta by its inverse produces a second-order embedding derivative in the quantum bracket. It occurs already for one standing harmonic, on finite matter matrices, and survives a simultaneous translation constraint when the measurement locations are marked. It distinguishes the strong deformation algebra from equality of the physical zero spaces obtained by an invertible rescaling of constraint rows. The geometric bracket for classical embeddings of a fixed spacetime and the unitary evolution between area graphs are different tests. [Classical deformation algebra](https://doi.org/10.1016/0003-4916(73)90096-1) · [Local area clock](GOWDY_LOCAL_CLOCK_WAVE.md) · [Longitudinal reconstruction](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#17-the-closed-spatial-slice-in-the-quantized-polarized-sector)

## A second-order term that ordering cannot change

Use marked sites \(a,b\) with independent embedding coordinates \(X_x^\mu\), \(P_{x\mu}=-i\hbar\partial/\partial X_x^\mu\). Matter acts on a finite regulator. Let a proper advance at \(a\) have first-order symbol \(F_a v_a^\mu P_{a\mu}\), with \(v_a\) the ordinary area-normal direction and \(F_a=e^{-c_a}>0\) the wave factor. Coefficients may depend smoothly on the embedding. Symmetrization and arbitrary lower-order matter connections are allowed. On smooth compactly supported wave functions in an embedding chart,

\[
 [[[H_a,H_b],X_a^\mu],X_b^\nu]=-\hbar^2 v_a^\mu v_b^\nu [F_a,F_b]\qquad(a\ne b).
\]

This follows twice from the product rule. A first-order tangential deformation multiplied by any metric observable independent of embedding momenta has zero double commutator. Consequently a nonzero right-hand side forbids that strong operator identity for the specified symbols. It is independent of every zeroth-order connection and symmetrization. In a classical calculation on the same reduced phase space, the matter Poisson bracket of two proper factors similarly contributes a term quadratic in embedding momenta. The geometrical calculation which holds a given four-dimensional solution fixed during the comparison does not apply a Poisson bracket to that solution.

The mixed coefficient has a finite spectral-clock measurement with no coordinate commutator. On a flat background use \(H_a=F_a P_a,\ H_b=F_b P_b\), with both time coordinates on circles and spectral momenta through \(\pm K\), in \(\hbar=1\) units. The mixed contrast of the four diagonal Fourier blocks of \([H_a,H_b]\), weighted by the product of the signs and divided by four, is \(K^2[F_a,F_b]\). In the same measurement the diagonal block of any symmetrically ordered first-order shift is affine in the two momenta, even for spatially varying coefficients, and its mixed contrast vanishes. Compressing such a shift to the cutoff preserves its diagonal blocks. Thus the distance to the candidate shift in operator norm is at least \(K^2\|[F_a,F_b]\|\). This finite version uses the displayed flat generators; the differential double-commutator formula above allows variable coefficients.

## An actual reconstructed mode and its neutral vacuum

Fix positive area time \(t_0\) and the homogeneous log length on that initial slice. For the harmonic of wave number one write the scaled field as
\(\xi=\sqrt2(q_c\cos z+q_s\sin z)\). Use \(\tilde p_i=p_i-q_i/(2t_0)\) for its area momentum after rescaling. Then \(c'\) equals the symmetrized product of \(\sqrt2(\tilde p_c\cos z+\tilde p_s\sin z)\) and \(\xi'\). Its mean is the conserved signed translation generator \(L=\tilde p_c q_s-\tilde p_s q_c\), which equals \(p_cq_s-p_sq_c\). Reconstruct the nonzero modes by the periodic inverse derivative, omitting this mean. With homogeneous mode zero,

\[
 c(z)=C_0\cos 2z+C_1\sin 2z,\quad
 C_0=\tfrac14(\{\tilde p_c,q_c\}-\{\tilde p_s,q_s\}),\quad
 C_1=\tfrac12(\tilde p_cq_s+\tilde p_sq_c),\quad
 [C_0,C_1]=iL/2.
\]

Compute these polynomials before compressing to total excitation number \(N\le K_m\). On states of \(N\le K_m-2\) their compressed commutator agrees with the canonical result after compression. For \(K_m\ge 4\) it is already nonzero. Two positive finite matrices commute if and only if their unique Hermitian logarithms commute. Hence inverse proper lengths \(F_0=e^{-\lambda C_0}\), \(F_{\pi/4}=e^{-\lambda C_1}\) fail to commute for every nonzero real \(\lambda\). The physical normalization of this test is \(\lambda=1\). Adding a common homogeneous operator to all spatial \(c\)'s cannot make all four proper factors at \(0,\pi/2,\pi/4,3\pi/4\) commute. Otherwise the corresponding Hermitian logs, and therefore their two differences \(2\lambda C_0,2\lambda C_1\), would commute.

The vacuum is translation-neutral, so the logarithm commutator kills it. Positive proper lengths give a different observable. Expanding on the reference oscillator vacuum at finite \(K_m\ge4\) gives

\[
 [F_0,F_{\pi/4}]\Omega=-\frac{i\lambda^3}{4}L(C_0+C_1)\Omega+O(\lambda^4),\qquad
 \lim_{\lambda\to0}\frac{\|[F_0,F_{\pi/4}]\Omega\|}{|\lambda|^3}
 =\frac{\sqrt{1+1/(4t_0^2)}}{2\sqrt2}.
\]

Indeed \(C_0\Omega,C_1\Omega\) are orthogonal two-quantum states, both of norm \(\sqrt{1+1/(4t_0^2)}/2\). Their angular charges are supported at \(|L|=2\). If one separately compresses every \(F_z\) onto the translation-neutral one-harmonic matter space, spatial translations make all compressed readings identical. For this harmonic even the commutator compressed on both ends vanishes: reflection exchanging the two points fixes each radial state. Its image on the vacuum in the full wave space can nevertheless be measured using a physical origin.

Separate neutral projection also changes the metric square. Let \(P\) project onto \(L=0\) and \(f=P F_z P\). The independent reading of inverse spatial metric at a flat embedding gives \(P e^{-2\lambda c(z)}P\). Its difference from \(f^2\) is exactly \(P F_z(1-P)F_z P\ge0\). At \(z=0\) its vacuum expectation starts at \(\lambda^2(1+1/(4t_0^2))/4\) and equals \(0.924739943\) for \(K_m=6,t_0=\lambda=1\). The factors in this singly projected prescription commute, and their product misses this independently measured second moment.

For example, take 16 cyclic origin readings, \(\theta_j=2\pi j/16\). The simultaneous-translation code is \(W\psi(j)=e^{-i\theta_j L}\psi/4\), the exact zero space of the positive squared consistency differences between adjacent readings. Represent a reading at offset \(z\) by \(\widehat F_z(j)=e^{-i\theta_j L}F_z e^{i\theta_j L}\). It satisfies \(\widehat F_z W=WF_z\), so the commutator acts *within* the invariant code on the encoded vacuum, with exactly its original norm. The added origin supplies a physical spatial reference. This test imposes simultaneous translations on matter and reference, and does not strictly impose the residual matter-only charge separately on intermediate marked states. The continuum unmarked closed Gowdy model has its own global momentum condition.

## What an extended metric register or a positive history can accomplish

Suppose commuting Hermitian extended proper factors \(\widetilde F_a,\widetilde F_b\) reproduce the finite reconstructed operators by compression with an isometry \(W\). Put \(P=WW^\dagger,\ L_a=(1-P)\widetilde F_a W\). Expanding the compressed zero commutator proves

\[
 [F_a,F_b]=L_b^\dagger L_a-L_a^\dagger L_b,\qquad
 \|[F_a,F_b]\|\le2\|L_a\|\|L_b\|.
\]

Thus a representation by commuting configuration coordinates carries a quantitative minimum product of outgoing amplitudes if it reproduces the reduced first moments. A simple positive extension actually does that. For \(r\) readings choose flags \(1,\ldots,r\), \(W\psi=r^{-1/2}\sum_j |j\rangle\psi\), and any positive \(d\) below every minimum eigenvalue. Take \(\widetilde F_i=dI+r|i\rangle\langle i|\otimes(F_i-dI)\). The extensions commute and are strictly positive. Their outgoing norm on a state is \(\sqrt{r-1}\|(F_i-dI)\psi\|\). This is a register construction; its joint noise and dynamics differ from the original reduced proper metric.

There is an independent exact zero-space result. Let \(C_a\) be compatible area-clock rows and \(F_a\) positive invertible matrices. On a finite history, multiplying each output row by \(F_a\) leaves its kernel unchanged. The positive parent \(\sum_a C_a^\dagger F_a^2 C_a\) retains every common history. For commuting differential rows on a common invariant core the commutator of \(D_a=F_a C_a\) and \(D_b=F_b C_b\) is
\[
 [F_a,F_b]C_a C_b+F_a[C_a,F_b]C_b-F_b[C_b,F_a]C_a.
\]
It vanishes on common solutions for all \(a,b\). This property allows higher-order terms proportional to constraints. It supplies no strong first-order tangential identity. If the \(F_a\)'s are covariantly constant along a unitary graph history, the corresponding rows can even be symmetric while retaining that distinction.

For changing proper factors, symmetry of the proposed generator imposes an additional test. Conjugate by the anchored unitary evolution so that all desired uniform-clock histories become constant vectors \(\psi\). A symmetric proper generator along one embedding coordinate on a flat coordinate patch has the form \(D_a=\{F_a(X),-i\hbar\partial_a\}/2+V_a(X)\), \(V_a=V_a^\dagger\). Acting on **every** constant vector would require \(V_a=i\hbar\,\partial_aF_a/2\). Hermiticity forces both sides to vanish. In a positive scalar joint clock density \(\mu(X)\,dX\), the corresponding requirement is \(\partial_a(\mu F_a)=0\). In particular a scalar clock Jacobian cannot remove an evolving ratio between two eigenvalues of the transported proper factor along that reading. These conditions concern preservation of the whole specified unitary history with a common probability measure. Different probability assignments, uneliminated geometric degrees of freedom, and generators nonlinear in the embedding momenta require new tests.

At \(t_0=1,K_m=6,\lambda=1\), the finite proper-factor commutator has operator norm \(52.5691595\) and vacuum image norm \(1.53493206\). The 16-origin joint code gives the same vacuum norm. The mixed Fourier contrast increases from \(473.122436\) at clock cutoff 3 to \(1892.48974\) at cutoff 6. These are finite-regulator results. They do not establish a continuum value for the sharp positive exponential. [Reproduce the matter, marked-state and embedding checks](scripts/tensor_gowdy_quantum_proper_bracket.py)
