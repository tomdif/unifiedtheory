# Displaced Gauss constraints on the finite-spin parent

At fixed finite box and positive wave pin, the static ground-energy change of the sourced collective-spin Hamiltonian converges to that of the affine constrained oscillators. This includes nonzero prescribed energy density, transverse momentum density and spatial stress. A nonzero source gives no exact common eigenvector of the finite-spin annihilators; approximate vectors suffice to control the amplified penalty. The constraints, source gains and slow coupling are inputs of this family. [Collective spin parent and occupation estimates](HOLOMORPHIC_TENSOR_PHASE.md)

Use the native symmetric block with six flavors per site, capacity \(R\), collective lowering operators \(B_R\) and quadratures \(Q_R,P_R\) with \(B_R=(Q_R+iP_R)/\sqrt2\). Write \(C\) for the real-space constraint matrix and \(\Pi\) for the orthogonal projector onto \(\ker C\). For any fixed complex \(\eta\in{\rm ran}\,C_{\mathbb C}\), real slow drives \(h,u\), and fixed \(\Gamma>0\), the slow-clock Hamiltonian is
\[
 H_R=\Gamma R^2\sum_\mu[(CB_R)_\mu-\eta_\mu]^\dagger[(CB_R)_\mu-\eta_\mu]
 +\tfrac12 P_R^tP_R+\tfrac12 Q_R^t K Q_R+h^t Q_R+u^tP_R+G_R.
\]
Here \(K=rI-\Delta_{\rm lat}>0\) acts identically on all tensor components, \(r>0\), and \(G_R\) is the original nonnegative, vanishing three-cell occupation guard with \(c=\min(1,r)\). This is a source term *inside* the stiff square, including its constant. In the original microscopic clock the entire expression is multiplied by \(R^{-2}\). The theorem is on the collective subspace. The usual exchange and inactive-state penalties extend it to the full parent when they satisfy the source-dependent selection bound. On a fixed box and bounded set of sources the newly added nonconstant stiff term adds only \(O(R^{-1/2})\) to the strength per microscopic cell before slow-clock rescaling. Existing selection margins with strict slack therefore suffice for large \(R\).

Let \(\zeta=C^+\eta\) and define \(q_N=\sqrt2\operatorname{Re}\zeta,\ p_N=\sqrt2\operatorname{Im}\zeta\). With \(a\) the canonical annihilators, the common kernel of \(Ca-\eta\) is the normal-mode coherent vector \(|\zeta\rangle\) tensored with the entire tangential Fock space over \(\ker C\). To see this, translate by the unitary canonical displacement and use that the rows of \(C\) span its normal space. The energy difference against \(\eta=h=u=0\) converges to
\[
 \Delta E=\tfrac12\|p_N\|^2+\tfrac12 q_N^tKq_N+h^t q_N+u^t p_N
 -\tfrac12(\Pi h)^t K^{-1}(\Pi h)-\tfrac12\|\Pi u\|^2. \tag{1}
\]
Indeed \(K\) is a scalar convolution and commutes with the translation-invariant \(\Pi\). Compression on the coherent normal state leaves its vacuum variance constant and sets its means to \(p_N,q_N\). Completing the two tangential squares gives (1), with identical zero-point constants in the source-free energy.

## Convergence with the true spin lowering matrices

Embed all occupation charts in the same bosonic Fock space. On the finite chart \(B_R=S_RaS_R^{-1}\), with the positive diagonal similarity of the collective parent. For an upper bound, choose a canonical constrained trial \(\psi=|\zeta\rangle\otimes v\), where \(v\) is a fixed tangential polynomial on its vacuum. Such \(v\) form a form core for the displaced positive quadratic oscillator. Truncate \(\psi\) at total occupation \(K_R=\lceil\log R\rceil\), obtaining \(\chi_R\psi\), and take the normalized trial \(S_R\chi_R\psi\). For large \(R\) every configuration retained is inside every local cap. On this cutoff \(\|S_R-I\|=O(K_R^2/R)\). The only constraint error before similarity is the missing annihilation from degree \(K_R+1\). The number in the normal coherent factor is Poisson of fixed finite mean and the other factor has bounded degree, so this error is bounded by a fixed polynomial in \(K_R\) times the square root of a Poisson tail. Even after applying \(S_R\) and multiplying its squared norm by \(R^2\), it tends to zero. The norm of the slow quadratic part on this cutoff, including all output rows, is \(O(K_R+1)\). Comparing the true and canonical coefficients of each lowering or raising operation gives \(O((K_R+2)^2/R)\) for the error in the quadratic part. The similarity and the guard contribute errors tending to zero as well. Approximating the tangential ground in the form norm gives the required upper bound. This construction applies to any fixed source amplitude.

For the lower bound, completing the linear squares against a fixed fraction of the positive wave part and using the original occupation bound gives \(F_R+h^tQ_R+u^tP_R\ge c'\mathcal N-C'\), where \(F_R\) is the source-free slow energy. Thus any bounded-energy sequence has bounded mean occupation and constraint defect \(O(R^{-1})\) in norm. Finite box is essential: each cutoff of total occupation \(\mathcal N\) has finite rank, yielding a norm-converging subsequence. Test the constraint against finite-particle outputs. The adjoints of the spin annihilators on those test vectors converge in norm to the canonical adjoints, so the strong limit satisfies \((Ca-\eta)\psi=0\). The bounded mean occupation puts this identity in the annihilation-operator domain.

Complete the slow \(P,Q\) squares against their whole linear drives. Their outputs on the sequence are bounded in norm. Against each finite-particle test vector their weak limits are the corresponding shifted canonical quadratures on \(\psi\). Lower semicontinuity of squared norms yields the canonical slow form as a lower bound; the nonnegative guard can be discarded. This proves ground-energy convergence, then (1) by subtraction. The finite-volume positive pinned tangential oscillator has a unique ground, so embedded collective ground vectors also converge up to phase. This argument takes the capacity limit at fixed sources, box, pin and stiffness convention. It does not interchange source derivatives, flux sectors, or a vanishing pin with that limit.

## Static tensor source

In the staggered Fourier chart let \(v_i=2\sin(k_i/2)\), \(\ell=|v|^2\), \(n=v/\sqrt\ell\) and \(P_\perp=I-nn^t\). Use \(DS=iSv\), \(BS=\ell\,{\rm tr}(P_\perp S)\), with the source rows rescaled with the rows of \(C\) (the native vector row may carry the factor two, and its scalar row the opposite sign). Take zero spatial means for all sources and leave the unsourced homogeneous oscillators pinned. At \(k\ne0\) give the rows the static section
\[
 DQ=0,\qquad BQ=-g\rho,\qquad DP=d g j,\qquad BP=0,\qquad
 h=g(T+\rho I/2),\quad u=0.
\]
Here \(j\cdot n=0,\ Tn=0\), with the usual real-space reality condition in the chosen chart. Equivalently choose \(\eta=C(q_N+i p_N)/\sqrt2\). The least-norm fixed coordinates satisfy \(q_N=-g\rho P_\perp/(2\ell)\), \(p_N=-idg(jn^t+nj^t)/\sqrt\ell\). Substitution into (1) gives the energy contribution per Fourier label, in unitary Fourier normalization,
\[
 \frac{\Delta E_k}{g^2}
 =\frac{d^2|j|^2}{\ell}
  +\frac{(r+\ell)|\rho|^2}{4\ell^2}
  -\frac{\operatorname{Re}[\bar\rho({\rm tr}\,T+\rho)]}{2\ell}
  -\frac{\|\Pi_{\rm TT}T\|^2}{2(r+\ell)} .
\]
The expression has a finite limit as \(r\downarrow0\) for each fixed nonzero spatial momentum. Choose \(d^2=1\). Using \(\|\Pi_{\rm TT}T\|^2=\|T\|^2-|{\rm tr}\,T|^2/2\) on conserved stresses, the result is
\[
 \Delta E_k=-\frac{g^2}{2\ell}
 \left(|\rho|^2-2|j|^2+\|T\|^2-\tfrac12|{\rm tr}\,T-\rho|^2\right).
\]
This is the static conserved-source Einstein tensor contraction under the prescribed gains. The box calculation permits any large-volume or small-pin extrapolation for which these sums are controlled separately. It supplies neither a dynamical constraint algebra nor a result for noncommuting matter sources. [Causality and the relative source couplings](SIX_COMPONENT_CAUSAL_EXCHANGE.md) · [Canonical exchange checks](scripts/tensor_shifted_spin_exchange.py)

The finite-spin check retains every state on a \(1\times2\times1\) carrier with all six collective flavors. With simultaneous coordinate and momentum shifts and a tangential slow drive it compares the expanded microscopic penalty to a direct sum of squared residuals. The energy differences at \(R=1,2,3\) are \(0.89939649,\ 1.21603439,\ 0.94566335\), far from the asymptotic \(0.00812636\) for these parameters. These small capacities illustrate the effect of clipping. A separate single-channel check reaches \(R=256\), where the energy difference is \(-0.05021260\) against the coherent target \(-0.04980000\). The convergence theorem above carries the large-capacity conclusion for all six channels. [Native spin matrices and ground energies](scripts/tensor_finite_spin_static_source.py)

## Real-time transport of a prescribed moving source

At the same fixed box, \(r>0\) and \(\Gamma>0\), take a fixed time interval \([0,T]\). Let \(\eta(t)\in{\rm ran}\,C_{\mathbb C}\) be \(C^2\), and \(h(t),u(t)\) be \(C^1\). All are prescribed classical histories independent of \(R\). Write \(W(t)=\exp(\zeta(t)\cdot a^\dagger-\bar\zeta(t)\cdot a)\), \(P\) for the source-free constraint-space projection, \(P_\eta=WPW^\dagger\) and \(F(t)\) for the canonical slow wave plus drives. The limiting evolution on an initial physical vector is \(\Psi(t)=W(t)\chi(t)\), where
\[
 i\dot\chi=\left(PW^\dagger F(t)WP+
        \operatorname{Im}(\zeta^\dagger\dot\zeta)P\right)\chi .
\]
The last term follows from \(P W^\dagger\dot W P=i\operatorname{Im}(\zeta^\dagger\dot\zeta)P\). In the real-time action it contributes \((p_N\cdot\dot q_N-q_N\cdot\dot p_N)/2\), equal to \(p_N\cdot\dot q_N\) up to an endpoint derivative. Smooth motion on the chosen time scale is allowed; no additional slow variation relative to the tangential wave frequencies is required.

Here is a norm proof which retains this phase. Start with \(\chi(0)\) in the domain of every power of total occupation. The finite-mode driven quadratic tangential evolution and coherent displacements preserve this space, with all occupation moments bounded on compact time intervals. This follows either by the affine Heisenberg evolution of the finitely many ladder operators or the explicit driven oscillator propagator. Set
\[
 D_\eta=W\,d\Gamma(C^\dagger C)\,W^\dagger,\qquad
 y=(i\partial_t-F)\Psi,\qquad w=\Gamma^{-1} D_\eta^+y .
\]
The projected evolution gives \(P_\eta y=0\), so \(\Gamma D_\eta w=y\). In the undisplaced frame the pseudoinverse of \(d\Gamma(C^\dagger C)\) commutes with occupation and has norm bounded by the inverse smallest positive eigenvalue of \(C^\dagger C\). Thus \(w,\dot w,\Psi,\dot\Psi\) have uniformly bounded moments of every order. This inverse is taken only in canonical Fock space.

Take \(K_R=\lfloor R^{1/8}\rfloor\), \(\chi_K=\mathbf1_{\mathcal N\le K_R}\) and construct the actual spin-chart trial history
\[
 \Phi_R=S_R\chi_K\Psi+R^{-2}\chi_K w .
\]
For the leading piece the exact lowering intertwiner makes the defect \((CB_R-\eta)S_R\chi_K\Psi\) come solely from the missing degree-\(K_R+1\) row of \(\Psi\). Its norm is \(O(K_R^{-j})\) for every fixed \(j\), uniformly in time, since moments of arbitrarily high order are available. Acting by the adjoint shifted row on its output costs \(O(\sqrt{K_R+1})\); even the penalty multiplied by \(R^2\) tends to zero in norm. On the correction piece, \(D_{R,\eta}\chi_K w\to D_\eta w\) in norm for \(D_{R,\eta}=(CB_R-\eta)^\dagger(CB_R-\eta)\) summed over rows. Indeed the ordinary coefficients of a quadratic polynomial in the true spin ladders differ from their canonical values by \(O((K_R+2)^2/R)\) on this cutoff, and the cutoff tails vanish in its graph norm. The same comparison applies to \(F_R(t)\). Its norm on the cutoff is \(O(K_R+1)\); hence the \(O(K_R^2/R)\) norm difference of \(S_R\) from the identity also disappears after \(F_R\) acts. The nonnegative occupation guard tends to zero on the cutoff.

Consequently \((i\partial_t-H_R(t))\Phi_R\to y-\Gamma D_\eta w=0\) uniformly on \([0,T]\). Duhamel's inequality and unitarity give uniform-in-time vector-norm convergence of the true evolution for any sequence of spin initial vectors converging in the common occupation space to \(\Psi(0)\). Density and unitarity extend the result from initial vectors with all moments to all physical initial vectors. A static ground-state preparation at the initial source satisfies the initial convergence by the previous theorem. This proof controls the phase directly and uses no assumed spectral gap for the displaced finite-spin constraint.

When the normal histories return to their initial values, the resulting normal contribution to the action relative to the source-free path is the integral of \(p_N\cdot\dot q_N\) minus the classical normal slow energy and its source couplings. The tangential driven oscillator keeps its own time ordering. One may therefore first take the fixed-history capacity limit of transition amplitudes and then take source-amplitude differences or smooth frequency limits of the canonical answer. Uniform estimates for amplified frequency, a shrinking pin, growing boxes, or noncommuting source operators would require another argument.

An independent closed path uses one native lowering channel, isotropic slow energy and \(\zeta(t)=0.45e^{1.3it}\). In the rotating occupation frame the finite-spin propagator is exactly generated by \(H_R(0)+1.3\,\mathcal N\). After one period the normal Berry phase is \(-2\pi(0.45)^2\). The vector-norm errors against the dynamical-plus-geometric phase are \(0.05744,\ 0.01208,\ 0.00287\) at \(R=16,64,256\). Omitting the geometric phase gives error \(1.186\) at \(R=256\). [Exact rotating-frame calculation](scripts/tensor_finite_spin_static_source.py)
