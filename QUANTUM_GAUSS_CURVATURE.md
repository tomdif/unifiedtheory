# An induced fourth-order Hamiltonian for noncommuting matter sources

On a fixed box, noncommuting quantum sources in the positive Gauss square generate a positive matter Hamiltonian at the scaling \(g=\alpha/\sqrt R\). The original collective-spin cutoff gives the same coefficient as canonical annihilators even in the presence of tangential tensor excitations. A finite-spin correction at the relevant order can be nonzero as a vector. Its projection onto the physical space vanishes.

Use the original six-channel spin lowering operators, stiffness prefactor \(\Gamma R^2\), the guarded quadratic slow wave with fixed positive pin, and a fixed finite-dimensional matter register with bounded Hamiltonian. Require the source column to satisfy all linear row relations of \(C\) as operator identities. Diagonalize the normal constraint by singular vectors, writing its canonical square as
\[
 D(g)=\sum_i w_i(a_i-gZ_i)^\dagger(a_i-gZ_i),\qquad w_i>0 .
\]
The \(a_i\) are an orthonormal set spanning the normal annihilators, \(w_i\) are the positive eigenvalues of \(C^\dagger C\), and \(Z_i\) are the rotated source rows divided by \(\sqrt{w_i}\). The \(Z_i\) are arbitrary fixed bounded register matrices, with no mutual normality or commutativity assumption. Write \(P\) for the normal vacuum projection, leaving both tangential Fock space and the register unrestricted; \(Q=1-P\). On that physical space the limiting slow Hamiltonian is
\[
 H_{\rm eff}=P F_0 P+\Gamma\alpha^4 K,\qquad
 K=\sum_{i<j}\frac{w_iw_j}{w_i+w_j}
 [Z_i,Z_j]^\dagger[Z_i,Z_j] .
\]
Here \(F_0\) includes the canonical slow wave, its normal vacuum constant and the register Hamiltonian. Any bounded linear slow source carrying a factor \(g\) vanishes in this scaling on fixed-particle inputs. The term \(K\) acts on matter. A continuum coupling to the propagating tensor and a fixed-gain model with noncommuting sources require separate arguments. [Collective-spin chart and moving-source convergence](FINITE_SPIN_STATIC_GAUSS.md)

## The canonical normal residual

Seek a graph \(J(g)=P+\sum_{k=1}^4 g^k J_k\), with \(PJ_k=0\), on the physical space. First choose \(J_1=\sum_i a_i^\dagger Z_i P\). The next dressing can be written \(J_2=\tfrac12\sum_{ij}a_i^\dagger a_j^\dagger S_{ij}P\), \(S_{ij}=S_{ji}\). The coefficient of the second-order defect in row \(i\) is
\[
 r_i=(a_iJ_2-Z_iJ_1)=\sum_j a_j^\dagger(S_{ij}-Z_i Z_j)P .
\]
The least-squares minimizer has \(S_{ii}=Z_i^2\), and \(S_{ij}=(w_i Z_i Z_j+w_j Z_j Z_i)/(w_i+w_j)\) for \(i\ne j\). Thus \(\sum_i w_i a_i^\dagger r_i=0\) and \(\sum_i w_i r_i^\dagger r_i=K\) on \(P\). These are operator identities and hold for arbitrary superpositions of physical register states.

Write \(D(g)=D_0+gV_1+g^2V_2\), with \(D_0=\sum_i w_i a_i^\dagger a_i\). Define \(J_3=-D_0^+(V_1J_2+V_2J_1)\) and \(J_4=-D_0^+(V_1J_3+V_2J_2)\), where the pseudoinverse is zero on \(P\). The projected third-order coefficient vanishes by odd normal occupation. The resulting graph satisfies \(D(g)J(g)=g^4 P K+O(g^5)\). To identify its projected fourth-order coefficient, pair with \(J(g)\) on both sides: the exact squared-defect representation starts at \(g^4\sum_i w_i r_i^\dagger r_i\). The graph and remainders insert only finitely many normal excitations, uniformly on any tangential input.

## Why local spin saturation leaves the coefficient intact

Write \(\epsilon=R^{-1/2}\), \(g=\alpha\epsilon\), and \(B=\tfrac12\sum_x N_x(N_x-1)\). On occupations below the local cap the exact diagonal similarity gives \(S_R^{-1}B_{R,xj}S_R=a_{xj}\) and \(S_R^{-1}B_{R,xj}^\dagger S_R=a_{xj}^\dagger(1-\epsilon^2N_x)\). Since \([a_{xj}^\dagger,B]=-a_{xj}^\dagger N_x\), transforming the entire native spin square gives
\[
 S_R^{-1}D_R(g)S_R=D(g)+
 \epsilon^2\sum_i w_i[a_i^\dagger,B](a_i-gZ_i).
\]
This identity keeps the site occupations on their actual sites, even if \(a_i\) is a spatially extended normal mode. On \(J(g)\) the extra term begins at \(\epsilon^2g^2 L_r\), with \(L_r=\sum_i w_i[a_i^\dagger,B]r_i\). After multiplication by \(\Gamma R^2\) it is of order one. Nevertheless \(P L_r=0\): \(P a_i^\dagger=0\) and \(\sum_i w_i a_i^\dagger r_i=0\). There is no need to commute \(B\) with the normal or tangential projections.

For a physical vector \(\varphi\) in the domain of all occupation powers, use the actual spin-chart test vector
\[
 \Phi_R(\varphi)=S_R{\bf1}_{N\le R^{1/8}}
    \left[J(\alpha\epsilon)\varphi+\epsilon^4 w(\varphi)\right],\qquad
 w(\varphi)=-D_0^+\big[\Gamma^{-1}Q F_0\varphi+\alpha^2 L_r\varphi\big].
\]
The polynomial graph gives \(\epsilon^{-4}D(g)J(g)\varphi=\alpha^4K\varphi+O(\epsilon)\), and its native correction contributes \(\alpha^2L_r\varphi+O(\epsilon)\) before multiplying by \(\Gamma\). The corrector cancels this last leading vector and the part \(Q F_0\varphi\) of the slow force. The inverse \(D_0^+\) has norm at most \(1/\min w_i\) at the fixed box and commutes with occupation. The transformed slow wave differs from \(F_0\) by \(\epsilon^2\) times fixed polynomials in the ladders and an additional \(O(\epsilon^4)\) polynomial guard. All the above errors are bounded in norm by \(C_\varphi\epsilon\) using a finite number of occupation moments. At the cutoff, uniformly bounded sufficiently high moments make boundary rows negligible even after multiplication by \(\epsilon^{-4}\). The diagonal \(S_R\) is bounded there, and on smooth vectors it tends to the identity with error \(O(\epsilon^2)\). Thus
\[
 \|\Phi_R(\varphi)-\varphi\|=O_\varphi(\epsilon),\qquad
 \|H_R\Phi_R(\varphi)-H_{\rm eff}\varphi\|=O_\varphi(\epsilon).
\]
Embedding the spin chart into the common Fock space is understood in these norm comparisons.

On a fixed finite time interval take \(\varphi(t)=e^{-itH_{\rm eff}}\varphi(0)\). The finitely many pinned oscillators and bounded register Hamiltonian preserve all the required moments of \(\varphi,\dot\varphi\). Applying the preceding residual estimate and Duhamel's inequality gives \(O_T(R^{-1/2})\) vector-norm convergence for a smooth physical input prepared with \(O(R^{-1/2})\) initial error. By density the convergence holds without a specified rate on arbitrary physical inputs with norm-convergent preparations. For static spectra the approximating graph supplies min–max upper bounds. The positive square and the original slow occupation bound give norm compactness of any bounded-energy spin eigenvector sequence. Its residual \(\|(C B_R-g\eta)\psi_R\|=O(R^{-1})\) and \(g\to0\) force its limit into \(P\). Testing its eigenvalue equation against \(\Phi_R(\varphi)\) identifies every nonzero norm limit as an eigenvector of \(H_{\rm eff}\), including multiplicities by min–max and orthogonality. This gives convergence of each fixed eigenvalue. The constants are not stated to be uniform in box size, source norms or register dimension.

## A splitting measurable by the register

Take \(w_1=1,w_2=2\), \(\Gamma=\alpha=1\), and a qutrit with \(Z_1=|0\rangle\langle1|+\mathrm{h.c.}\) and \(Z_2=|1\rangle\langle2|+\mathrm{h.c.}\). The predicted additional Hamiltonian is \(\tfrac23(|0\rangle\langle0|+|2\rangle\langle2|)\). A register Hamiltonian \(0.37 Z_1-0.22Z_2\) does not commute with this splitting. The two-normal native spin calculation shares one local capacity, keeps the full triangular occupation chart, and initializes the spin in its unforced vacuum. At time \(2.3\) the norm errors against the augmented register evolution are \(0.876,\ 0.473,\ 0.302\) at \(R=4,12,28\). The corresponding limiting change caused by the induced Hamiltonian is \(0.978\). The finite-capacity errors in the three lowest energies are \(0.425,\ 0.178,\ 0.084\).

A separate two-site calculation puts one actual particle in a tangential combination. The saturation term \(L_r\) then has norm \(0.8660\) in the chosen normalization while its projection onto the physical subspace has norm below \(3\times10^{-16}\). This checks the cancellation used in the full six-channel proof with a genuine spatially distributed normal. [Finite-spin dynamics and local saturation check](scripts/tensor_quantum_gauss_curvature.py)
