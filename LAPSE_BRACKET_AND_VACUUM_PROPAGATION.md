# What a local clock commutator measures in an interacting vacuum

A dynamical bond spin can change the measured propagation of a scalar even when the **full operator commutator** of every two local energy advances is independent of the spin kinetic rate. In the model below that rate can nevertheless be recovered from a frequency moment of the true interacting ground state. The calculation uses the autonomous Hamiltonian and its physical probe. It also gives a separate classical criterion for testing the propagation velocities of two interacting polarizations against a proposed normal-deformation bracket.

## A local positive model with a moving stiffness

Use a finite periodic chain with unit spacing, \(\hbar=1\), \([q_i,p_j]=i\delta_{ij}\), \(d_i=(Dq)_i=q_{i+1}-q_i\) and one spin with Pauli matrices \(X_i,Z_i\) on each forward bond. Anchor each bond at \(i\). Let
\[
 \begin{split}
 H[N]&=\sum_i N_i\left[\tfrac12p_i^2+U(q_i)+\tfrac12 C_i d_i^2+
                         \tfrac{\Delta}{2}(1-X_i)\right],\\
 C_i&=c_0+c_1 Z_i,\qquad c_0>|c_1|>0,\qquad H=H[1].
 \end{split}
\]
Take \(U(q)=m^2q^2/2+\lambda q^4/4,\ m>0,\lambda\ge0,\Delta\ge0\). All terms in \(H\) are positive. A spatial lapse samples the actual local energy. The spin changes the local scalar stiffness, and the energy changes the spin since \([X_i,Z_i]\ne0\).

Writing \(n=\mathrm{diag}(N)\), \(m_M=\mathrm{diag}(M)\), \(A[n]=D^t n C D\), the true equal-time commutator on smooth tests is
\[
 [H[N],H[M]]/i=\tfrac12[p^tKq+q^t K^tp],\qquad
 K=m_M A[n]-n A[m_M].
\]
Every local \(U\) term and every spin-flip term cancels. In particular the resulting **operator** is identical for all \(\Delta,\lambda\) even though its expectation can depend on their ground states. This is the one-axis version of the spin-stiffness clock bracket. In the smooth classical limit its leading coefficient is \(C(NM'-MN')\) multiplying the canonical translation current. [Original spin-clock construction](SPIN_CLOCK_BRACKET.md)

## Ground-state sum rules at fixed quantum normalization

For any real normalized site profile \(f\) let \(Q=f^t q\), \(P=f^t p\), and denote the excitation energies above the true ground \(\Omega\) by \(\omega_n\). The probability measure
\[
 d\nu_f(\omega)=2\sum_n \omega_n |\langle n|Q|\Omega\rangle|^2\,
                     \delta(\omega-\omega_n)\,d\omega
\]
is normalized by \(\langle[Q,[H,Q]]\rangle=1\) and is accessible from the spectral part of the retarded coordinate response. For a complex Fourier mode one can average its two real quadratures, or use translation and inversion symmetry. The following calculation requires finite polynomial moments; the confining finite system admits the requisite tests on its ground state.

Set \(V(q,Z)=\sum_i[U(q_i)+C_i d_i^2/2]\), \(F=f^t\nabla V\), \(A=D^t C D+\mathrm{diag}(U''(q_i))\), and \(g_i(q)=c_1 (Df)_i d_i\). The single and double Hamiltonian commutators of \(Q\) give \(-iP\) and \(F\). Inserting energy eigenstates turns the third and fifth spectral moments into ordinary double commutators of \(P\) and \(F\). Thus
\[
 \begin{split}
 \int\omega^2\,d\nu_f&=\langle[P,[H,P]]\rangle
                       =\langle f^t A f\rangle,\\
 \int\omega^4\,d\nu_f&=\langle[F,[H,F]]\rangle
                       =\langle\|Af\|^2\rangle+
                         2\Delta\sum_i\langle g_i(q)^2 X_i\rangle .       \tag{1}
 \end{split}
\]
Here \(F\) and its coordinate derivatives are commuting multiplication operators in the \(Z\) basis. The kinetic double commutator is \(\|\nabla F\|^2=\|Af\|^2\). The \(Z_i\)-dependent part of \(F\) is \(g_i(q) Z_i\), so the last term follows from \([Z_i,[-\Delta X_i/2,Z_i]]=2\Delta X_i\). The spin kinetic energy that cancels out of the lapse commutator enters directly in (1).

The variance of \(\omega^2\) is the right-hand side of the second equality in (1) minus \(\langle f^t A f\rangle^2\). The part involving \(A\) is nonnegative by Cauchy–Schwarz. For \(\Delta>0\), every active spin term is strictly positive when \((Df)_i\ne0\). To see this, take the real spin-\(Z\) basis. Each scalar potential at fixed spin orientation has a strictly positive scalar heat kernel. Expanding the bounded spin-flip part in imaginary time inserts positive matrix elements between orientations. Any pair of orientations is connected by finitely many flips, so the total semigroup improves positivity. Its unique ground wavefunction \(\psi_\sigma(q)\) is strictly positive almost everywhere in every orientation. The expectation of \(g_i^2 X_i\) is the sum over \(\sigma\) of integrals of \(g_i(q)^2\psi_\sigma(q)\psi_{\sigma^i}(q)\), where \(\sigma^i\) is the configuration with spin \(i\) flipped. Each nonzero strain factor has positive integral. This strict result uses the ground state. It would fail for a generic excited state with nodal signs.

For comparison, at \(\Delta=\lambda=0\) the orientation minimizing all \(C_i\) gives the harmonic ground sector. Any other orientation adds a positive nonzero bond potential, which raises its oscillator ground energy on the finite ring. Every normalized Fourier-coordinate probe in the selected ground has a single spectral line. At any \(\Delta>0\) every nonconstant Fourier-coordinate probe has strictly positive variance. Additional spectral weight is compatible with a persisting sharp pole.

## A clock rate determined from physical measurements

For a harmonic onsite pin, \(\lambda=0\), translation invariance gives the exact first moment in squared frequency \(m^2+\langle C_0\rangle\widehat k^2\), where \(\widehat k^2=4\sin^2(k/2)\). On a normalized complex plane wave \((Df)_i=(e^{ik}-1)f_i\). Subtract the mean stiffness from \(C\) in the first part of the variance and expand the squared norm of \(D^t(C-\langle C\rangle)Df\). Only equal-site and nearest-bond products appear. The result at every \(k\ne0\) is
\[
 \frac{\operatorname{Var}_{\nu_k}(\omega^2)}{2c_1^2\widehat k^2}
  =\operatorname{Var}(Z_0)-\cos k\,\operatorname{Cov}(Z_0,Z_1)
      +\Delta\langle d_0^2 X_0\rangle .                                  \tag{2}
\]
The denominator \(\langle d_0^2 X_0\rangle\) in solving this equation for \(\Delta\) is strictly positive for \(\Delta>0\). The bracket coefficient, scalar spectral width and simultaneous spin–strain correlations can therefore be checked against one another without fitting a prescribed time-dependent metric. At \(k=0\) the harmonic pin protects the center mode. No lower bound uniform in a joint volume and spacing limit is claimed.

A scalar self-interaction produces a different, simple contribution when the stiffness is constant. Translation invariance and (1) then give \(\operatorname{Var}_{\nu_k}(\omega^2)=\operatorname{Var}(U''(q_0))\) for all \(k\). In particular a quartic potential contributes \(9\lambda^2\operatorname{Var}(q_0^2)>0\) in the true finite-volume ground. Thus even the entire set of equal-time lapse brackets fails to specify the propagator of that same Hamiltonian.

## A separate nonlinear propagation test for two classical polarizations

Let \(h(q,p,s)\) be a smooth local energy for finitely many canonical fields in one spatial dimension, with \(s=\partial_x q\) and positive definite \(h_{pp}\). Direct canonical variation gives
\[
 \{H[N],H[M]\}=\int (NM'-MN')\, h_p\cdot h_s .
\]
With the displayed density and the canonical spatial translation density \(p\cdot s\), a flat unit-coefficient bracket for all profiles and all configurations requires \(h_p\cdot h_s=p\cdot s\) pointwise. The Legendre transform \(L(q,v,s)=p\cdot v-h\) converts this equation to \(v\cdot L_s+s\cdot L_v=0\).

There is an independent physical condition. Suppose each of the polarization eigenmodes has the measured characteristics \(+1,-1\) on **every** admissible background jet, with complete sets of polarization vectors in both characteristic spaces. For each sign the matrix characteristic polynomial evaluated on that speed annihilates the whole polarization space. Consequently \(L_{vv}+L_{ss}=0\) and \(L_{vs}+L_{sv}=0\) as matrices. With \(\ell=v+s,\ r=v-s\), these become \(L_{\ell\ell}=L_{rr}=0\). Locally \(L\) is affine in each of \(\ell,r\) separately. Since \((s\cdot\partial_v+v\cdot\partial_s)\ell=\ell\) and its action on \(r\) is \(-r\), the bracket removes the terms linear in \(\ell\) alone or \(r\) alone. Hence
\[
 L=\tfrac12[v^tG(q)v-s^tG(q)s]+v^tB(q)s-U(q),\quad
 G=G^t>0,\quad B=-B^t .
\]
These energies satisfy both tests. In two target dimensions the two-form is locally closed. A curved target metric still gives genuine nonlinear wave interactions. The two measured conditions leave the target curvature and potential free. Degenerate non-diagonalizable propagation, higher derivatives and different density improvements lie outside this classification.

The propagation assumption is essential. The positive scalar Born–Infeld density \(h=\sqrt{(1+p^2)(1+s^2)}-1\) obeys \(h_p h_s=ps\) exactly. At constant \(p=p_0,\ s=0\) the true autonomous perturbation speed is \(1/\sqrt{1+p_0^2}\). On the strictly local forward-difference chain, with \(\{q_i,p_j\}=\delta_{ij}/a\), the exact microscopic energy bracket is \(\sum_i (N_i M_{i+1}-M_i N_{i+1})h_{s,i}h_{p,i+1}\). For smooth profiles it converges to the displayed continuum bracket. The actual tangent frequency is \(2|\sin(ka/2)|/(a\sqrt{1+p_0^2})\). This example separates measuring a flat energy-current algebra from measuring a perturbation cone on a physical background. [Background-dependent scalar sound speed](https://arxiv.org/abs/hep-th/9904176)

[Reproducible quantum and classical checks](scripts/tensor_lapse_spectral_width.py) use the genuine coupled ground state. On two periodic sites the odd scalar coordinate is one oscillator coupled to both bond spins. At \(\Delta=1\) its measured squared-frequency variance is \(1.59148265\), including \(0.52314831\) from the spin kinetic term. The checker recovers three nonzero clock rates from (2), verifies the equal operator bracket in a low-occupation sector for different couplings, and reproduces the same quartic variance \(0.11585175\) at zero and staggered momentum. Independently, linearizing the autonomous Born–Infeld chain at \(p_0=1\) gives speed \(0.707106781\). These tests address physical propagation in the specified local models. Showing that a microscopic gravity vacuum selects a refoliation symmetry remains a further step.
