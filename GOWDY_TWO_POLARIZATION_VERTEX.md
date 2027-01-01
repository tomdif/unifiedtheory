# Domain of the first counterpolarization interaction on a doubled Hankel vacuum

At fixed positive area time the first unpolarized Gowdy interaction, even averaged over the entire spatial circle and Wick ordered, has no vacuum vector in the tensor product of the two free Hankel Fock spaces. A proper-time interpretation requires a separately measured metric; all switches below are in *area time*. A smooth finite-duration switch does give a finite first-order vacuum vector. The distinction can be quantified directly from the exact one-polarization modes.

## A sharp neutral three-particle channel

Use standard target coordinates \(P,Q\), with target metric \(dP^2+e^{2P}dQ^2\), normalized periodic spatial measure \(dz/(2\pi)\), \(\hbar=1\), and unit wave-map action coefficient. In area time \(t\), the canonical Hamiltonian is
\[
 H(t)=\tfrac12\int \left[(\pi_P^2+e^{-2P}\pi_Q^2)/t+
             t(P_z^2+e^{2P}Q_z^2)\right]\,\frac{dz}{2\pi}.
\]
The cubic expansion about \(P=Q=0\) is \(C(t)=\int :P[tQ_z^2-\pi_Q^2/t]:\,dz/(2\pi)\). This is a fixed-coordinate, perturbative measurement of the first nonlinear term. The full positive Hamiltonian has a distinct, nonpolynomial domain problem. [Berger and Moncrief, unpolarized Gowdy wave equations and Hamiltonian](https://doi.org/10.1103/PhysRevD.48.4676) · [Uniform microscopic vacuum](scripts/tensor_gowdy_harmonic_extension.py)

In each free field use the unscaled modes \(w_n(t)=\sqrt{\pi}\,H_0^{(2)}(|n|t)/2\), so \(\pi_Q=t\dot Q\) in the interaction picture. Retain \(0<|n|\le\Lambda\) with \([a_n,a_m^\dagger]=\delta_{nm}\). The displayed test uses exclusively nonzero harmonics. Adding a separately quantized homogeneous mode cannot cancel projections onto these three nonzero quanta. The count below is for the nonzero-mode vertex.

For a single \(P\) quantum \(r>0\) and two distinct \(Q\) quanta with momenta \(k>0,-k-r\), the matrix element on the product vacuum is
\[
 A_{r,k}=2t\,\bar w_r
 \left[k(k+r)\bar w_k\bar w_{k+r}
       -\dot{\bar w}_k\dot{\bar w}_{k+r}\right].
\]
All these normalized final states have exactly zero total momentum. Their squared amplitudes add. On any compact interval of positive \(t\), Hankel asymptotics give \(|w_n|^2=1/(2t|n|)+O(|n|^{-3})\) and \(\dot w_n/w_n=-i|n|+O(1)\). Consequently \(|A_{r,k}|^2=4|w_r|^2 k(k+r)(1+O_t(1/k))\), uniformly for \(k\ge1,r>0\). For fixed \(r\) alone this produces an order-\(\Lambda^3\) lower bound.

Including both signs of \(r\), the opposite-direction \(Q\) contribution has leading expression
\[
 \frac4t\sum_{r=1}^{\Lambda-1}\frac1r\sum_{k=1}^{\Lambda-r}k(k+r).
\]
The \(O(r^{-3})\) error in \(|w_r|^2\) sums to \(O_t(\Lambda^3)\); the relative \(O_t(1/k)\) error sums to \(O_t(\Lambda^2\log\Lambda)\). The inner sum differs from \(\Lambda^3/3\) by \(O(\Lambda^2(r+1))\). For same-direction \(Q\) pairs the magnitude squared is bounded by \(C_t k l/(k+l)\), where \(k,l>0\), \(r=-(k+l)\), with a smaller permutation factor for coincident modes. Their total is \(O_t(\Lambda^3)\) even without using the derivative cancellation in that channel. Therefore
\[
 \boxed{\ \|C_\Lambda(t)\Omega\|^2
       = \frac{4}{3t}\Lambda^3\log\Lambda+O_t(\Lambda^3).\ }
\]
Vacuum offsets, lower-degree counterterms, and ordinary changes of Wick ordering leave the three-particle projection unchanged. This rules out convergence on the free vacuum as an operator vector for the displayed equal-time vertex. It allows densely defined forms, different fields, different vacua, and other interaction prescriptions.

## Finite duration and its sharp-limit price

Let \(H\) be a twice continuously differentiable compactly supported nonnegative window of unit integral and \(H_\delta(s)=\delta^{-1}H((s-t_*)/\delta)\), with the support kept in \(s>0\). Use the same creation operators at every time, retaining the actual Hankel phases before integrating. The switched first-order vector exists in norm as \(\Lambda\to\infty\). Moreover
\[
 \left\|\int H_\delta(t) C(t)\Omega\,dt\right\|^2
       = \Theta_{t_*,H}\big(\delta^{-3}\log(1/\delta)\big)
       \quad(\delta\downarrow0).
\]

To see the upper bound, factor the creation phase \(e^{it(|r|+|k|+|l|)}\) from each coefficient. The remaining Hankel amplitudes and their first two derivatives are bounded on a common positive compact time interval by \(C\sqrt{|kl|/|r|}\). This follows by differentiating the large-real-argument Hankel symbol after removing its outgoing phase; finitely many low modes have ordinary smooth bounds. Two integrations by parts bound the switched coefficient by the same envelope times \(C(1+\delta(|r|+|k|+|l|))^{-2}\). The squared envelope summed through maximum momentum \(R\) is \(O(R^3\log(2+R))\) by the preceding count. Summing dyadic momentum shells gives the stated upper bound and convergence at every fixed \(\delta\).

For the lower bound take \(K=\lfloor c/\delta\rfloor\), \(K/2\le k\le3K/4\), and \(r_0\le r\le K/4\). Here \(r_0\) is fixed sufficiently large for the uniform Hankel estimates. Choose the fixed \(c>0\) small enough that the total creation phase rotates by less than \(\pi/4\) over the support of \(H_\delta\). The leading opposite-direction envelope varies continuously over this shrinking interval with a relative error bounded uniformly by \(O(1/r_0)+O(\delta)\). Positivity and unit integral of the switch give squared amplitudes bounded below by \(c' k(k+r)/r\) throughout this set. Their sum is bounded below by a positive constant times \(K^3\log K\). A finite first-order switched vector does not by itself construct higher orders or a self-adjoint equal-time Hamiltonian.

## Changing target coordinates

The target admits Fermi coordinates about the polarized geodesic, with metric \(dy^2+\cosh^2 y\,dx^2\). For example, its hyperboloid embedding is \((\cosh y\cosh x,\cosh y\sinh x,\sinh y)\). The cubic in these coordinates vanishes. The first counterpolarization term is quartic,
\[
 C_4(t)=\tfrac12\int :y^2[t x_z^2-\pi_x^2/t]:\,dz/(2\pi).
\]
In the free doubled vacuum defined in these coordinates, the normalized four-particle state with \(y\) momenta \(1,-1\) and \(x\) momenta \(k,-k\) has matrix element \(2t\bar w_1^2[k^2\bar w_k^2-\dot{\bar w}_k^2]\). Its magnitude divided by \(k\) tends to \(2|w_1(t)|^2>0\). Even this fixed sector gives squared norm growing at least as \(\Lambda^3\). The order of the first vertex depends on the target chart. Both calculations concern the naive free product construction in their respective coordinates; neither assumes that the nonlinear field redefinition is implemented by a unitary on those Fock spaces.

At \(t=1\), the measured slope of \(\|C_\Lambda\Omega\|^2/\Lambda^3\) against \(\log\Lambda\) over the final doubling to 2048 was 1.32436, approaching \(4/3\). The quartic's fixed-channel amplitude divided by \(k\) was 0.931980. With switch half-width 0.2, cutoff 32, 64 and 128 gave squared norms 1408.35235, 1408.61055 and 1408.61287. [Executable vertex and switching check](scripts/tensor_gowdy_two_polarization_vertex.py)
