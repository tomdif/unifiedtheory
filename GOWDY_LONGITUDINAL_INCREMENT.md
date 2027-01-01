# A longitudinal quantum metric increment with incompatible sharp-time moments

The physical longitudinal endpoint in the [moving-rod reduction](GOWDY_LIVE_LONGITUDINAL_CLOCK.md) can be quantized on horizontal areal slices of the polarized wave. Its logarithmic increment has a self-adjoint operator, a unitary phase and a bounded negative exponential. No nonzero state in this representation has finite third absolute moments of those increments on two adjacent sharply ended intervals. This includes translation-neutral states. The result concerns a particular reconstruction from the wave, with the time endpoints and ordering given below. It does not assert divergent outcomes for every possible proper clock.

## A spectral representation on wave states

Take \(I=[a,b]\), \(0<a<b\), circle average \(\langle\cdot\rangle_z=(2\pi)^{-1}\int dz\), and \(\hbar=1\). Normalize the canonical wave with this spatial measure and freeze its homogeneous mode. From \(c=-\log(T)/4+\lambda/4\) and \(\lambda_T=T(P_T^2+P_z^2)\), define
\[
 L_I=\int_a^b\langle{:}T(P_T^2+P_z^2){:}\rangle_z\,dT,\qquad
 \bar c(b)-\bar c(a)=-\tfrac14\log(b/a)+L_I/4 .
\]
The colons use the outgoing Hankel vacuum, fixed on solutions. A state-independent finite change of its mean cannot change the domain conclusions. Normalize the signed modes by \(u_n(T)=\sqrt\pi\,H_0^{(2)}(nT)/2\) for \(n>0\). In the expansion \(u_{|n|}e^{inz}a_n+\mathrm{h.c.}\) the Wronskian is \(T(u_n\bar u'_n-u'_n\bar u_n)=i\). The mode pairs give
\[
 L_I=\sum_{n>0}[d_n(N_{+n}+N_{-n})+b_n a_{+n}a_{-n}+\bar b_n a_{+n}^\dagger a_{-n}^\dagger],\quad
 (d_n,b_n)=2\int_a^b T\big(|u_n'|^2+n^2|u_n|^2,\ (u_n')^2+n^2u_n^2\big)dT .
\]
A useful exact primitive for the second integrand is \(2[Tu_nu_n'+T^2((u_n')^2+n^2u_n^2)]\). For the first, replace squares by squared moduli and take the real part of the cross term. The Bessel equation verifies these identities directly.

One has \(d_n>|b_n|\): equality in the two triangle inequalities would require \(u_n'\) and \(u_n\) to have the same complex phase modulo \(\pi\), contrary to their Wronskian. Define \(\epsilon_n=(d_n^2-|b_n|^2)^{1/2}\) and \(z_n=-\bar b_n/(d_n+\epsilon_n)\). The pair ground vector is \((1-|z_n|^2)^{1/2}\sum_{j\ge0}z_n^j|j,j\rangle\). In its quasiparticle basis the full operator is \(L_I=E_I+\sum\epsilon_n(\widetilde N_{+n}+\widetilde N_{-n})\), \(E_I=-\sum |b_n|^2/(d_n+\epsilon_n)\).

For fixed interval the Hankel asymptotics with differentiated remainder give
\[
 d_n=2n(b-a)+O(n^{-1}),\quad
 b_n=\frac{e^{-2inb}/b-e^{-2ina}/a}{2in}+O(n^{-2}),\quad
 z_n=\frac{i}{8(b-a)n^2}\left(\frac{e^{2ina}}a-\frac{e^{2inb}}b\right)+O(n^{-3}).
\]
In the pair integrand, its leading fast-phase amplitude is \(-1/T\); the derivative of the remaining amplitude is \(O(1/n)\) uniformly on compact positive-time intervals. Integration by parts gives the endpoint expression. The energy shift is finite and the squeeze is square summable, so this full spectral representation is unitarily realized in the outgoing Fock space. The finite-mode operators converge in strong resolvent sense by the converging pair rotations and diagonal energy sums. In particular the wave-dependent endpoint phase \(e^{isL_I}\) and the bounded operator \(e^{-sL_I}\), \(s\ge0\), exist on the entire wave space. The endpoint phase has the physical overall normalization of the spatial integral used in the action. [Hankel expansions and derivative estimates](https://dlmf.nist.gov/10.17) · [Polarized-wave canonical quantization](https://arxiv.org/abs/gr-qc/0603006)

The outgoing-vacuum variance is \(\sum|b_n|^2\). For \(b=a+\delta\), replace the pair integrand by \(-e^{-2inT}/a\). The integrated remainder has \(\ell^2\) norm \(O_a(\delta)\): the subleading symbol costs \(O(\delta/n)\), and integrating the variation of \(1/T\) by parts gives the same bound. Since \(\sum_{n\ge1}\sin^2(n\delta)/n^2=(\pi\delta-\delta^2)/2\), the variance is \(\pi\delta/(2a^2)+O_a(\delta^{3/2})\). The root mean square increment is of order \(\sqrt\delta\) on this vacuum. An instantaneous operator derivative on this vector would require a stronger bound.

## Any two adjacent intervals

Let \(I=[a,b], J=[b,c]\), \(0<a<b<c\), and write \(S_I=L_I-E_I\ge0\). For the two pair ground states at index \(n\),
\[
 1-|\langle g_{I,n},g_{J,n}\rangle|^2
   =\frac{|z_{I,n}-z_{J,n}|^2}{|1-\bar z_{I,n}z_{J,n}|^2}.
\]
Their projectors act as the identity on the spectator modes. The sum of their excited-space projectors is at least \((1-|\langle g_{I,n},g_{J,n}\rangle|)I\), by the two-projection bound. Spectral calculus in each interval's own number basis gives, on any normalized vector and for \(p\ge1\),
\[
 \langle S_I^p\rangle+\langle S_J^p\rangle
 \ \ge\sum_{n>0}\min(\epsilon_{I,n},\epsilon_{J,n})^p
               (1-|\langle g_{I,n},g_{J,n}\rangle|).
\]
It suffices to prove this for finite partial sums before taking the supremum. There is no assumption that the two intervals' energies commute.

For adjacent windows of duration \(\pi\), \(n^2|z_{I,n}-z_{J,n}|\) tends to \((1/(ab)-1/(bc))/8>0\). For general adjacent windows the leading \(n^2\) mismatch is a finite sum of three endpoint phases with constant coefficients, up to \(O(1/n)\). After grouping equal frequencies modulo \(2\pi\), the sum of these coefficients up to the common factor \(i/8\) is \(1/(ab)-1/(bc)\). At least one group survives. The Cesàro mean square of the leading sum equals the sum of the squared moduli of the grouped coefficients, by summation of geometric progressions. It is strictly positive. Therefore at \(p=3\) the lower bound diverges logarithmically by partial summation. This excludes a common finite third absolute moment, and in particular a common finite mean of \(e^{s_I L_I}\) and \(e^{s_J L_J}\) for any positive \(s_I,s_J\). The same bound applies to normal mixed states.

The power is sharp. In the outgoing vacuum, the two-mode pair counts in the quasiparticle basis are independent geometric random variables \(J_n\) with parameters \(|z_n|^2=O(n^{-4})\). The total count \(D=\sum J_n\) has some finite positive exponential moment. For \(p\ge1\), \((\sum\epsilon_nJ_n)^p\le D^{p-1}\sum\epsilon_n^p J_n\) and independence gives \(\mathbb E[D^{p-1}J_n]\le C_p|z_n|^2\). Hence this single vacuum has finite absolute moments of all orders \(p<3\) for each interval. Smoothing the measurement in time with a compact smooth weight changes the conclusion: integration by parts makes \(b_n\) decrease faster than every inverse power, giving all polynomial moments in the outgoing vacuum. Finite positive exponential moments need a separate estimate.

At \(a=1,b=1+\pi,c=1+2\pi\) the scaled pair-ground distance was 0.026037616 at \(n=10^4\), compared with the limiting 0.026037611. Direct integration and a separate number-basis diagonalization check the sign, normalization and ground energy. On the first interval, summing 16,384 pairs gave \(\langle e^{-L_I/4}\rangle=1.0014390\). These numerical checks are distinct from the infinite-mode proof. The conclusion addresses an exponential of an integrated, spatially averaged **logarithm**. A time-ordered clock coupled throughout the interval is a different experiment. [Spectral, moment and variance checks](scripts/tensor_york_gowdy_longitudinal_increment.py)
