# The unregistered coherent clock has only the vacuum in its form domain

Use the fixed-corner, single-harmonic continuum radial modes of [the sharp focusing calculation](NULL_CLOCK_SHARP_FOCUSING.md). Keep all modes of the original interval and the nonlinear, modewise directed probe without any additional measurement of occupation bands. Its integrated exponential clock has form domain exactly \(\mathbb C\Omega\). Positive partial readings and a vacuum with zero excitation focusing do not on their own give a nonvacuum state with finite clock. The obstruction already appears in the integrated second moment. This conclusion concerns this modified detector in the frozen linearized model. [Original obstruction and scope](https://github.com/vixhal-baraiya/null-clock-obstruction/blob/58befb71e99947f95b0adb8938354acfbcadc151/PROOF.md)

## Definitions

Let \(u=t^2/2\in[a,b]\), \(0<a<b<\infty\), \(z=u-a\), \(L=b-a\), \(V=1/(2u)\). In the full-interval normal-mode vacuum set
\[
 T\psi(u)=\tfrac12\sum_{n\ge1}
  [f_n(u)a_nF(N_n)+\bar f_n(u)a_n^\dagger F(N_n)]\psi,\qquad
 F(j)=\sqrt{j/(j+1/2)} .
\]
On the finite-particle, finite-mode span \(\mathcal D\) this sum is finite. The endpoint Gram relations are
\(\int \bar f_n f_m=2E_n\delta_{nm},\ \int f_nf_m=0\),
where \(E_n=\hbar k_n/(2\kappa)\asymp n\). The partial quadratic \(Q_w=\bar T_w^*\bar T_w\) is defined by closing the norm of \(T_w=1_{[a,w]}T\) from \(\mathcal D\). The closure is justified below. A clock with positive radial weight equivalent to \(du\) on compact interior intervals and an angular set of positive measure with coupling \(\lambda\ge\lambda_0>0\) has quadratic form obtained by integrating \(\|e^{\lambda Q_w/2}\psi\|^2\). The assertion also holds with constant positive \(\lambda\).

## Finite clock implies zero partial focusing

Suppose \(\psi\) has finite clock expectation. On every closed subinterval \(K\subset(a,b)\),
\[
 \int_K\|Q_w\psi\|^2dw<\infty
\]
because \(x^2\le C_{\lambda_0}e^{\lambda_0x}\) for \(x\ge0\). In particular \(\psi\in D(Q_w)\) almost everywhere. Closure under restriction gives one vector-valued field \(h(u)\) with \(h|_{[a,w]}=\bar T_w\psi\) for all \(w<b\). Indeed a graph approximant for a larger interval restricts to a graph approximant on every smaller one, and intervals on which \(\psi\in D(Q_w)\) approach \(b\).

Fix an arbitrary finite Fock number configuration \(m\). For \(n\) outside its occupied set put \(s_n=|m+1_n\rangle\). These test states are orthonormal. Define
\[
 t_n(w)=\int_a^w\langle T s_n(u),h(u)\rangle\,du .
\]
Almost everywhere \(t_n(w)=\langle s_n,Q_w\psi\rangle\), so \(\sum_n\|t_n\|_{L^2(K)}^2<\infty\). The contribution to \(t'_n\) in the output configuration \(m\) is
\[
 \tfrac12F(1)\bar f_n(u)\,h_m(u),\qquad h_m=\langle m,h\rangle .
\]
The only other term involving \(f_n\) has output \(m+2_n\), with coefficient proportional to \(f_n h_{m+2_n}\). Its \(L^1(K)\) norm is \(o(\sqrt n)\) because \(\sup|f_n|\le C\sqrt n\) and \(\sum_n\|h_{m+2_n}\|_{L^2(K)}^2<\infty\). All other terms use just the finitely many occupied modes of \(m\); their total \(L^1(K)\) norm is bounded independently of \(n\).

For any \(\varphi\in C_c^\infty(\operatorname{int}K)\), integrate \(t'_n\) against \(e^{-2\pi inz/L}\varphi(u)\). The uniform mode asymptotic \(f_n=C\sqrt n\,e^{-2\pi inz/L}+O(n^{-1/2})\), \(C>0\), gives
\[
 \int_K e^{-2\pi inz/L}\varphi\,t'_n
 =\tfrac12 F(1) C\sqrt n\int_K\varphi h_m+o(\sqrt n).
\]
By integration by parts the left has magnitude at most \(C_\varphi n\|t_n\|_{L^2(K)}\). A nonzero test integral would give \(\|t_n\|^2\ge c/n\) for every sufficiently large \(n\), contradicting the previous square summability. Thus \(h_m=0\) almost everywhere. Countably many Fock number configurations suffice, so \(h=0\). This step handles arbitrary superpositions and unbounded particle-number support.

## Closures and the joint kernel

Tests must approximate across the radial endpoint in the correct adjoint norm. The compact-interval proof above alone shows darkness to all partial readings. The following argument identifies their common kernel.

For smooth scalar \(g\), write
\[
 W(g)^2=\sum_n\left(\left|\int g f_n\right|^2+
                         \left|\int g\,\bar f_n\right|^2\right).
\]
If a smooth test is supported in \([a,w)\) and \(g(a)=\int_a^w Vg\), then \(W(g)<\infty\). Such tests are dense in \(L^2([a,w])\): adjust the trace of a smooth test compact in \((a,w)\) by adding a function of value one at \(a\) and arbitrarily small \(L^2\) norm, then solve the single linear constraint exactly. For any finite Fock vector \(\xi\), \(g\xi\) lies in the adjoint domain of \(T_w\). Indeed the high-mode terms of its adjoint only create in previously empty modes, giving orthogonal components bounded in norm by a constant times \(W(g)\); the finitely many remaining terms are bounded the same way. For complex functions the conjugate test obeys the same real-coefficient compatibility. These tests prove closability of \(T_w\) on the original Fock space.

Here is an adjoint approximation for each global \(g=f_j,\bar f_j\). These functions obey
\[
 g(a)-g(b)=\int_a^b Vg .
\]
For \(g=Dx_j\), integrate \(g'+Vg=-2ik_j x'_j\) and use \(x_j(a)=x_j(b)=0\); conjugation gives the other case. If a smooth function \(d\) obeys the same compatibility condition and \(\delta=d(b)-d(a)\), putting \(p=d-\delta z/L\) gives the estimate
\[
 W(d)\le C\big(\|p\|_{H^{1/2}_{\rm per}}+|\delta|+\|d\|_2\big).
\]
To verify it, use the [refined normal-mode estimate](NULL_CLOCK_SHARP_FOCUSING.md). The leading Fourier coefficients of \(C\sqrt n\,d\) on the ramp \(\delta z/L\) cancel the term \(i\sqrt{\hbar/(4\kappa\pi n)}\int Vd\). The Fourier transform of \(p\) uses its periodic \(H^{1/2}\) norm. For the oscillatory lower-order terms the functions \(\eta_n(u)e^{-2\pi inz/L}/\sqrt n\) have a bounded \(L^2\) analysis operator. Their Gram entries are bounded by \(C/(\sqrt{nm}(1+|n-m|))\) by the uniform \(C^1\) bound and one integration by parts, whose row sums are uniformly bounded. The \(O(n^{-3/2})\) remainders are square summable. This also proves the earlier claim \(W(g)<\infty\) for the compactly supported admissible tests.

Use smooth periodic cutoffs \(\rho_J\) equal to one near the seam \(a\sim b\), bounded by one, tending pointwise to zero off the seam and tending to zero in periodic \(H^{1/2}\). An explicit construction starts with
\[
 p_J=H_J^{-1}\sum_{k=1}^J\cos(2\pi kz/L)/k,\qquad H_J=\sum_{k=1}^J1/k.
\]
It has value one at the seam and periodic \(H^{1/2}\) norm \(O(H_J^{-1/2})\). Compose it with a smooth Lipschitz scalar function equal to zero near zero and one near one. The fractional difference-quotient norm gives the same decay for \(\rho_J\).

Choose a smooth periodic \(\gamma\) agreeing with \(g\) near \(b\) and a smooth \(j\) vanishing near \(b\) with \(j(a)-\int Vj=1\). Set \(\delta_J=\int V\gamma\rho_J\) and \(g_J=g-\gamma\rho_J-\delta_Jj\). Then \(g_J=0\) near \(b\) and \(g_J(a)=\int Vg_J\). Moreover \(W(g_J-g)\to0\) by the preceding estimate: the periodic \(H^{1/2}\) norm of \(\gamma\rho_J\) tends to zero, the bounded periodic ramp correction to \(j\) has coefficient \(\delta_J\to0\), and the \(L^2\) norm tends to zero.

If \(h=0\) on every partial interval, testing with \(g_J\xi\) for an arbitrary finite Fock number state \(\xi\) gives \(\langle T^*(g_J\xi),\psi\rangle=0\). The adjoints converge in Fock norm to \(T^*(g\xi)\) by the \(W\) estimate. For \(g=f_j,\bar f_j\), the exact endpoint Gram identities isolate the two mode transitions. Consequently every weak component of \(a_j^\dagger F(N_j)\psi\) vanishes. In number coordinates this forces all coefficients of \(\psi\) with \(m_j\ge1\) to vanish. This holds for every \(j\), proving \(\psi\in\mathbb C\Omega\). Conversely \(\Omega\) belongs to every partial kernel and has exactly the finite empty-cone clock reading. The closure of the clock form domain is therefore one dimensional; in the usual generalized-operator convention the diamond projector has rank one when the cap includes that vacuum reading, and zero below it.

## Direct one-particle test

For input \(|1_\ell\rangle\), the transition to \(|1_n\rangle,\ n\ne\ell\), under the partial form is exactly \(\frac16\int_a^w\bar f_n f_\ell\). For fixed \(a<w<b\), integration by parts in the mode expansion gives
\[
 \lim_{N\to\infty}\frac1{\log N}
   \sum_{\substack{n\le N\\n\ne\ell}}|\langle1_n,Q_w1_\ell\rangle_{\rm form}|^2
 =\frac{\hbar}{144\kappa\pi}
 \left(|f_\ell(w)|^2+\left|f_\ell(a)-\int_a^w Vf_\ell\right|^2\right)>0 .
\]
The oscillating cross terms divided by \(\log N\) vanish for every interior cut. Since \(y_\ell\) and \(y'_\ell\) cannot vanish together and \(k_\ell>0\), \(f_\ell(w)\ne0\). Already the one-particle output sector makes the second moment infinite while the first moment is finite. The [finite band check](scripts/tensor_null_clock_coherent_domain.py) uses a Lagrange boundary identity and independent quadrature. For \(\hbar=\kappa=1,\epsilon=.1,\ell=1\), the midpoint coefficient on modes \(512,\ldots,1023\) is \(0.0588672\), approaching \(0.0587149\).
