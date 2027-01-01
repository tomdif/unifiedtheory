# When a local wave equation selects the boundary vacuum

In the harmonic-extension model, the squared modulus of the boundary preparation fixes the variance of each measured mode. Requiring one common spatially local wave equation selects that preparation within a class of independent identical controls. The selection uses the measured phase and readout and leaves the time-dependent mass unspecified. [Finite Hamiltonian and readout](GOWDY_HARMONIC_EXTENSION_VACUUM.md)

**Inverse selection theorem.** Let \(X,Y\) be independent real controls of unit second moment. Suppose \(|X|,|Y|\) have probability densities continuous at zero with finite strictly positive limiting values. Write \(W=|\lambda XY|\) with \(\lambda\ne0\). For \(n=1,2,\ldots\) and \(T>0\), the half-line band supplies the following complex mode up to a constant phase:
\[
 \sigma_n(T)=\frac12\,{\mathbb E}\frac{1}{\sqrt{n^2+W^2/T^2}},
 \qquad
 u_n(T)=\sqrt{\sigma_n(T)}\exp\!\left[-i\int^T\frac{dt}{2\sigma_n(t)}\right].
\]
Assume \(u_n''+[n^2+V(T)]u_n=0\) with the **same** \(V\) for every harmonic and all \(T>0\). Then
\[
 V(T)=\frac{1}{4T^2},\qquad |\lambda|=\frac12,\qquad
 W^2\ \overset{\rm law}{=}\ G_1^2G_2^2/4
\]
for independent standard normal \(G_1,G_2\). If \(X,Y\) are also identically distributed, each has the standard half-normal magnitude. If each signed law is symmetric, both are standard normal. Thus, for a positive real product preparation, even its boundary wavefunction follows after choosing the sign of its normalization.

The locality assumption is a specified second-order, translation-invariant scalar wave equation with canonical Wronskian. It constrains a measurable family of oscillator modes. General finite-range evolution, higher spatial derivatives and coupled fields make different demands. In the scale family displayed above an exact identity for even two different harmonics on an open interval suffices. Finite-accuracy data at selected times have weaker implications. The conclusion fixes probability laws. Additional dynamics would be needed to fix a phase of a complex preparation invisible to the variance or to construct a gravitational clock.

## 1. The intensity and phase force an inverse-square potential

Direct differentiation gives the real frequency excess
\[
 V_n(T)=\frac{1}{4\sigma_n^2}
 -\frac{\sigma_n''}{2\sigma_n}
 +\frac{(\sigma_n')^2}{4\sigma_n^2}-n^2.
\]
The imaginary part vanishes since \(\sigma_n\, d(\arg u_n)/dT=-1/2\). Exact scaling \(\sigma_n(T)=\sigma_1(nT)/n\) implies \(T^2 V_n(T)=h(nT)\) with \(h(T)=T^2 V_1(T)\). Independence of \(n\) gives \(h(rT)=h(T)\) for every positive rational \(r\). Continuity gives \(h=c\).

At fixed \(n\), as \(T\to\infty\),
\[
 \sigma_n(T)=\frac{1}{2n}\left(1-\frac{{\mathbb E}W^2}{2n^2T^2}+o(T^{-2})\right).
\]
The two terms involving derivatives in \(V_n\) are \(O(T^{-4})\) or smaller. To see this with only a finite second moment, write \(a=W^2/T^2,\ k=(n^2+a)^{1/2}\); the differentiated integrands for \(\sigma_n'\) and \(\sigma_n''\) are \(a/(2Tk^3)\) and \(-3n^2a/(2T^2k^5)\), respectively. Thus \(c={\mathbb E}W^2=\lambda^2\).

**Two-harmonic version.** The same limit \(\lim_{z\to\infty}h(z)={\mathbb E}W^2\) holds before imposing locality. If \(V_m=V_n\) at all positive times for \(n>m\), then \(h(rz)=h(z)\), \(r=n/m>1\). Iterating to \(r^jz\to\infty\) proves \(h(z)={\mathbb E}W^2\) everywhere. Equality on an open interval already extends to positive time: \(\sigma_n(T)/T\) is a generalized Stieltjes transform evaluated at \(n^2T^2>0\), analytic there, and the positive variance keeps the frequency formula analytic. This argument requires the microscopic variance formula on the whole half-line. It gives an exact two-mode criterion, without numerical control over continuation from noisy data.

## 2. Two regular zero crossings fix the Bessel order

Let \(f,g\) be the densities of \(|X|,|Y|\). The density of \(W\) obeys
\[
 p_W(w)\sim C\log(1/w),\qquad C=f(0)g(0)/|\lambda|,\qquad w\downarrow0.
\]
Indeed, set \(v=w/|\lambda|\) in the product-density integral \(|\lambda|^{-1}\int f(x)g(v/x)\,dx/x\). On \(v/\epsilon<x<\epsilon\) both factors approach their nonzero values within any prescribed relative tolerance for sufficiently small fixed \(\epsilon\). The two complementary integrals are bounded independently of \(v\): on \(x\ge\epsilon\), bound \(g(v/x)\) near zero and integrate \(f(x)/\epsilon\); on \(x\le v/\epsilon\) interchange the two factors. Only normalization is required of their tails here.

For fixed \(n\) this gives
\[
 \sigma_n(T)=\frac T2\int_0^\infty\frac{p_W(w)}{\sqrt{(nT)^2+w^2}}\,dw
 \sim\frac C4\,T\log^2(1/T).
\]
For example, split the integral at \(nT\) and a fixed small \(\epsilon\). The lower part is \(O(\log(1/T))\) before the outer factor \(T/2\); the upper part is bounded. On the middle interval replacing the denominator by \(w\) incurs \(O(\log(1/T))\). Integrating \(\log(1/w)/w\) gives the leading coefficient. Continuity at zero yields an \(o(\log^2(1/T))\) error without imposing a rate of approach.

The indicial exponents of \(u''+(n^2+c/T^2)u=0\) at zero are \(1/2\pm\nu\), \(\nu=\sqrt{1/4-c}\). The real and imaginary parts of \(u\) are independent because the Wronskian is nonzero. For \(0\le c<1/4\) the coefficient of the more singular real mode cannot vanish in both, so \(\sigma_n(T)\) grows relative to \(T\) as a positive constant times \(T^{-2\nu}\). For \(c>1/4\), the two exponents have real part \(1/2\) and \(\sigma_n/T\) is bounded. Only the repeated exponent at \(c=1/4\) permits the measured squared logarithm. Consequently \(c=1/4\), and the large-\(T\) identity fixes \(|\lambda|=1/2\). [Bessel limiting forms](https://dlmf.nist.gov/10.7)

## 3. The product distribution and the individual controls

At the selected coefficient the two real solutions are \(\sqrt T\,J_0(nT)\) and \(\sqrt T\,Y_0(nT)\). The squared norm is \(T\) times a real quadratic form in these two Bessel functions. Its large-\(T\) limit is \(1/(2n)\). The oscillatory leading asymptotics then require equal diagonal entries and zero cross entry, giving
\[
 \sigma_n(T)=\frac{\pi T}{4}[J_0(nT)^2+Y_0(nT)^2].
\]
For two independent standard normals, \(|G_1G_2|/2\) has density \(4K_0(2w)/\pi\). Substitution \(w=nT\sinh t\) and Nicholson's integral give exactly the displayed variance. [Large-argument expansions](https://dlmf.nist.gov/10.17) · [Nicholson's integral, Eq. 10.9.30](https://dlmf.nist.gov/10.9#E30)

Knowledge of \(\sigma_1(T)\) for every \(T>0\) determines the probability law of \(W^2\). Indeed \(2\sigma_1(T)/T={\mathbb E}(T^2+W^2)^{-1/2}\) and
\[
(x+w)^{-1/2}=\frac1{\sqrt\pi}\int_0^\infty t^{-1/2}e^{-tx}e^{-tw}\,dt .
\]
Uniqueness of the Laplace transform first determines \(t^{-1/2}{\mathbb E}\exp(-t W^2)\) almost everywhere, then by continuity at every \(t>0\). A second application determines the probability measure of \(W^2\). This step rules out alternate product laws sharing only a few moments.

If the factors are independent and identically distributed, nonnegativity and the now known product moments give
\[
 ({\mathbb E}|X|^{2k})^2
 ={\mathbb E}(2W)^{2k}=[(2k-1)!!]^2 .
\]
The distribution of \(X^2\) follows from these moments: its moment generating series converges for \(0<t<1/2\) and sums to \((1-2t)^{-1/2}\) by monotone convergence. This is the unique chi-square law with one degree of freedom. A symmetric signed law therefore gives a standard Gaussian control. Without interchange and independence of the two factors only their product law has been identified.

## 4. Boundaries of the selection

A regular non-Gaussian preparation can pass the leading clock tests and fail spatial locality. For symmetric uniform controls on \([-\sqrt3,\sqrt3]\) and \(\lambda=1/2\), \(p_W(w)=b^{-1}\log(b/w)\) on \(0<w<b=3/2\). This preparation has the required squared-logarithmic early-time behavior and \({\mathbb E}W^2=1/4\). Direct differentiation nevertheless gives \(V_4(1)-V_9(1)=0.0115563243\). The first harmonic-dependent correction is \(27/(100n^2T^4)\), obtained by expanding the measured variance with \({\mathbb E}W^4=81/400\).

An exact family shows how singular boundary preparations change the selected local mass. Take independent gamma random variables \(U,V\) of unit scale and shapes \(\alpha,\beta>0\) with \(\alpha+\beta=1\), and put \(W=\sqrt{UV}\), \(c=\alpha\beta\). This can equally be realized with unit-variance signed controls \(|X|=\sqrt{U/\alpha},\ |Y|=\sqrt{V/\beta},\ |\lambda|=\sqrt{\alpha\beta}\). When the shapes differ, one magnitude density vanishes at zero and the other diverges there.

For \(F(s)={\mathbb E}(1+sUV)^{-1/2}\), \(D=s\partial_s\), the identity \(D(1+sUV)^{-1/2}=-sUV(D+1/2)(1+sUV)^{-1/2}\) and one gamma integration by parts in each variable give
\[
 [D+s(D+\alpha)(D+\beta)(D+\tfrac12)] F=0 .
\]
The boundary terms vanish for positive shapes, and all differentiated expectations converge by the gamma tails. Substituting \(s=(nT)^{-2}\) transforms this into \(\sigma_n'''+4(n^2+c/T^2)\sigma_n'-4c\sigma_n/T^3=0\) for \(\sigma_n=F/(2n)\). Its first integral \(2\sigma_n\sigma_n''-(\sigma_n')^2+4(n^2+c/T^2)\sigma_n^2\) equals one by the large-\(T\) limit. The measured modes thus have a common local potential \(c/T^2\) for every \(0<c\le1/4\). At equal shapes both controls are half-normal in magnitude. A separate integration of their product density \(4K_{\alpha-\beta}(2w)/[\Gamma(\alpha)\Gamma(\beta)]\) checks \(c=3/16,\ 2/9,\ 99/400\) across three different times and harmonics. [Reproduce the inverse-selection checks](scripts/tensor_gowdy_harmonic_extension.py)
