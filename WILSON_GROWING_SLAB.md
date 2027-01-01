# A necessary growth rate for the thickness of Wilson trials

24 December 2026 AST · Proof for review · [Fixed-slab proof](WILSON_FIXED_SLAB_TRIALS.md) · [Averaged score](WILSON_FIXED_SLAB_READINGS.md) · [Hilbert space checks](UnifiedTheory/Audit/WilsonFixedSlab.lean)

## 1. Statement

Let $H$ be the full sum of single-link heat baths, written as a nonnegative generator. Use the geometry and notation of [the first proof](WILSON_FIXED_SLAB_TRIALS.md#1-the-obstruction). Take $b$ in a compact subinterval of $(0,\infty)$ and $V=(4L)^3$. The following holds uniformly for the indicated choices of centered reading $Z$ and scale $A$.

* $Z=X$ is the original score, $A=b$ and $0\le g\le b$.
* $Z=\widehat X$ is the score after averaging the two sets of temporal seam links, $A=bg^3$, $0<g\le\min(b,1/40000)$. Use either of the two generators in [the averaged calculation](WILSON_FIXED_SLAB_READINGS.md#1-result).

For any fixed $\delta\in(0,1)$ and $\alpha>0$, for all sufficiently large $V$,
$$
  w\le(1-\delta)\frac{\log\log V}{\log\log\log V}
  \quad\Longrightarrow\quad
  \inf_{f\in\mathscr S_w}\|H f-Z\|^2\ \ge\ A^2 V^{1-\alpha}.                \tag{1}
$$
In particular a polynomial saving compared with the spatial volume in the squared residual requires at least $(1-o(1))\log\log V/\log\log\log V$ layers. The estimate is asymptotic, with no claim that this scale is sufficient. It applies to the heat-bath trials in the [full Poisson formula](WILSON_SEAM_POISSON.md#2-proof-and-exact-variational-identity) by increasing the allowed width by one. All components of the trial, even fully nonlocal spatial functions, may vary with the box. Trials that update only an interior region while depending on its exterior satisfy a different support condition.

## 2. Quantifying transmission

All constants $C,c>0$ below may change and are uniform on the stated coupling ranges. The proof uses bounds uniform in the number of layers. In [the one-link calculation](WILSON_FIXED_SLAB_TRIALS.md#3-transmission-to-an-outward-link) we have, for any $n\ge1$ and $f$ omitting $j$,
$$
 \|\Pi_{i,n}T_i f\|
 \le \exp(C n\log(n+2))\,\|Q_j E_i f\|
                    + C e^{-cn}\|T_i f\|.                            \tag{2}
$$
Here $P_i$ denotes averaging in Haar, $T_i=I-P_i$ and $\Pi_{i,n}$ keeps harmonics of degrees 1 to $n$. We give the estimate in Haar coordinates at a fixed exterior. All equivalence constants are bounded on this pair.

Write $u=T_i f$ and let $a(x)$ be the positive one-spin input weight independent of the outward spin $y$. Normalize it by a constant as convenient. In the original law $a(x)=e^{v\cdot x}$. In the marginal law this may also contain the exponential spin integral from the boundary. In both cases $a$ has the form
$$
     a(x)=\int e^{v\cdot x}\,d\omega(v)
$$
with a probability $\omega$ supported in a fixed ball. This follows by including the interactions independent of $x$ in the normalized mixing law. In particular $a,a^{-1}$ are bounded. Put $c_0=P_j K u$ for the normalized conditional transform of the first proof and set $q=a(u-c_0)$. Then
$$
 \|q\|\le C\|u\|,\qquad
 \left\|\int e^{b x^\top O y}q(x)\,d\sigma(x)\right\|_{L^2_y}
                                  \le C\|Q_j E_i f\|_{L^2_{x,y}}.
$$
The second estimate follows by restoring the bounded normalizer of $K$ after subtracting $c_0$ and using $T_j E_i f=T_j Q_j E_i f$. The rotation of the output preserves each harmonic degree. On degree $k$ the positive exponential convolution has singular value $2 I_{k+1}(b)/b$ by the [spherical expansion](WILSON_WEAK_SEAM.md#simple-cycles). The leading term of the positive series gives the lower bound $(b_-/2)^k/(k+1)!$. Thus the projection of $q$ onto degrees 0 through $2n$ is bounded by $\exp(C n\log(n+2))$ times the output norm.

For use here and below, the reciprocal of any such $a$ admits a polynomial approximation on the sphere of degree $n$ with uniform error $C e^{-cn}$. One elementary proof first approximates $1/a$ by the geometric expansion about a fixed upper bound for $a$. Through order $m$ the error is $C e^{-cm}$ because $a$ is bounded below, and the sum of absolute coefficients in powers of $a$ is at most $C^{m+1}$. Each power through $m$ is a mixture of exponentials with exponents of magnitude at most $Cm$. The Taylor polynomial of degree $\lceil K m\rceil$ has error at most $e^{Cm}(Cm)^{\lceil Km\rceil+1}/(\lceil Km\rceil+1)!$. Taking a sufficiently large fixed $K$ absorbs the coefficient sum, and replacing $m$ by $\lfloor n/(K+1)\rfloor$ proves the assertion. The same proof handles bounded signed mixtures with uniformly bounded total variation in the numerator of a ratio. Fixed products of such functions have the same property by dividing the available degree between factors.

Test $u$ against a unit $L^2$ polynomial $\phi$ of degrees 1 to $n$. The pairing equals $\langle q,\phi/a\rangle$. Approximate $1/a$ to degree $n$ as above. The product with $\phi$ has degree at most $2n$ and bounded $L^2$ norm, with error bounded in $L^2$ by $C e^{-cn}$. Taking the supremum proves (2).

The same exponential approximation rate holds for all normalized test families used in the high-degree argument of [§5 there](WILSON_FIXED_SLAB_TRIALS.md#what-high-degrees-can-contribute).

* The one- and two-coordinate densities, with other variables fixed, are bounded mixtures of the above type in the first coordinate. Normalization, or averaging another coordinate against a test of unit Haar $L^2$ norm, gives bounded ratios as above by Cauchy. This covers the factor $E_k r_{ik}$ in (13) there, even in the marginal model.
* The original one-link dependence of $Q_i X/b$ is affine. For $Q_i\widehat X/(bg^3)$ the deletion expansion in [§2 of the averaged calculation](WILSON_FIXED_SLAB_READINGS.md#2-a-local-analytic-expansion-with-a-volume-independent-error) has coefficients polynomial in the link, of degree at most the original series order. Terms through order three before differentiation are independent of the link. The remaining tail beyond order $n\ge4$ after normalization and differentiation is at most $C e^{-cn}$, uniformly down to $g=0$ by $13g\le13/40000$. Subtraction of a conditional mean in this coordinate preserves this rate.

## 3. One simultaneous step

As in (6) of the fixed-slab proof normalize to
$$
      \mathcal D(f)+\|X'\|^2=1,\quad X'=a Z,\qquad r=\|Hf-X'\|\le1 .
$$
Then $|a|A\le C/\sqrt V$ and $\mathcal D(X')\le C$. Use all four inward fronts at once. Let $p\in(0,1]$ dominate $r$ and the sum of the squared norms $\|u_j\|^2$, $u_j=Q_j f$, on all layers already treated. At the first step the exterior residuals are zero. Write $I$ for the new spatial links and $J$ for their outward translates. For the range in (1) there is ample separation between the two slabs. The map from $J$ to $I$ is injective, even at the central two slices. No link of $J$ occurs in the reading.

For any integer $n\ge1$, after adding the current spatial and associated inward temporal links, the new total, including $r$ and the old total, is bounded by
$$
             C\left[\exp(C n\log(n+2))p^{1/8}+e^{-cn}\right].          \tag{3}
$$
Here are the details of the powers. The numbered estimates in this paragraph refer to the fixed-slab proof.

1. The global estimates (7) cost $O(1)$. In (8) the error costs $O(r)$ and all other omitted terms cost $O(\sqrt p)$. Thus the remote sum on $J$ is $O(\sqrt p)$.
2. The sum of the inward terms (9) paired with $Hf$ costs $O(r)$. Neighboring terms other than the inward partner cost $O(\sqrt p)$. The remote terms cost $O(p^{1/4})$ by Cauchy on (8). Hence (10) is $O(p^{1/4})$ in squared norm. Passing to $P_j f$ costs $O(p)$ in squared norm.
3. By (2), the square root of the sum in (11) through degree $n$ is at most the right side of (3). The uniform projection and density bounds allow the replacement back from $P_j f$ to $f$.
4. For an approximant of uniform error $C e^{-cn}$ the polynomial itself is uniformly bounded. Thus after summing by Cauchy, each of the three uses of (11) through (14) costs at most the right side of (3), for the root summed against the reading or the neighboring pairs. In the marginal law include pairs up to spatial range $n$, increasing the multiplicity by at most $C(1+n)^3$. The remaining negative contribution is at most $C e^{-cn}$ by the exponential row bound in [§4](WILSON_FIXED_SLAB_READINGS.md#4-removing-the-temporal-seam-links-from-the-generator). The polynomial factors can be absorbed by changing $C,c$.
5. The spatial energy on $I$ is thus bounded by (3). The Haar star comparison costs only a fixed multiple of the previous and current energies. This proves (3) including the temporal links. No step pays a factor proportional to the number of previously treated layers.

## 4. Iteration

For $z=\log(1/p)$ sufficiently large take $n=\lfloor\epsilon z/\log(2+z)\rfloor$ with sufficiently small fixed $\epsilon>0$. The first term in (3) is at most $Ce^{-z/16}$. The next bound for $p$ may therefore be chosen as $e^{-z'}$ with
$$
                          z'=\frac{c z}{\log(2+z)},\qquad 0<c<1 .
$$
If (1) failed along some sequence, average the trials over gauges and normalize. Equation (3) of the fixed-slab proof or (4) of the averaged calculation gives $r\le C V^{-\alpha/2}$. Start from $z_0=(\alpha/4)\log V$. While the iteration is valid,
$$
 \log z_k\ge\log z_0-k\big[\log\log(2+z_0)-\log c\big].
$$
For $k\le w+1$ the right side tends to infinity by (1), so every step is valid. Now $\mathcal D(f)\to0$ and $r\to0$ together, contradicting normalization by [the last energy identity](WILSON_FIXED_SLAB_TRIALS.md#6-consequence). This proves the claim.

