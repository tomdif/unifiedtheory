# The cube-root Wilson limit and the next scalar scale

29 December 2026 · Proof for review · [Wider comparison](WILSON_EXTENDED_PRICE_WINDOW.md) · [Bulk estimates](WILSON_WIDE_CROSSING.md) · [Scalar argument](WILSON_POINT_MASS_PROFILE.md)

## 1. A previously undetermined mass measure

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson specification and let $S=\lfloor b^{3/8}\rfloor$. For the symmetric scalar $A_b$ of [the point limit](WILSON_POINT_MASS_PROFILE.md#1-a-nontrivial-point-limit) in any periodic Gibbs state on the infinite lattice, the invariant-mass measure at $D\asymp b^{1/3}$ is now fixed by the [wider separated calculation](WILSON_EXTENDED_PRICE_WINDOW.md#4-the-whole-lattice-and-the-limit). More generally at every $1\ll D\ll S$, with mark $D^4 A_b$ and coordinates $(E,p)=(D\lambda,Dq)$, its positive limit has
$$
  \boxed{\displaystyle
     d\nu=\frac{3m^5\,dm}{512\pi^5}\frac{d^3p}{E},\qquad
     m=\sqrt{E^2-|p|^2},\qquad
          C(t,x)=\frac9{\pi^4(t^2+|x|^2)^4}.}                       \tag{1}
$$
Here $\lambda$ is the positive finite lattice energy and $q$ the principal spatial momentum. The two-point limit uses distinct points. In particular the infimum in these units is zero, with no massless pole. The result concerns ultraviolet units. It places no zero at a fixed physical mass or energy.

Indeed the point correlation limit at every distinct pair follows from [the wider product estimate (1)](WILSON_EXTENDED_PRICE_WINDOW.md#1-estimate) and the continuum curl matrix as in [the earlier argument](WILSON_POINT_MASS_PROFILE.md#2-the-scalar-hypotheses-at-this-scale). The finite choices of averaging offsets all have the same limit. The invariant covariance after scaling is $O((D/S)^8)$ by the first link's prediction bound as transferred to the bulk in [the bulk argument](WILSON_WIDE_CROSSING.md). At positive time the limits give uniform bounds on mass and energy tails after any fixed positive tilt by taking the shorter time as well. The joint cone controls momenta in the infinite-lattice theory. Laplace and Fourier uniqueness give the limit (1) by [the explicit inversion](WILSON_NEUTRAL_SPECTRAL_WINDOW.md#3-checking-the-inversion), or by [the scalar representation and one-dimensional inversion](WILSON_SCALAR_MASS_INVERSION.md#1-inversion-at-a-finite-energy). Every subsequence has the same limit.

## 2. The two simpler scalar and orientation readings

For either the single spatial face or the centered time-even scalar of [the slice and slab construction](WILSON_NEUTRAL_SPECTRAL_WINDOW.md#1-slice-and-slab-observables), the same change of scale extends **all** of (3)–(6) there to this new $S$. This also works in the time-stationary limit with finite even spatial periods at least $C_* S\log(2b)$, taking the infinite time length first. In that case the argument giving tightness of momentum is the spatial translation average in [§2 there](WILSON_NEUTRAL_SPECTRAL_WINDOW.md#2-the-measured-limit). The periodic estimates are uniform as the even time period tends to infinity. The estimates require only the two-point functions of these actual readings. They do not identify arbitrary finite-volume low-energy levels.

With $s=E^2-|p|^2,\ z=p_1^2+p_2^2$, the positive limits for $1\ll D\ll S$ relative to $dE\,d^3p$ are
$$
 \rho_{\rm sc}=\frac{3s^2}{512\pi^5}\mathbf1_{E>|p|},\qquad
 \rho_{12}=\frac{s^2+sz+z^2}{2560\pi^5}\mathbf1_{E>|p|}.
$$
Indeed (2) of the wider estimate gives the same two limiting transforms. The one-sided energy bound in these units before scaling is $C(\epsilon+S^{-1})^8$ for $0\le\epsilon\le1$, by taking a time lag of order $(\epsilon+S^{-1})^{-1}$ with small constant. For $\epsilon\downarrow0$, $\epsilon S\to\infty$ the integrated lattice energy measure satisfies
$$
      \nu_A(0<\lambda\le\epsilon)
             =\left(\frac{c_A}{8!}+o(1)\right)\epsilon^8,\qquad
      c_{\rm sc}=9/\pi^4,\qquad c_{12}=3/(2\pi^4).
$$
This follows from convergence after positive tilt, taking $D=1/\epsilon$ and using the null boundary and absence of a zero-energy atom in the limiting measure. As a consequence the positive energy infimum in these channels in lattice units is $O(b^{-3/8})$. Otherwise choose a subsequence with $S$ times the infimum tending to infinity and an energy $\epsilon$ strictly below that infimum but with $\epsilon S\to\infty$ and $\epsilon\downarrow0$, contradicting the asymptotic.

## 3. At $D$ comparable to the new endpoint

Take again the vertex-symmetric scalar on the whole lattice with $D/S\to d\in(0,\infty)$. Every subsequence has a further limit. After removing the invariant constant all such limits have the scalar form $d\zeta(m)d^3p/E$ and
$$
 \begin{aligned}
       C_+(r)&=\frac9{\pi^4r^8}+O(d^2 r^{-6})\qquad(r\downarrow0),\\
       0<C_+(r)&\le C(r^{-8}+d^6 r^{-2}),\\
       \zeta([0,M])&\sim M^6/(1024\pi^5)\qquad(M\to\infty).
 \end{aligned}                                                       \tag{2}
$$
In the first line use $m_{\rm sep}/S\to rd$ at a fixed short physical separation along the axis and the relative error of [the new pair comparison](WILSON_EXTENDED_PRICE_WINDOW.md#1-estimate). The $B^{-1/8}$ term disappears in this limit and the invariant subtraction $O(d^8)$ is absorbed. The upper bound on the second line is [the bulk bound](WILSON_WIDE_CROSSING.md#2-long-distances). These give the hypotheses of [the pointwise scalar theorem](WILSON_SCALAR_CLOCK_RIGIDITY.md#1-result). Nontriviality follows from the first line. The [high-mass argument](WILSON_POINT_MASS_PROFILE.md#3-the-high-mass-law) applies unchanged, yielding the third line. In particular the support of $\zeta$ at the **new** endpoint is not determined by this proof. The examples in [the earlier scope check](WILSON_POINT_MASS_PROFILE.md#4-what-the-unknown-low-masses-can-still-do) remain consistent with the two bounds on $C_+$ here.

The [distance selection argument](WILSON_SCALAR_ENVELOPE.md#1-selection-and-conclusion) also applies with $S=\lfloor b^{3/8}\rfloor$, since it needs only the positive response at a small fixed multiple of $S$ and the upper bound at all distances. In particular its lower bound on the selected scale improves by this replacement.

