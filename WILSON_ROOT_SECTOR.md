# Carrying a vacuum estimate back through a sector of large opening

24 December 2026 AST · Conditional proof for review · [Root band](WILSON_ROOT_BAND.md) · [Moment comparison](WILSON_ROOT_MOMENTS.md) · [Real tail](WILSON_VACUUM_TAIL.md)

## 1. Normalization and conclusion

Use the real spectra and determinant of §1 of the [root band proof](WILSON_ROOT_BAND.md), including all its sign and multiplicity hypotheses. Let $H$ be the planar leading exponent, convex, nonnegative and nonincreasing. The real domain includes $[-A,10T]$ in its interior. Assume
$$
 \gamma\ge1\ \text{on }[0,10T],\qquad H(0)=\epsilon,\qquad
 H\le e^{-T/4}\ \text{on }[T,2T],\qquad
                    M=1+H(-A)/A.                                    \tag{1}
$$
We may choose a sufficiently small fixed $\epsilon\in(0,e^{-100}]$ as a function of the desired opening. The [vacuum-tail estimate](WILSON_VACUUM_TAIL.md) with its original threshold implies $H(x)\le C e^{-cx}$ for $0\le x\le T$.

For any fixed $p\in(1/2,1)$ there are $c_p,C_p>0$ with the following property. Take $S$ large with
$$
          128 S\le\min(A/2,T),\qquad M S^3/A^2\le c_p .
$$
Then for $0<x\le S/4$,
$$
 \boxed{\displaystyle
        H(x)\le C_p(1+MS)\exp[-c_p S^{1-p}x^p].}                     \tag{2}
$$
Thus a range of length $S$ can force smallness even at lengths just above $S^{-(1-p)/p}$ when $M$ grows polynomially in $S$. The earlier right-half-plane tail alone did not give that conclusion.

## 2. A bounded continuation through angles larger than a right angle

Put $b=128 S$, $\theta=\pi/(2p)$ and $a=-A$. Use $W$ from (4) of [the root band proof](WILSON_ROOT_BAND.md), with parameters $u,\zeta,\ell,m,\tau,\rho$ there. In the upper half-strip $a<\Re z<b$ every transformed reciprocal root has nonnegative imaginary part. On $0\le x\le4S$ the top and remaining real values obey
$$
       |W_{\rm top}|\le 2\epsilon+C M S^3/A^2+o(1),
       \qquad W_{\rm other}\ge1/3 .                                 \tag{3}
$$
Here the error tends to zero as the auxiliary clock and offset $\tau,\rho\downarrow0$ for the individual table. For the first estimate use the real formula (5) there with $D(x)=u(b-x)\cot(u(b-x))$ and $1-D=O(b^2/A^2)$. The second follows from that formula at $H-1$, monotonicity in the level at fixed $\tau$, and smallness of $M S^3/A^2$. This includes the auxiliary zero reciprocal root. Increasing the lower bound on $S$ or decreasing $c_p$ ensures $b/A$ is small.

In the upper half-disc of radius $8S$ centered at zero, the harmonic measure of $[0,4S]$ at $0<|z|<S$, $0<\arg z\le\theta$, is bounded below by a positive number depending only on $p$. Indeed use the bottom kernel in §5 of the root band proof on $[0,2|z|]$. There the reflected fraction is less than half the first term. For $\arg z\le\pi/3$ the projection lies well inside this smaller interval and integration gives a numerical lower bound. For the other angles $\Im z\ge c(p)|z|$ and the integral again suffices.

Choose a small fixed $h$ so that $C_1\sqrt h$ in that proof is smaller than this harmonic measure lower bound. Choose $\epsilon,c_p$ and then $\tau,\rho$ so that (3) gives $|W_{\rm top}|\le h$. The Poisson test in §4 there excludes $|W|=\sqrt h$ throughout this sector. Moreover $|u\zeta|\ge c/b$ on $|z|\le S$ and $W(z,0)$ stays outside the circle for small $\tau$. Exactly one transformed reciprocal root lies inside, with multiplicity one, by continuation from the positive interval. As in §5 there the local root multisets give a single holomorphic function $W_*(z)$, also across the positive interval. Conjugation supplies the lower half. This constructs the branch on
$$
                      0<|z|<S,\qquad |\arg z|<\theta .
$$

It is useful here to recover a holomorphic exponent on this entire sector. Write
$$
       v(z)=\frac{\tau}{2u\zeta(z)}
                           \big(m+W_*(z)/b\big),\qquad
       H_*(z)=\ell(z)+\rho-\frac2{\tau}\operatorname{arctanh}v(z).
$$
Take $\tau$ sufficiently small that $|v|\le C\tau(1+Mb)\le1/2$ everywhere. By the definition of $W$ and the real inverse of $\tanh$, $H_*=H$ on $(0,S)$. We have $|H_*|\le C(1+MS)$ by the convergent power series. Only a single small clock for each table is needed.

## 3. Harmonic measure of a distant interval

Slit this sector on $[S/2,3S/4]$. The map $w=(z/S)^p$ gives the right half of the unit disc slit along $[2^{-p},(3/4)^p]$. The harmonic measure of this slit at real $w\in(0,4^{-p}]$ is at least $c(p) w$. For example the measure is positive inside, vanishes on the straight boundary near zero, and has strictly positive inward derivative there by the boundary point lemma. Compactness away from zero gives the rest of the bound. Isolated endpoints do not affect the estimate for bounded subharmonic functions.

On the slit $|H_*|=H\le C e^{-c S/2}$ by the real tail. Elsewhere we have the bound from §2. The two-constants inequality for $\log|H_*|$ gives (2), reducing $c_p$ as needed. The extension to the left of the imaginary axis is what allows $p<1$. This argument uses no gap on the negative real axis.
