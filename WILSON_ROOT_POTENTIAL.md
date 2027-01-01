# A superharmonic minimum for the isolated transfer level

24 December 2026 AST · Conditional proof for review · [Root coordinate](WILSON_ROOT_BAND.md) · [Previous moment test](WILSON_ROOT_MOMENTS.md) · [Tube consequence](WILSON_TUBE_HALF.md)

## 1. Transition bound

Use the regularized determinant and real spectral hypotheses of [the sector comparison](WILSON_ROOT_SECTOR.md#1-normalization-and-conclusion). In particular $H$ is the nonnegative, convex, nonincreasing leading planar exponent, the real domain includes $[-A,10T]$ in its interior, and
$$
 \gamma\ge1\text{ on }[0,10T],\qquad
 H(x)\le e^{-T/4}\text{ on }[T,2T],\qquad
 T\ge A,\qquad M\ge1+H(-A)/A.
$$
The parameter $M$ may be a predetermined upper bound. Let $n$ be the smallest odd integer above $n_0+\log M$ for an absolute $n_0$. There is an absolute $\epsilon_0>0$ such that
$$
 \boxed{\displaystyle
    H(0)=\epsilon=\frac{\epsilon_0}{(n+1)^2}
     \quad\Longrightarrow\quad
    A\le C \sqrt M\,(1+\log M)^{5/2}.}                              \tag{1}
$$
As in the preceding arguments the constants are existential. Only the upper bound for $M$ needs to be known before locating the point where $H=\epsilon$.

The key is to keep the original half-disc. We extend a harmonic function of the selected level across the region of possible branch changes by taking a **superharmonic minimum** over every root. This introduces an interior positive measure. Its contribution to an odd divided difference has a definite sign when the measure lies sufficiently near the negative real ray. The analytic part of the real data can now be cancelled to high order with no error from an angular deformation.

## 2. Signed comparison for an interior measure

Here is a general fact independent of transfer operators. Let $U$ be bounded, nonnegative, continuous and superharmonic in the upper half-plane. Suppose that it is harmonic outside
$$
             \mathcal C_\delta=\{s:\pi-\delta\le\arg s<\pi\}
$$
and extends harmonically across $(0,D)$ with boundary value zero there. Write $U=\Im f$ locally along this interval, with $f$ analytic and real on it. Take an odd integer $n\ge3$ with $(n+1)\delta\le1/4$, and let $0<d\le v<D$. For distinct nodes $t_j\in(0,D)$ different from $d,v$ we have
$$
       0\le f[d,t_1,\ldots,t_n]
          \le 2(v/d) f[v,t_1,\ldots,t_n].                          \tag{2}
$$
Here $f[x_0,\ldots,x_n]=\sum_j f(x_j)/\prod_{k\ne j}(x_j-x_k)$. A common additive constant has no effect.

Indeed the [Riesz decomposition](https://fourier.math.uoc.gr/~papadim/potential_theory.pdf#page=172) gives the sum of a nonnegative harmonic minorant and the Green potential of a positive measure $\nu$ supported in $\mathcal C_\delta$. The minorant lies between zero and $U$, so its half-plane Poisson measure $\mu$ vanishes on $(0,D)$. Absorb the normalization into the measures. On that interval the inward normal derivative gives
$$
 f'(t)=a+\int_\mathbb R\frac{d\mu(\xi)}{(\xi-t)^2}
           +\int_{\mathcal C_\delta}
                     \frac{2\Im s}{|s-t|^2}\,d\nu(s),\qquad a\ge0 .
                                                                    \tag{3}
$$
In fact the Green kernel is $\log|(z-\bar s)/(z-s)|$. At $z=i$ it dominates a positive constant times $\Im s/(1+|s|^2)$, by $\log(1+x)\ge x/(1+x)$. Thus the potential contribution to the difference quotient $U(t+iy)/y$ has an integrable majorant on every compact subinterval for small $y>0$, using $\Re s\le0$ and $\log(1+x)\le x$. The harmonic part follows by the ordinary half-plane representation with $\int(1+\xi^2)^{-1}d\mu<\infty$. This verifies (3) including the case of measures accumulating at the boundary.

For $s=x+iy$ in the cone the last kernel in (3) is the derivative in $t$ of
$$
                 \int_{-y}^y\frac{dh}{x+ih-t}.
$$
To integrate (3) first subtract the primitives at a fixed reference point of $(0,D)$, justifying the interchange by the same local bounds. Taking the divided difference kills constants and the affine term. For real $\xi$ the resulting kernel is $\prod_j(\xi-x_j)^{-1}$, positive on both rays outside $(0,D)$. Changing the first node from $v$ to $d$ increases this by at most $v/d$. For the interior measure the resulting kernel is
$$
                    \int_{-y}^y\prod_{j=0}^n(x+ih-x_j)^{-1}\,dh .    \tag{4}
$$
It is real by symmetry. The $n+1$ minus signs cancel. Each factor $(x_j-x-ih)^{-1}$ has argument of absolute value at most $\delta$. Hence the real part of the product lies between half its modulus and its modulus. The ratio of the moduli upon replacing $v$ by $d$ is
$$
                    \frac{|v-x-ih|}{|d-x-ih|}\le v/d .
$$
This proves (2). In (4) one can also check absolute integrability directly from $|x|\ge |s|\cos\delta$.

## 3. Selecting the harmonic part of the minimum

Take $L\ge100$, $R\ge1$, and $b=128LR\le T$. With an absolute small $c_0>0$ set
$$
       \delta=\frac1{4(n+1)},\qquad a_0=c_0\delta,\qquad h=a_0^2.
$$
For this step assume
$$
            \epsilon\le h/10,\qquad M b^3/A^2\le c_1 h              \tag{5}
$$
with $c_1$ small. In particular $b/A$ is small. We choose $\epsilon_0$ small enough for (5) and $\epsilon\le e^{-100}$.

Use the signed root coordinate of [the band argument](WILSON_ROOT_BAND.md#3-the-signed-root-coordinate), at auxiliary clock $\tau$ and offset $\rho>0$,
$$
 \begin{split}
 m&=(H(-A)-H(b))/(A+b),\qquad u=\pi/[2(A+b)],\\
 D_0(z)&=u(b-z)\cot(u(b-z)),\\
 q&=\lambda\exp[-\tau(H(b)+m(b-z)+\rho)],\\
 W(z,\lambda)&=b\left[\frac{2u\cot(u(b-z))}{\tau}
                        \frac{1-q}{1+q}-m\right].
 \end{split}                                                       \tag{6}
$$
The reciprocal zeros $\lambda$ include the auxiliary value zero. The [angle comparison](WILSON_SECTOR_SECANT.md#1-complex-secants) gives $\Im W\ge0$ in the upper half-strip $-A<\Re z<b$. On $0\le x\le4LR$ as $\rho,\tau$ tend to zero, the top value tends uniformly to
$$
    B(x)-K(x)[H(x)-H(b)],\qquad
    B(z)=bm[D_0(z)-1],\qquad K(z)=bD_0(z)/(b-z).                    \tag{7}
$$
Here $1/2\le K(x)\le2$ and $|B(z)|\le C M b^3/A^2$ for complex $|z|\le 8LR$, by the Taylor expansion at zero of $v\cot v$. Thus for sufficiently small $\rho,\tau$ the top has $|W|\le h$ and all others have $W\ge1/3$ on this real interval. The second claim uses the same uniform limit at the comparison level $H-1$ and monotonicity in the real level. These choices are made separately for each table.

In the upper half-disc $|z|<LR$ and $\arg z<\pi-\delta$, **no** value lies in the annulus
$$
                   a_0/100\le |W|\le100a_0 .                       \tag{8}
$$
For detail, use $P_h$ of [the exclusion test](WILSON_ROOT_BAND.md#4-a-uniform-exclusion-test) with real boundary function one on $2h\le |t|\le1/4$, zero on $|t|\le h$ and $|t|\ge1/3$, and linear interpolation. In the annulus, integration of the Poisson kernel gives
$$
                 1-P_h(W)\le C(h/|W|+|W|)\le C' a_0.
$$
This holds on the real endpoints too, since $a_0$ is small. But $\sup_\lambda P_h(W)$ is subharmonic and zero on the indicated real interval. In the upper half-disc of radius $8LR$, that interval has harmonic measure at least $c\delta$ at the points being tested. Indeed at $|z|=r<LR$ use just $[0,2r]$ and the reflected kernel in §5 of the band argument. The reflected term is less than half the first. Up to angle $\pi/3$ the projection has room at least $r/2$ on each side, giving a constant lower bound. For larger angles $\Im z\ge c\delta r$ and integration gives the stated bound. Taking $c_0$ sufficiently small proves (8). Also $W(z,0)$ stays uniformly outside the annulus for small $\tau$. Continuation from the positive radius now gives exactly one root inside, with multiplicity one. It varies holomorphically in this sector and across the open positive radius, as in the band argument.

For $a>0$ let
$$
        C_a(w)=\int_1^2\frac1\pi
                \log\frac{ta+w}{ta-w}\,dt .
$$
Use the logarithm with argument in $(0,\pi)$ in the upper half-plane. Its imaginary part $P_a^*(w)$ is the average of the harmonic measures of the exterior of $[-ta,ta]$. It has continuous real boundary values after averaging. In particular it is at most $1/10$ on $|w|\le a/100$ and at least $9/10$ on $|w|\ge100a$, by the series at zero and at infinity or direct integration. The holomorphic function $a C_a(w)$ extends across $(-a,a)$, has modulus at most $C|w|$ for $|w|\le a/2$, and has real derivative bounded above and below by positive absolute constants there on the real axis.

Define in the **whole** upper half-disc of radius $LR$
$$
        V(z)=a_0\min_\lambda P_{a_0}^*(W(z,\lambda)).               \tag{9}
$$
This is continuous, nonnegative and superharmonic. For a finite group of roots this follows by the minimum of harmonic functions, with bounded removability at branch points. A local holomorphic $W$ that touches the real axis at an interior point is constant by the open mapping theorem. At a multiple root the argument can equivalently be applied on each local branched chart. The small reciprocal roots converge in value locally uniformly to the included auxiliary value. Thus the minimum is continuous and is locally a finite minimum whenever it is strictly below that value. At equality the auxiliary harmonic function gives the super-mean inequality. This is the minimum version of the proof for the maximum in the exclusion test.

By (8) this minimum selects the single small root throughout the sector. Consequently $V$ is harmonic there and extends harmonically through the open positive radius with boundary value zero. This identification is why the interior measure in §2 is confined to a narrow cone even if the roots collide elsewhere.

## 4. High order cancellation without an angular deformation

Use the conformal map from the upper half-disc to the half-plane
$$
        t=J(w)=\frac{w}{1+(w/L)^2},\qquad z=Rw,\qquad
        w(t)=\frac{2t}{1+\sqrt{1-4(t/L)^2}} .
$$
For instance $-L/J(w)=-L/w-w/L$ is one-to-one onto the upper half-plane by the two reciprocal solutions. The positive radius maps to $(0,L/2)$. The negative cone within the disc maps into $\mathcal C_\delta$ because the real and imaginary parts of $J$ have, after a common positive factor, the form
$$
       (\Re w)(1+|w/L|^2),\qquad (\Im w)(1-|w/L|^2).
$$
Apply (2) with $D=L/2$ to $U(t)=V(Rw(t))$. Along the positive segment the holomorphic function with imaginary part $U$ can be taken to be $a_0 C_{a_0}(W_{\rm top}(Rw(t)))$. Taking $\tau,\rho\downarrow0$ in the finite real inequality gives (2) for the samples of
$$
 F(t)=a_0 C_{a_0}\left(B(Rw(t))-K(Rw(t))[H(Rw(t))-H(b)]\right).      \tag{10}
$$
Only real arguments of $H$ are used here. Set
$$
 d=J(\epsilon/(2MR)),\qquad v=3,\qquad
 t_j=1+(j-1)/(n-1)\quad(1\le j\le n).
$$
In particular $\epsilon/(4MR)\le d\le1/10$. For the purely analytic part
$$
                       E(t)=a_0 C_{a_0}(B(Rw(t)))
$$
we have an absolute bound on $|t|\le L/4$. Indeed $|w(t)|\le L/2$ there and $|B|\le h$ by (5) with small $c_1$. Thus its Taylor polynomial of degree $n-1$ has remainder bounded by $C(12/L)^n$ at every node. Both divided differences annihilate the polynomial.

At $v,t_1,\ldots,t_n$ the difference $|F-E|$ is bounded by $C H(R)$ using $w(t)\ge t$ there. At $d$ convexity gives
$$
             H(Rw(d))\ge \epsilon-M Rw(d)=\epsilon/2
$$
and therefore $E(d)-F(d)\ge c\epsilon-C H(R)$ by the derivative bounds in §3. The coefficient of $d$ in the first list is negative with magnitude at least $2^{-n}$. The sum of absolute coefficients in either list is at most $C_2^n$ for an absolute $C_2$. In fact the spacings from the other nodes to $d$ or $v$ are at least $9/10$ and the sum for the equally spaced sublist is $(2(n-1))^{n-1}/(n-1)!\le(2e)^{n-1}$.

Substitution in (2), using the lower bound at the first node and the upper estimates at the others, gives
$$
      \boxed{\displaystyle
       \frac{\epsilon^2}{MR}\le C_3^n
                   \left[H(R)+(12/L)^n\right].}                    \tag{11}
$$
Here $C_3$ is independent of $n,L,R,M$. No comparison of small-clock errors with these exponentially small remainders is needed after the pointwise limit in (10).

## 5. Parameter choice

By [the real tail bound](WILSON_VACUUM_TAIL.md) there are absolute $C_4,c_4>0$ such that $H(R)\le C_4 e^{-c_4R}$ for $R\le T$. First choose $L$ fixed so large that $12C_3/L\le e^{-4}$ and then $R=C_5 n$ with $C_3 e^{-c_4 C_5}\le e^{-4}$. If
$$
                     A>C_6\sqrt{M}\,(n+1)^{5/2}
$$
for sufficiently large absolute $C_6$, then $b\le A\le T$ and (5) holds because $b=128 L C_5 n$ and $h$ is a fixed constant times $(n+1)^{-2}$. But $M\le e^n$ and $\epsilon=\epsilon_0/(n+1)^2$, so (11) would imply
$$
    \frac{\epsilon_0^2 e^{-n}}{C_5 n(n+1)^4}
                           \le (C_4+1)e^{-4n}.
$$
Choose $n_0$ sufficiently large to exclude this for every $n\ge n_0$. This proves (1). There is no use of a gap to the left of the marked transition. The conclusion depends on the determinant, root reality and gap to the right, and is not itself a bound on a Wilson spectral level.

## 6. Formal scope and an algebraic sign check

The [Lean file](UnifiedTheory/Audit/WilsonRootPotential.lean) checks 17 finite lemmas with an [axiom replay](scripts/CheckWilsonRootPotential.lean). In particular the comparison in (4) can use only norms. For $s=x+iy$ in the cone, $y\le\delta|s|$, and $|h|\le y$, the same ratio holds for $x+ih$ by squaring. Write $q_j=x_j-x-ih$. Since $\Re q_j\ge0$, 
$$
            |q_j-|q_j||\le 2|\Im q_j|\le 2\delta |q_j| .
$$
Telescoping the product gives a relative error at most $2(n+1)\delta\le1/2$ from its real modulus. Thus its real part is at least half the modulus, and inversion preserves this inequality. The file includes the complex divided difference identity, cancellation of the even number of signs and the comparison after replacing a node. The real boundary kernel and polynomial cancellation are in [the earlier file](UnifiedTheory/Audit/WilsonRootMoments.lean). The holomorphic selection, potential theory, integration and spectral inputs have not been formalized.
