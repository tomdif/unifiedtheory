# Small signed plaquette sources at the variance scale

30 December 2026 (New York) · Proof for review · [Midpoint proof](WILSON_TRANSVERSE_FACE_BOUND.md) · [Arbitrary sources](WILSON_PLAQUETTE_SOURCE_ENTROPY.md) · [Application to the record](WILSON_SPARSE_RECORD_COMPARISON.md) · [Box boundary estimate](WILSON_BOUNDARY_RECORD_GAIN.md) · [Two-layer fluctuations](WILSON_SEAM_FLUCTUATIONS.md) · [Checks](scripts/check_wilson_small_plaquette_sources.py) · [Record](data/wilson_small_plaquette_sources.json) · [Lean](UnifiedTheory/Audit/WilsonSmallPlaquetteSources.lean)

## 1. A finite bound from a different extension of a loop

Let $W_f$ be a plaquette half-trace and $S_f=1-W_f$ its price in the ordinary periodic four-dimensional $SU(2)$ Wilson integral with weight proportional to $\exp(b\sum_f W_f)$. All periods are at least four, $b\ge1$. For an axis $e$ write $f\perp e$ if the face is contained in a slice of its clock. There are numerical $c,C>0$ such that for arbitrary real coefficients
$$
 \boxed{\displaystyle
    \log\mathbb E\exp\!\left[\sum_{f\perp e}t_f(W_f-W_{f+e})\right]
         \le C b^{-2}\sum_{f\perp e} t_f^2
                 \quad\text{if }\max_f|t_f|\le c b .}             \tag{1}
$$
No rough trace or curvature assumption enters (1). The [earlier bound](WILSON_TRANSVERSE_FACE_BOUND.md#1-finite-result) has $b^{-1}$ and allows all strengths. The gain for small sources comes from retaining the squared gradient at the actual cut, then integrating its face prices.

### A smooth extension with no radial derivative

On real quaternion coordinates use
$$
                     g(v)=\frac{2v}{1+|v|^2}.
$$
It takes values in the closed unit ball, is the identity on the sphere and has bounded first and second derivatives. At $|x|=1$, $Dg(x)=I-xx^\top$. With independent $\eta_i\sim\mathcal N(0,I_4/b)$ on the links,
$\mathbb E g(x+\eta_i)=a_b x$ by isotropy. The coefficient is positive by pairing the positive and negative half spaces in the direction $x$ in the translated Gaussian density. It is continuous in $1/b\in[0,1]$ and tends to one at zero noise. Thus $\inf_{b\ge1}a_b>0$.

On one slice write $F(X)=\sum_f t_f W_f(X)$ and put $\widehat F(v)=a_b^{-4}\sum_f t_f W_f(g(v))$, with quaternion conjugation for reversed links. Multilinearity in the four distinct links gives $\mathbb E\widehat F(X+\eta)=F(X)$. Write $\widehat W_f$ for the extended summand without its coefficient. At a unit array, before projection onto a tangent space, the Euclidean gradient in a slot of the original word is a unit vector of inner product $W_f(X)$ with that slot. The derivative of $g$ projects it onto the tangent space. Hence its squared norm after the projection is $1-W_f^2\le2S_f$. The bounded Hessian of the extended word and the uniformly bounded number of incident faces therefore give
$$
    |\nabla\widehat F(X+\eta)|^2
       \le C\sum_f t_f^2\left(S_f(X)+\sum_{i\in f}|\eta_i|^2\right).
                                                                    \tag{2}
$$
This bound is global in the noise. The term involving the prices cannot be discarded pointwise.

## 2. Closing a step with the noise retained

Use the [Gaussian crossing](WILSON_TRANSVERSE_FACE_BOUND.md#2-an-unbiased-function-of-the-other-cut) in the common temporal frame of two spatial cuts $X,Y$. Up to a common constant the kinetic kernel is $K=e^{-b|X-Y|^2/2}$, $l_z(X)=e^{-b|z-X|^2}$ and $d\Lambda=(2b/\pi)^{d/2}dz$ in real cut dimension $d$. Then $l_z(X)l_z(Y)d\Lambda$ is $K$ times the law of $(X+Y+\eta)/2$. Set
$$
         A_\pm(z,X)=l_z(X)\exp\{\pm(F(X)-\widehat F(2z-X))/2\}.
$$
For opposite signs the integral of $A_+(z,X)A_-(z,Y)$ dominates $K e^{F(X)-F(Y)}$ by Jensen. For equal signs the additional exponent relative to $K$ is
$$
    G(\eta)=\pm\big(F(X)+F(Y)-\widehat F(Y+\eta)-\widehat F(X+\eta)\big)/2,
                     \qquad \mathbb E G=0 .
$$
For an independent copy $\eta'$ rotate from $\eta'$ to $\eta$ using $X_u=\eta'\cos u+\eta\sin u$, $0\le u\le\pi/2$. Jensen first in $\eta'$ and then in uniform $u$ gives
$$
    \mathbb E e^{G(\eta)}
       \le\mathbb E e^{G(\eta)-G(\eta')}
       \le\mathbb E e^{\pi^2|\nabla G(\eta)|^2/(8b)} .
$$
Indeed at each $u$ the velocity is an independent Gaussian of covariance $I/b$ relative to $X_u$. Apply (2). The noise contribution at link $i$ has exponent $q_i|\eta_i|^2$ with $q_i=C b^{-1}\sum_{f\ni i} t_f^2$. For $\max |t_f|\le cb$ with $c$ sufficiently small, $2q_i/b\le1/2$. The Gaussian integral is $(1-2q_i/b)^{-2}$, with log at most $8q_i/b$. Thus
$$
   \int A_\pm(z,X)A_\pm(z,Y)\,d\Lambda
     \le K(X,Y)e^{C b^{-2}\sum t_f^2}\,D(X)D(Y),\qquad
      D(X)=\exp\!\left(C b^{-1}\sum_f t_f^2 S_f(X)\right).           \tag{3}
$$

Let $T=\Pi M K M\Pi$ denote the ordinary transfer with spatial half-weight $M$ and gauge averaging $\Pi$, using the same constants throughout. Regard $A_\pm$ as operators from cut Haar space to the Gaussian feature space and set $B_\pm=A_\pm M\Pi$. The factors $D$ commute with $M$ and $\Pi$. By (3) the nonnegative kernels $B_\pm^*B_\pm$ are bounded pointwise by $e^{C b^{-2}\sum t_f^2} D T D$. For time period $p$, positivity as operators and kernel comparison in the cyclic integral yield
$$
   \|B_\pm^* B_\pm\|_{\mathcal S_p}^p
     \le e^{Cp b^{-2}\sum t_f^2}\operatorname{Tr}(D T D)^p .
$$
The latter trace divided by $\operatorname{Tr}T^p$ inserts $D^2$ at each of the $p$ slices. Use the [simultaneous face bound (1)](WILSON_FACE_LAPLACE_ORDER.md#1-bound) with $u_f=2C t_f^2/b^2\le1/4$, shrinking $c$ once. Its logarithmic cost is at most $C'p b^{-2}\sum t_f^2$. The coefficients in this calculation are those of a **single row** repeated on every slice.

Finally $\|B_+^*B_-\|_{\mathcal S_p}$ is at most the geometric mean of the two equal-sign norms by Schatten Hölder. For the actual insertion use the opposite-sign pointwise majorant separately at each row. The inserted exponent is gauge invariant at each end, so the two projections are legitimate. Apply trace Hölder around the clock to these different rows, exactly as in [the closing proof](WILSON_TRANSVERSE_FACE_BOUND.md#3-closing-every-row-at-once). The ordinary trace cancels. This proves (1) including nonuniform real coefficients on every slice.

## 3. Arbitrary weak sources on the two rectangles

Use the same reference cube and auxiliary geometries as in [the concentration result §1](WILSON_LOOP_CONCENTRATION.md#1-result-and-inputs). In particular $32\mid N$, $b\asymp\log N$, the tested spatial sides are $2N$ and the two time periods are $N,N^2$. Use one bare coefficient throughout. Assume the short central pressure input and the ordinary and diagonal transfer identities in [the source argument §6](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size). On the comparable actual reference cube, write $\psi_0$ for log partition per site with exponent $b\sum W_f$, and require
$$
       w=\psi_0'(b)/6,\qquad
       \sup_{|s-b|\le\eta}\psi_0''(s)\le C b^{-2}                \tag{4}
$$
for some fixed $\eta>0$. The [leading susceptibility result](WILSON_VACUUM_LEADING.md#1-result) gives this under its own hypotheses. Constants may depend on the fixed reference period. In particular (4) strengthens the scalar assumption $D_0=O(1)$ used in the previous sparse calculation.

For $X_f=b(W_f-w)$ on either rectangle, on its two slabs including fixed margins, or on independent copies, we obtain
$$
      \boxed{\displaystyle
        \log\mathbb E \exp\Big(\sum_f t_f X_f\Big)
            \le C+C\sum_f t_f^2,\qquad \|t\|_\infty\le c_0/b .}     \tag{5}
$$
Here $c_0>0$ is independent of the mesh at fixed reference index.

To check this substitution, enlarge the reference to the next comparable multiple of 32 as in [the scalar comparison (11)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size). The constant term in log moment is bounded at the center. The quadratic term for the unscaled sum now costs $C m^4 t^2/b^2$ on side $m$, for $|t|\le\eta$. For orientation differences use [the two changes of clock in §2](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#2-comparing-uniform-orientations). Each resulting alternating source telescopes in an axis absent from its faces, with individual coefficients bounded by $C|t|$ and square sum at most $C m^4 t^2$. Substituting (1) gives the same $b^{-2}$ factor with a bounded log partition cost. The repeated-row estimate [§3 there](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#3-from-one-uniform-coefficient-to-arbitrary-sources) then proves the bound for arbitrary small unscaled weights on this cube. Each repeated-row log cost has the same bounded constant and the log costs are **averaged**. Positivity of the modified crossing coefficients holds since the shifts are small. No estimate on a tail of large source coefficients is needed.

Finally group local sources in a bounded number of boxes and transport them by [the strip comparison (12)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size), with the long time direction handled first when reducing to short boxes. The number of Hölder factors and source doublings is bounded at a fixed reference index. Take $c_0$ small enough for every resulting unscaled coefficient to be within the allowed interval. Rescaling by $b$ gives (5).

An immediate consequence for arbitrary deterministic $a$ is
$$
      \mathbb E\Big|\sum_f a_f X_f\Big|
                       \le C\big(\|a\|_2+b\|a\|_\infty\big).        \tag{6}
$$
Use (5) with both signs at strength a small constant divided by the right hand norm, then Jensen. The second term accounts for the small-source restriction. The bounded additive constant in (5) is retained, including when the test involves only a few faces.

## 4. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_small_plaquette_sources.py | diff -u data/wilson_small_plaquette_sources.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_small_plaquette_sources.py --lean
~~~

The checks include 800 exact quaternion slot derivatives, 700 rational radial maps and 560 comparisons of the Gaussian and face costs. Lean checks eleven deductions here together with the preceding fourteen files. These checks leave the smooth integral, operator and limiting arguments to mathematical review.
