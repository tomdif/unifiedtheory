# A short Wilson trace estimate from two small tori

31 December 2026 (New York) · Proof for review · [Application to modified rings](WILSON_INTERIOR_RING_BOUND.md) · [Sharper thermal estimates](WILSON_THERMAL_HALF.md) · [Checks](scripts/check_wilson_short_box_gaussian.py) · [Record](data/wilson_short_box_gaussian.json) · [Lean](UnifiedTheory/Audit/WilsonShortBoxGaussian.lean)

## 1. A bound using only finite Wilson integrals

Use the ordinary periodic four-dimensional isotropic $SU(2)$ Wilson measure with unit quaternions, probability Haar and weight $\exp(-b\sum_f(1-\operatorname{Re}U_f))$. The real part is the defining half-trace. Write $Z$ for this integral. On a spatial cube of side $n$ use the positive gauge-projected transfer $Q$ in Perron units, including every electric sector, and $Y(t)=\log\operatorname{Tr} Q^t$. For large $b$ take
$$
        a=2\left\lfloor\tfrac12(b/\log b)^{1/12}\right\rfloor .
$$
For integers $n\ge2a$, $t\ge a$, the estimate is
$$
       \boxed{\displaystyle
        Y(t)\le C(n/a)^3\log b
                   \le C' n^3 b^{-1/4}(\log b)^{5/4}.}              \tag{1}
$$

The purpose is to have an elementary bound at a growing time with no hypotheses on large-box pressures, history estimates or interacting charts at successive scales. The [short-time expansion](WILSON_THERMAL_HALF.md#1-result-and-scope) gives a stronger power under the estimates in that series. Here two small tori, a single coordinate tree and ordinary Gaussian integration suffice. The comparison to an arbitrary spatial size uses [the one-wall argument](WILSON_UNIFORM_BULK_LIMIT.md#1-a-lattice-inequality-with-no-smallness-hypothesis).

## 2. A part of the small torus with probability at least a power of the coupling

Take periods $(j,2a,2a,2a)$ with $j=a,2a$, volume $V$ and $L=2a$. Let $\rho=16\sqrt{(\log b)/b}$. We need configurations satisfying both conditions below.

* Every unit plaquette has chord $|1-U_f|\le\rho$.
* The four straight full periods through one fixed root have holonomies within angular distance $b^{-1/2}$ of the identity.

For the first, [the one-tick Gaussian calculation (4)–(5)](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor) gives probability of failure at most $48V e^{-b\rho^2/8}$. In brief, in a direction of the face fix the links across one tick to identity. The crossing weight for the transverse slot is $e^{-b|X-Y|^2/2}$. Insert $e^{u\cdot(Y-X)}$ by translating the intermediate variable in its factorization into two Euclidean Gaussians. The scalar cost is $e^{|u|^2/(2b)}$. The translation is unitary and the other ticks, including their gauge projections, give a positive trace pairing. Thus the moment generating function is bounded by that scalar. Use the two signs of the four components and a union over the faces.

For the second use the [root-loop argument](WILSON_LARGE_VOLUME_THERMAL.md#2-four-root-loops). In one direction use temporal gauge except at closing and integrate all closing rotations except the one at the root. Include any nonnegative bounded gauge-invariant multiplier $M$ in the transverse root slice. If $K$ is the unprojected transfer in this direction, $l$ its period, $\Pi'$ the other site projections and $R_g$ rotation at the root, the density at $g$ is proportional to
$$
        \operatorname{Tr}(M K^l\Pi'R_g)
               =\operatorname{Tr}(B R_g),\qquad
          B=\Pi' K^{l/2} M K^{l/2}\Pi'\ge0 .
$$
Here $M$ acts by multiplication. The unprojected transfer is positive by the Gaussian factorization and commutes with all site rotations. Let $D$ be the ball of half the target radius and $J=\int_D R_g\,dg$. The function $\mathbf1_D*\mathbf1_{D^{-1}}/|D|$ is at most the target indicator. Integrating the density against this function gives $\operatorname{Tr}(BJJ^*)/|D|$. On the rotation-invariant space $J$ acts by $|D|$, with the orthogonal complement preserved. Hence this integral is at least $|D|$ times the integral of the density. Since $|D|\ge c b^{-3/2}$, keeping the previous loop events as $M$ gives probability at least $c' b^{-6}$ for the four events together. No independence of the loops is required.

The failure estimate for the first condition is $o(b^{-6})$. Both conditions therefore hold with probability at least $c'' b^{-6}$ for large $b$. For an upper bound on $\log Z$ restricting to this part costs $O(\log b)$. For the lower bound we will integrate a different explicitly described set.

## 3. Keeping the periodic boundary terms in tree gauge

Represent each vertex by its nonnegative coordinates below the periods, with root zero. Use the spanning tree whose root paths take the axes in order $1,2,3,4$. Set the tree links to identity. This is an exact Haar integration rule for gauge-invariant functions, by integrating the root-to-vertex products as independent gauge variables starting at the root and absorbing the endpoint rotations on all other links. The root rotation is fixed.

Call a positive link wrapping if it crosses the last coordinate value to zero along its own axis. On the event of §2 take the shortest imaginary quaternion logs $x_e$ of the links in this gauge. They satisfy
$$
     |x_e|\le C L\rho\quad\text{off the wrap},\qquad
     |x_e|\le C L^2\rho\quad\text{on a wrap}.                        \tag{2}
$$
In the original frame the link is given, up to conjugation, by the tree path to its start, the added step and the inverse tree path from its end. Move the added step to its axis in the ordered word using at most $4L$ plaquette interchanges. On wrapping there is one full period left. Move that period past the preceding word to the root using at most $4L^2$ further interchanges, then use the bound on the root loop. The chord is subadditive on products of unit quaternions. The bounds tend to zero and pass to angular distance with a fixed factor.

Write $D$ now for linear plaquette curl. For a positively oriented face let $z_f$ be the shortest log of the product. If exactly $i$ of its two coordinate directions wrap, the following bounds apply.

| $i$ | Number of faces at most | $|z_f-(Dx)_f|$ at most |
|---|---|---|
| 0 | $6L^4$ | $C L^2\rho^2$ |
| 1 | $12L^3$ | $C L^3\rho^2$ |
| 2 | $6L^2$ | $C L^4\rho^2$ |

In all cases the log of the product minus the signed linear sum is smooth on a fixed neighborhood of zero, with zero value and first derivative at the origin. This gives rows zero and two. For row one the two wrapping links are opposite edges. In cyclic order write the word as $e^A e^B e^{-C'} e^{-D'}$, with $B,D'$ of size $O(L\rho)$. Its chord bound and the triangle inequality imply $|A-C'|=O(L\rho)$ by smoothness of the inverse chart. The nonlinear remainder vanishes at $(A,0,A,0)$ and its derivative on the segment from there to the given point is $O(L^2\rho)$. This proves the middle row. Changing the face origin to obtain this order is permitted since the price is conjugation invariant and the linear sum unchanged. In this estimate $z_f$ is taken in that cyclic order.

Since $L^4\rho=o(1)$, both $|(Dx)_f|$ and $|z_f|$ are $O(\rho)$. As $1-\cos t=t^2/2+O(t^4)$, the table gives
$$
 \left|b\sum_f(1-\operatorname{Re}U_f)-\tfrac b2\|Dx\|^2\right|
   \le C b(L^6\rho^3+L^4\rho^4)=O(\log b).                          \tag{3}
$$
The link density in these coordinates is $(2\pi^2)^{-1}(\sin |x_e|/|x_e|)^2$ times Lebesgue measure. The log error after keeping the constant factors is $O(L^8\rho^2)=o(1)$ by (2).

## 4. Comparing the two Gaussian integrals

Let $d$ be the periodic gradient and $\Delta=d^*d$ on one real site coordinate. Write $\det'\Delta$ for the product of nonzero eigenvalues. Per color there are $3V+1$ remaining tree-gauge coordinates. Project the space of arrays vanishing on the tree orthogonally onto $\ker d^*$ and call the resulting field $y$. This is a linear isomorphism. In fact to lift $y$ one subtracts the gradient given by its sums along the tree paths. In particular $Dx=Dy$.

The Lebesgue element on the tree slice becomes $(\det'\Delta/V)^{3/2}\,dy$, using all three colors. For one color, adjoining the gradients of the coordinate vectors at all sites except the root to the nontree coordinate columns gives absolute determinant one, by triangular elimination on the tree. The gradient columns have Euclidean volume $(\det'\Delta/V)^{1/2}$ by their Gram matrix, the rooted minor of $\Delta$. This minor equals the product of the nonzero eigenvalues divided by $V$, as follows by the unit constant null vector. Projecting the other columns to the orthogonal complement proves the measure formula.

In $\ker d^*$ separate the constant arrays, of dimension twelve including color. At a nonzero momentum $p$, the curl quadratic form on the transverse arrays is the scalar $\Lambda(p)=4\sum_i\sin^2(p_i/2)$ on three directions per color. Indeed the gradient has symbol $g_i=e^{ip_i}-1$ and the curl norm squared is $|g|^2|y|^2-|g^*y|^2$. Thus the nonconstant Gaussian integral is
$$
       (2\pi/b)^{9(V-1)/2}(\det'\Delta)^{-9/2}.
$$
For the upper bound extend those coordinates to their whole space. The constant part on (2) lies in a ball of radius $O(\sqrt V L^2\rho)$, so its volume is bounded above by a fixed power of $b$.

For the lower bound restrict each orthonormal constant coordinate to $[-1/\sqrt b,1/\sqrt b]$. In the remaining Gaussian all individual coordinate variances are bounded by
$$
       \frac1{bV}\sum_{p\ne0}\Lambda(p)^{-1}\le C/b .
$$
For centered integer indices of maximum norm $r$ there are at most $C r^3$ terms and the inverse symbol is at most $C L^2/r^2$. The claimed bound follows since $V\asymp L^4$. A Gaussian tail bound and a union over coordinates retain at least half the Gaussian mass with $\|y\|_\infty\le C_0\rho$ for fixed sufficiently large $C_0$. Lifting along the tree now gives $\|x\|_\infty\le C L\rho$ even on wrapping edges. The Taylor remainder in each log is $O(L^2\rho^2)$ and $Dx=Dy$ has sup norm $O(\rho)$. Thus (3) and the Haar estimate apply on this lower set, with every retained array inside the injective link chart. No loop restriction on the lower set is needed.

Combining both bounds, with $c_b$ independent of the periods, yields
$$
 \log Z(j,2a,2a,2a)
     = V c_b-3\log\det'\Delta_j+O(\log b),\qquad
       c_b=-3\log(2\pi^2)+\tfrac92\log(2\pi/b).                    \tag{4}
$$
The power $-3$ includes the projected volume of the tree coordinates. All fixed-dimensional factors contribute $O(\log b)$.

## 5. Removing the extensive term

For fixed nonzero spatial momentum $p$, set $\omega=2\operatorname{arsinh}(\sqrt{\Lambda(p)}/2)$ using just the three spatial axes. The product over the $j$ temporal frequencies is $e^{j\omega}(1-e^{-j\omega})^2$ by factoring each eigenvalue as $e^\omega|1-e^{-\omega+2\pi i l/j}|^2$. At zero spatial momentum omit the zero eigenvalue, leaving $j^2$ by the derivative of the roots-of-unity product. Consequently
$$
 \log\frac{\det'\Delta_{2a}}{(\det'\Delta_a)^2}
      =\log(4/a^2)+2\sum_{p\ne0}
                     \log\frac{1+e^{-a\omega}}{1-e^{-a\omega}}
      =O(\log(2a)).                                                 \tag{5}
$$
Indeed $a\omega$ dominates a constant times the norm of the centered integer triple. The sum is uniformly bounded. From (4)–(5),
$$
  0\le C_b(a):=2\log Z(a,2a,2a,2a)-\log Z(2a,2a,2a,2a)
               \le C\log b .
$$

For clarity, the extension to large $n$ is finite. For an ordinary spatial triple $c$ write $H_v(c)=(v/a)\log Z(a,c)-\log Z(v,c)$ for integer $v\ge a$. It is concave in $v$ by positivity of the transfer and log convexity of power sums. It vanishes at $a$. Suppressing two spectators, the monotonicity of $\log Z$ divided by the varying period and exchange of axes give
$$
       H_{2a}(n)\le H_n(2a)\le(n/a-1)H_{2a}(2a).
$$
Apply this to each spatial period. On the original spatial cube $Y(t)\le Y(a)\le 2Y(a)-Y(2a)=H_{2a}(n,n,n)$ for $t\ge a$. This proves (1). Its right side still grows with spatial volume.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_short_box_gaussian.py | diff -u data/wilson_short_box_gaussian.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_short_box_gaussian.py --lean
~~~

The script counts 51,588 tree words and classifies faces on five tori. The three Jacobian comparisons and seven doubled-period products are floating-point checks. The eleven Lean deductions check finite scalar steps. The gauge integration, tail and Gaussian estimates require mathematical review.
