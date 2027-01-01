# An angular decomposition of the Wilson transfer derivative

29 December 2026 · Proof for review · [Spatial rotations](WILSON_ANGULAR_DEFECTS.md) · [Application](WILSON_SHORT_ROTATIONS.md) · [Scalar Lean checks](UnifiedTheory/Audit/WilsonShortRotation.lean)

## 1. The operator

On the unit three-sphere let $K_b(x,y)=e^{b x\cdot y}$ with probability area measure, $b\ge1$, and set $B=K_b^{-1}\partial_b K_b$ on harmonic sums. Its degree-$l$ eigenvalue is $m_l=\partial_b\log\lambda_l(b)$ in the notation of [the moment calculation](WILSON_ANGULAR_DEFECTS.md#3-exponential-moments-for-the-change-of-weight). This is the normal derivative divided by $b$ for the equation $(\Delta-b^2)u=0$ in the unit ball with prescribed boundary value. The normal derivative is also used in [Reperta Laboratory and Jehu Lara, §3](https://hexagonmath.org/pdf/2612.10218v1). Here we need a decomposition into a small-displacement part and a small **operator norm** remainder.

For fixed $0<a<4/7$ there are self-adjoint rotation invariant operators $C_a,E_a$ with
$$
 B=m_0 I+C_a+E_a,\qquad
 \|E_a\|_{\rm op}\le C_a' b e^{-ab},\qquad
 \| C_a(W\psi)\|_-\le C_a'/b .                                   \tag{1}
$$
The last inequality uses any one spatial link and the actual weighted cut norm of [the rotation calculation (8)](WILSON_ANGULAR_DEFECTS.md#4-two-norms-for-a-displaced-link). The constants are uniform in all periods. A prime on a constant distinguishes it from the operator. Equality is on smooth functions, with $C_a$ understood as its self-adjoint harmonic realization. We also have
$$
                             m_l'\le \frac{3}{2b^2}.              \tag{2}
$$

To prove (2) use $\lambda_l(b)=c_l b^l\int_{-1}^1 e^{by}(1-y^2)^{l+1/2}\,dy$, $c_l>0$. Under the normalized integrand, $T=1-y$ has weight proportional to $T^{h-1}e^{-bT}(2-T)^{h-1}$ for $h=l+3/2$. Integration by parts gives
$$
 b\,\mathbb E T=h-(h-1)\mathbb E[T/(2-T)] .
$$
The right side is increasing in $b$ because the derivative of the expectation is minus its covariance with $T$, nonpositive by monotonicity. Hence $b\,\operatorname{Var}T\le\mathbb E T\le h/b$. Differentiating $m_l=l/b+1-\mathbb E T$ proves (2).

## 2. Positive radial approximations

For $0<t<1$ let $P_t$ map boundary data to the value of the interior solution at $tx$. It acts by $\lambda_l(bt)/\lambda_l(b)$ on degree $l$. For finite harmonic sums this follows by taking boundary data $K_b\rho$ and evaluating $\int e^{b tx\cdot y}\rho(y)\,dy$. These data contain all finite harmonic sums. The maximum principle gives positivity and contraction in the uniform norm: at a negative interior minimum $\Delta u=b^2 u<0$ is impossible, and likewise at a positive interior maximum. By density this gives a positive kernel measure of mass $m(t)=\lambda_0(bt)/\lambda_0(b)$. In particular it acts on the plane exponential by
$$
                   (P_t f_v)(x)=e^{bt x\cdot v}
                       \qquad (|v|=1),
$$
as is seen also by harmonic truncation. In this formula the boundary function is $f_v(y)= e^{b y\cdot v}$.

Let $\mathcal R_r$ average boundary points $y$ at chord $r$ from $x$, as in the rotation calculation. The rotation symmetry of the kernel gives a finite positive measure $\nu_t$ on $[0,2]$ with
$$
 \frac{m(t)I-P_t}{b(1-t)}
             =\int (I-\mathcal R_r)\,\nu_t(dr)
             \ \longrightarrow\ B-m_0 I                           \tag{3}
$$
on every degree as $t\uparrow1$. No asymptotic estimate on a Green function is needed. Put
$$
 q(r)=r\sqrt{1-r^2/4},\qquad
 M(z)=\frac{\sinh z}{z},\quad M(0)=1 .
$$
Indeed $y=(1-r^2/2)x+q(r)\omega$ with $\omega$ uniform on a two-sphere in $x^\perp$, for which the exponential average is $M$. Testing the kernel defining (3) on the plane exponential, dividing by its value at $x$, and taking $x\cdot v=-c$ yields, for $0\le c\le1$,
$$
 \int\!\left[e^{b c r^2/2} M\big(b q(r)\sqrt{1-c^2}\big)-1\right]
        \nu_t(dr)=\frac{e^{b(1-t)c}-m(t)}{b(1-t)}\le 4             \tag{4}
$$
whenever $0<b(1-t)\le1$. Use $e^{-b(1-t)}\le m(t)\le1$ for the bound. The integrand is nonnegative.

## 3. The long chord

For $0<s\le2$ choose $c=s/2$. For every $s\le r\le2$,
$$
        c r^2/2+q(r)\sqrt{1-c^2}\ \ge\ s.                       \tag{5}
$$
For example put $s=2\sin\phi,\ r=2\sin\gamma$ with $0\le\phi\le\gamma\le\pi/2$. The left side equals $\sin\phi+\sin(2\gamma-\phi)$. As $M(z)\ge c_0 e^z/(1+z)$ for $z\ge0$ with an absolute $c_0>0$, equations (4) and (5) imply
$$
               \nu_t([s,2])\le C_\delta b e^{-bs}
                          \qquad(\delta\le s\le2).               \tag{6}
$$
For bounded $b$ depending on $\delta>0$ one can use just $c r^2/2\ge\delta^3/4$ and enlarge $C_\delta$. Each $\mathcal R_r$ is a self-adjoint contraction by symmetry of the pair measure, so the portion of (3) on $r\ge a$ has operator norm at most $2 C_a' b e^{-ab}$.

## 4. The short chord and the cutoff

Take the portion on $r<a$. First for $r\le1/8$, by the second estimate in (8) of [the rotation calculation](WILSON_ANGULAR_DEFECTS.md#4-two-norms-for-a-displaced-link),
$$
 \|(I-\mathcal R_r)(W\psi)\|_-
       \le C b r^2(1+br^2)^{3/(8n)}e^{3br^2}
       \le \frac Cb\big(M(b q(r))-1\big).
$$
For $br\le1$ use $M(z)-1\ge z^2/6$. For $br\ge1$ use $q(r)\ge0.99r$ and $3r^2\le3r/8$, so the exponential margin absorbs all polynomial factors. Integration costs $C/b$ by (4) at $c=0$.

If $a>1/8$, on $[1/8,a]$ the first estimate in (8) has exponential rate
$$
      F(r)=2(\sqrt{1+2r^2}-1),\qquad
      F(r)<r\ \Longleftrightarrow\ 0<r<4/7\quad(r>0).
$$
By compactness take a finite subdivision with $F(r_{\rm right})<r_{\rm left}$ on each piece. Use (6) at its left endpoint. The integral on the interval is exponentially small, with the fixed polynomial prefactors absorbed. This proves the weighted estimate for the short portion of (3), uniformly in $t$ near one.

For precision about the limit, $\int r^2\,d\nu_t$ stays bounded for fixed $b$ by (4) at $c=1$. On degree $l$ the norm of $I-\mathcal R_r$ is at most $C l(l+2) r^2$, by averaging opposite angular translations and bounding the squared generator by the Casimir, with angle at most $\pi r/2$. Both portions therefore have a common polynomial bound on their multipliers. Take a subsequence $t\uparrow1$ on which all long multipliers converge, and use (3) for the short ones. This yields operators on harmonics depending only on $a,b$, with the claimed bound on the long part. On the cut, for each fixed finite lattice and fixed coupling, $W$ and its inverse are bounded and $W\Theta W$ has smooth kernel. The multiplier bound gives convergence in the vector norm by the square-integrable second derivatives, or one can apply lower semicontinuity to finite partial sums. This proves (1).

The calculation uses $a<4/7$ only on the compact intermediate interval. It supplies no estimate at the endpoint by this reasoning. A bare operator norm for the long part still has to be combined with a spatial sum in the [trace argument](WILSON_SHORT_ROTATIONS.md).

