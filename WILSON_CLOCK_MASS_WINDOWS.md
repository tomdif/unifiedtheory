# Localizing the change of clock in invariant mass

29 December 2026 · Proof for review · [Two-clock limit identity](WILSON_CLOCK_CONE_LIMITS.md) · [Consequence for the whole spectrum](WILSON_ALL_MASS_SHELLS.md)

## 1. Two measures with exponential tails

Keep the limiting identity [in §2 of the comparison](WILSON_CLOCK_CONE_LIMITS.md#2-an-inequality-on-the-actual-limiting-supports). Fix the mark, subsequence, displacements and limiting measures there. Use
$$
    V=\mathcal E_c-iP(u),\qquad X=h\mathcal E_d,\qquad Y=P'(w)
$$
and the two spectator momenta on either side. Use either row of the clock table. The first measure $\mu$ is positive with a fixed damping at positive time. The second $\sigma$ is complex. For some $\delta>0$ we have
$$
     \int e^{\delta |V|}\,d\mu+
        \int e^{\delta(X+|Y|)}\,d|\sigma|<\infty.                    \tag{1}
$$
This follows from the reserved translations in that construction and the one-component cones $|\Im V|\le\Re V$, $|Y|\le X$. If desired subtract the zero-energy atoms on both sides as in [§3 there](WILSON_CLOCK_CONE_LIMITS.md#3-removing-the-zero-atom-and-fixing-spectators). No subtraction of nonzero null-mass points is made.

Define
$$
       R=V^2+\bar V^2,\qquad R'=X^2-Y^2.
$$
Both are **real and nonnegative**. In the row from axial output to diagonal input they are $2(E^2-p^2)$ and $D^2-q^2$ respectively, where $D$ is the scaled energy of a full diagonal step and $q$ its opposite wall momentum. In the other row they are $2(D^2-q^2)$ and $4(E^2-p^2)$ respectively. The shared spectator components can be subtracted to obtain the four-dimensional mass squared after the corresponding constant rescaling.

## 2. Equality on every Borel window

For every pair of bounded analytic functions $P,Q$ on the right half-plane continuous at its finite boundary, and every Borel set $B\subset[0,\infty)\times\mathbb R^2$,
$$
 \boxed{\displaystyle
    \int_{(R,P_\perp)\in B}P(V)\overline{Q(V)}\,d\mu
        =\int_{(R',P'_\perp)\in B}P(X)\overline{Q(iY)}\,d\sigma .}  \tag{2}
$$
Here $P_\perp,P'_\perp$ denote the spectator momenta, independent of the name of the test.

First polarize [the limiting identity (4)](WILSON_CLOCK_CONE_LIMITS.md#2-an-inequality-on-the-actual-limiting-supports) and localize in the spectator by Fourier uniqueness. The difference of the two sesquilinear forms vanishes on the diagonal, which implies its vanishing by testing $P+Q$ and $P+iQ$, regardless of whether either form is known to be Hermitian after localization. This proves (2) on every rectangle with the full first factor. For any nonnegative integers $j,k$ we can also insert
$$
             V^j\bar V^k \quad\text{and}\quad X^j(-iY)^k
$$
respectively. Indeed multiply $P$ and $Q$ by the respective powers of $v/(1+v/M)$, then let $M\to\infty$. Estimate (1) gives dominated convergence. Linear combinations permit insertion of $R^n$ and $(R')^n$ for every $n\ge0$, with **the same two measures**.

For fixed tests and fixed spectator restriction push the two complex weighted measures forward to $R,R'$. Take the difference $\xi$. All its nonnegative integer moments vanish. Give equal halves of its weight at $r$ to the two points $\pm\sqrt r$ on the real line. This symmetric lift has all moments zero, odd ones by symmetry and even ones by the identities just proved. It has a positive exponential moment in total variation by (1). Its Fourier transform is analytic on a strip about the real axis, with all derivatives at zero equal to zero. Thus the transform vanishes identically there. Fourier uniqueness and projection by squaring give $\xi=0$. This proves (2) on Borel rectangles, hence on all the claimed sets by finite measure uniqueness. The square-root lift is important because (1) does not provide an exponential moment in $R$ itself.

## 3. A probability at an exact mass and spectator

Fix any output point in $\mathcal S_c^+$, say $V=a+ib$, $a>0$, and fix its spectator momentum. Use the positive-energy versions of the two measures in (2). Take open shrinking neighborhoods of this point's $(R,P_\perp)$ in the shared variables. At each stage use powers of $P=Q=\exp G$ in (2) for bounded analytic $G$ continuous on the compactified half-plane. Exactly as in [the limiting comparison](WILSON_CLOCK_CONE_LIMITS.md#2-an-inequality-on-the-actual-limiting-supports), positivity and roots give
$$
        2\Re G(V)\le\sup\{\Re G(X)+\Re G(iY)\}
$$
over input points of positive energy in the indicated neighborhood. An output point in the closure of the union is covered by this argument because the restriction is open and the inequality is continuous in the output. Choosing $P=Q=1$ shows nonemptiness of the input restriction whenever required.

Now apply [the compact convex representation](WILSON_TWISTED_PLANE_MASS.md#1-a-positive-representation-on-a-fixed-spectator-slice) to these restricted sets. The exclusion of any mass of the representing law at $X=0,\infty$ is unchanged. At every finite positive $X$ the variables are continuous, so only exact masses and exact spectator values survive in the intersection. There is therefore a probability $\lambda$ carried by actual positive input points with these spectators and
$$
 \boxed{\begin{aligned}
       2 K_{a,b}&=\int K_{X,0}\,d\lambda+\lambda_Y,\qquad
       K_{a,b}(dt)=\frac{a\,dt}{\pi(a^2+(t-b)^2)},\\
       X^2-Y^2&=2(a^2-b^2)\quad\lambda\text{-almost surely}.
 \end{aligned}}                                                     \tag{3}
$$
This is stronger than an inequality for the first integral of the second line. In particular it applies to a point anywhere in the positive spectrum, even far above its lower edge. The [explicit rapidity law](WILSON_RAPIDITY_LAW.md) now determines the probability uniquely.

The extra conclusion uses the exponential tails of two fixed **limiting measures**. A sequence of finite-mesh spectral points of arbitrarily small weight by itself supplies no such identity after rescaling.

