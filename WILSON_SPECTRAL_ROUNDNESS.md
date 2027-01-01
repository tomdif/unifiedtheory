# The lower boundary of the ordinary local Wilson spectrum

26 December 2026 · Proof for review · [First cone](WILSON_MOMENTUM_UPPER.md) · [Energy-weighted density](WILSON_BAND_UPPER.md) · [Thermal reference](WILSON_UNIFORM_BULK_LIMIT.md) · [Earlier small-energy rigidity](WILSON_BAND_RIGIDITY.md)

## 1. Claim

Use the ordinary periodic four-dimensional $SU(2)$ Wilson measure. Work in the ordered limits and with the one-reference and diagonal transfer hypotheses of the first link, retaining all four axial readings. The reference bound is available under the analytic hypotheses of the third link. At each regulator take a real reading $|F|\le1$ in a box of bounded physical size in positive time. The reading may change with the grid and with the large period. Consider **any** limiting finite-energy measure $\nu$ in
$$
      \mathbb E[(\theta F)\tau_{(t,\mathbf x)}F]
          \ \longrightarrow\
          \int e^{-tE+i\mathbf p\cdot\mathbf x}\,d\nu(E,\mathbf p)
                        \quad (t>0) .
$$
Reflection $\theta$ includes link reversal. Let $\Sigma$ be the support of the restriction to $E>0$, taken closed in the full real space including possible accumulation at zero. If $\Sigma\ne\varnothing$, put $m=\inf_{\Sigma} E$. Then
$$
 \boxed{\displaystyle
     \{(\sqrt{m^2+|\mathbf p|_2^2},\mathbf p):\mathbf p\in\mathbb R^3\}
       \ \subset\ \Sigma\ \subset\
     \{(E,\mathbf p):E\ge\sqrt{m^2+|\mathbf p|_2^2}\}.}              \tag{1}
$$
In particular these ordinary local signals obey the full Euclidean norm bound on spatial momentum. An extra vacuum atom in $\nu$ is allowed. This is a result about support, with no lower bound on the mass of small neighborhoods of the indicated surface. If $m=0$ the left inclusion is still required, including at nonzero momentum.

We do not assume a representation of boosts, continuous rotation symmetry in the limit, a pointlike field or clustering. The result is in the direction of [Bros and Epstein on spectral boundaries](https://arxiv.org/abs/hep-th/0107240), who work with microcausality and energy positivity in all frames. The input here initially supplies only $E\ge\|\mathbf p\|_\infty$ and a set of axial continuations for **separated boxes**. The argument below uses one complex parameter and positivity of the given forward measure.

## 2. Four readings of the same pair

Write $x$ for one tested spatial coordinate, $p$ for its momentum, $y\in\mathbb R^2$ for the other spatial coordinates and $q$ for their momenta. Fix a real smooth compactly supported test $\phi(q)\ge0$. Filter the two-point function in $y$ by the integrable inverse Fourier kernel with multiplier $\phi$. On the positive time side this replaces $\nu$ by the positive measure $\phi(q)\nu$. This filter need not be local in $y$.

Here are the precise continuations of the filtered function $G(t,x)$ that we use:
$$
 \begin{array}{ll}
        \sigma\Re t>B+|\Im x|, & \sigma=+1,-1,\\
        \sigma\Re x>B+|\Im t|, & \sigma=+1,-1 .
 \end{array}                                                         \tag{2}
$$
For a fixed $B$ depending on the support, there is a single bounded holomorphic function on the union agreeing with the corresponding separated real data. Only the **forward** $t$ formula needs positive spectral weights. We spell out this step to address the reversed and spatial readings.

* In any of the four directions first label the two insertions in order along that direction. Put cuts a fixed distance $b$ from their respective reference centers toward the intervening gap, with $b$ larger than their support radii. The first insertion is the reflection of a bounded positive-side reading relative to its cut. The second is a bounded positive-side reading relative to the other cut. They need not be the same. For real separation $d>2b$ the cross matrix element has the transfer expansion with factor $e^{-(d-2b)E}$ and the characters of the transverse translations. Its complex measure on energy and transverse momentum is dominated in total variation on every set by the half-sum of the two corresponding positive diagonal measures. This follows term by term from $|a\bar b|\le(|a|^2+|b|^2)/2$ in a common transfer and translation eigenbasis. Equivalently use polarization. The placements at each cut are fixed independently of separation. If the order was reversed, the real transverse displacement changes sign.
* Pass to a common subsequence for this finite list of measures in the ordered limits. A cut displacement rounded by one tick has no effect at bounded energies. The [first cone argument §§1–4](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes) applies in each direction to both positive measures. Tails of positive energy at every fixed positive gap are bounded by the zero-gap masses times an exponential. For $E<0$ use the bounded reflected correlator at a larger fixed gap to control the tail, then let that larger gap increase to exclude strictly negative energies. At bounded energies the estimate (1) there excludes arbitrarily large principal-zone momenta, including aliases. These facts justify the expansions at all fixed real translations in the separated domains, first on a dense set, and give the same expansions when the real translations are approached by rounded grid translations. The cross measures have the same bounds. Further extraction leaves the chosen forward limit unchanged.
* In each reading the limiting cross measure is finite and is supported in $E\ge |p_{\rm other}|$, where $p_{\rm other}$ is the momentum conjugate to the other coordinate of this plane. Absolute convergence and normal differentiation on the corresponding domain of (2) now follow for $B>2b$. For instance an imaginary shift costs at most $e^{|\Im x| E}$ in the forward time reading. The Fourier filter costs at most $\|\phi\|_\infty$ in all four expansions, with argument $-q$ if the order reverses. One can take the real-space Fourier integral after obtaining the separated limits by boundedness. On real overlaps these are readings of the very same two insertions, so they coincide. Each nonempty pairwise intersection of the tubes is convex and contains a real open rectangle. Holomorphic uniqueness gives the gluing.

In particular a time-reflection-odd part of $F$ does not require a sign assumption in the spatial expansion. There are no contact terms in (2). We use the original forward formula on its domain, without the gap subtraction there.

## 3. An annulus estimate

For $r>0$, $\zeta\ne0$ define
$$
        t=\tfrac r2(\zeta+\zeta^{-1}),\qquad
        x=\tfrac r{2\mathrm i}(\zeta-\zeta^{-1}),\qquad
        H_r(\zeta)=G(t,x).
$$
At $\zeta=e^{y+\mathrm i v}$ with $y,v$ real, the larger of the two margins
$|\Re t|-|\Im x|$ and $|\Re x|-|\Im t|$ is
$$
                   r e^{-|y|}\max(|\cos v|,|\sin v|).
$$
Thus $H_r$ is holomorphic and uniformly bounded by some $C_\phi\ge1$ on the closed annulus $1/R\le|\zeta|\le R$ with $R=r/(2(B+1))$ for large $r$. On its positive real points the forward formula is a positive Laplace integral,
$$
       H_r(e^y)=\int e^{-r d_y(E,p)}\,\phi(q)\,d\nu,\qquad
          d_y= E\cosh y-p\sinh y\ \ge\ e^{-|y|}E.                     \tag{3}
$$
If the filtered measure is nonzero put $h(y)=\inf_{\operatorname{supp}(\phi\nu)} d_y$. At every fixed $y$ we have $-r^{-1}\log H_r(e^y)\to h(y)$. Use the total mass bound for one direction and the positive mass in each strict neighborhood of the infimum for the other.

**The function $h$ is constant.** Fix $y_0$, $a=e^{y_0}$. On a sufficiently small closed disk $|\zeta-a|\le\delta<a/2$ the forward formula gives for any prescribed $\eta>0$
$$
                      |H_r(\zeta)|\le C_\phi
                                    e^{-r(1-\eta)h(y_0)} .          \tag{4}
$$
In fact the real exponent divided by $r$ in the Laplace weight is $-\cos(v)d_y$, and $d_y\ge e^{-|y-y_0|}d_{y_0}$ since $E\ge|p|$. The disk can be chosen independently of $r$.

To transfer (4) remove the disk from the annulus. The harmonic function
$$
              B_a(\zeta)=\log\frac{|\zeta-a|}{\sqrt{|\zeta|}}+C_a
$$
is nonnegative on the remainder for a constant $C_a$ depending also on $\delta$, and is at least $(\log R)/2-C'_a$ on both annulus circles. Compare the subharmonic $\log(|H_r|/C_\phi)$ with
$$
             -r(1-\eta)h(y_0)
                          \left(1-\frac{B_a(\zeta)}
                                            {(\log R)/2-C'_a}\right).
$$
For $0<\eta<1$ the latter majorizes the boundary values, using (4) on the removed circle and the global bound on the other two. At each fixed $\zeta=e^y$ the fraction tends to zero. On the disk itself simply use (4). Divide by $-r$, pass to the limit and then let $\eta\downarrow0$. This gives $h(y)\ge h(y_0)$. Interchange the two fixed points to conclude. The argument also applies when the infimum is zero, and only requires $\log C_\phi=o(r)$ on an expanding sequence of annuli with radii tending to infinity.

## 4. Fixing the two spectator momenta

Let $q_*\ne0$ be a spectator vector occurring in $\Sigma$. There is no zero-energy atom at any such vector by the first cone. Take smooth nonnegative filters $\phi_j$ supported on the balls of radius $1/j$ about $q_*$ and positive near $q_*$. For every fixed $y$ the infima in (3) tend to
$$
            h_*(y)=\min\{d_y(E,p):(E,p,q_*)\in\Sigma\}.
$$
The upper bound follows by testing each support point at that vector. Conversely a sequence approaching the filtered infima has bounded $E$ by (3) and bounded $p$ by the cone. Its convergent subsequences give points of the stated closed support. This proves the limit and attainment. By §3 it is a constant $m_*=h_*(0)\ge\|q_*\|_\infty>0$.

Every point of this fiber satisfies $E\cosh y-p\sinh y\ge m_*$ for all $y$. This excludes $E=|p|$ and by optimization yields $E\ge\sqrt{m_*^2+p^2}$. Equality at a prescribed $y$ in the first inequality requires
$$
                   E=m_*\cosh y,\qquad p=m_*\sinh y.
$$
It follows either by minimizing over $p$ in the new bound or by differentiating at the equality point. Since the minimum is attained for each $y$, every real $p$ occurs, with this exact lower envelope. This works on each coordinate line in spatial momentum space whose two spectator coordinates are not both zero.

## 5. Passing between the three directions

At positive energies the [band density estimate](WILSON_BAND_UPPER.md#1-upper-bounds) rules out mass on $\mathbf p=0$. Indeed the filter there is strictly positive on every compact positive-energy interval and the spatial Lebesgue measure of the singleton is zero. Thus any nonzero restriction to $E>0$ has some support point with $\mathbf p\ne0$, and points at $\mathbf p=0$ in its closed support are limits of nonzero momenta.

Let $f(\mathbf p)$ be the lowest energy at a nonzero momentum in the projection of $\Sigma$. By §4 every axis line through this momentum with nonzero spectator vector is in that projection. On it
$$
                       f(\mathbf p)^2-|\mathbf p|_2^2
$$
is constant. These moves connect every nonzero momentum to $(1,1,1)$. Keep one nonzero coordinate, set each of the other two to one and finally set the first one to one. Each move can also be reversed. Thus the entire punctured space is attained with a single constant $D$. Since $f^2\ge0$ at arbitrarily small nonzero momenta, $D\ge0$. Closure gives the lower bound also at zero momentum and the point $(\sqrt D,0)$ belongs to $\Sigma$. Hence $D=m^2$ and (1) follows.

## 6. A single open-set test

Fix a momentum $\mathbf p_*\ne0$, an open ball $B_*$ about it of radius less than $|\mathbf p_*|_2$, and $v>|\mathbf p_*|_2$. If
$$
             \nu\{0<E<v,\ \mathbf p\in B_*\}=0,
$$
then either the reading has no positive-energy weight or its lower edge obeys $m\ge\sqrt{v^2-|\mathbf p_*|_2^2}$. This conclusion follows at a single point by the left inclusion of (1). More sharply one may take the supremum of the bound over $\mathbf p_*\in B_*$ with $|\mathbf p_*|_2<v$. In particular, a common such exclusion on a dense set of generating readings implies the same lower bound on the positive-energy spectrum of their reconstructed Hilbert space, by continuity of spectral projections. Existence of that reconstruction and the density statement are separate hypotheses.

Conversely, if thresholds over the readings approach zero then the union of their closed supports must approach the light cone at **every** nonzero momentum. The conclusion is stronger than a bound only on the size of the spectral weight at low energies. It does not show that a neighborhood of a single lightlike momentum is empty. Such an exclusion for the Wilson law is precisely an unresolved dynamical step.

