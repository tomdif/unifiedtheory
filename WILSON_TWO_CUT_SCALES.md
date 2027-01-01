# Two opposite-cut costs at one physical scale

[Average cut test](WILSON_AVERAGE_CUT.md) · [Three-clock seed A216](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md) · [Finite checks](scripts/wilson_two_cut_scales.py) · [Record](data/wilson_two_cut_scales.json)

Two rectangular geometries at **one common short side** suffice. The first cost may have any finite upper bound. The second cost need only be sublinear in the long aspect, with arbitrarily slow convergence along an arbitrarily sparse sequence of sizes. There is no estimate to supply at intervening spatial scales. The proof works at the finite Wilson cutoff and selects a three-clock seed before passing to field limits. The required cost bounds on the refining Wilson laws remain open.

The [one-clock reduction](WILSON_THIN_CLOCK.md) supplies both bounds from a single trace estimate on a cube when its relative time period is sufficiently small.

## 1. Input and scope

Use the ordinary periodic four-dimensional isotropic $SU(2)$ Wilson integral $Z$ with probability Haar and all sectors. On each reference of physical side $P$ and mesh $D$ ticks per physical unit, hold the **actual bare coefficient** fixed for every auxiliary shape. For $n$ a multiple of four, $n\ge8$, and integer $m\ge1$ set
$$
 C_n(m)=\log Z(n/2,n,n,mn)-\tfrac12\log Z(n,n,n,mn).
$$
The opposite cuts are at $0,n/4$ on the **time-$n/2$** ring with spectators $n,n,mn$. Increasing $m$ lengthens a spectator. The complete spatial link records on these cuts have joint law $q$, with marginals $q_1,q_2$. By [the square-root kernel formula and information bounds](WILSON_AVERAGE_CUT.md#1-what-to-measure),
$$
  0\le C_n(m)=-2\log\|\sqrt{q}\|_{S_4}
     \le\min\{I(q),-2\log(1-\mathrm{TV}(q,q_1\otimes q_2))\}.
$$
Here $\sqrt q$ denotes the kernel obtained by taking the pointwise square root of the joint density in product Haar, and $I$ is in nats. Either upper bound can be used independently on either box.

For each index $j$ choose $n=n_j$ with $n_j/D$ tending to a fixed positive finite physical length $L_j$ and integers $m=m_j\ge2$ tending to infinity independent of the cutoff. Take $\mathcal U=\limsup_{P\to\infty}\limsup_{D\to\infty}$ at fixed $j$ on the field extraction, or the corresponding upper limit on a single sequence. A sufficient condition under §3 is
$$
 \boxed{\displaystyle
  \sup_j\mathcal U C_{n_j}(1)<\infty,\qquad
  \liminf_{j\to\infty}\mathcal U\frac{C_{n_j}(m_j)}{m_j}=0 .}       \tag{1}
$$
It suffices to have both bounds on a common subsequence. No particular spacing of the $L_j$ or relation between $m_j$ and $L_j$ is required. For instance the overlap $1-\mathrm{TV}$ may be bounded below by a fixed positive constant on the first box and by $\exp[-o(m_j)]$ on the second. Section 2 gives a test using a single fixed $j$ once the tolerance is specified.

## 2. A finite loss estimate

Write $p(\ell)=\log Z(\ell)/V(\ell)$, with $V$ the product of the four periods. The [positive transfer on every axis](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods) gives monotonic decrease of $p$ and separate convexity of $\log Z$ at integer periods. For fixed $n,m$ subtract the reference value
$$
 p_* = p(mn,n,n,n),\qquad A(\ell)=\log Z(\ell)-V(\ell)p_* .
$$

**Monotonicity of the residual.** If the spectator triple $X$ has each side at least $n$, write $v$ for its volume and $\rho_X$ for the largest transfer eigenvalue. In Perron units $z_X(t)=\sum_a(\lambda_a/\rho_X)^t$ is nonincreasing and at least one. Hence
$$
 \frac{\log\rho_X}{v}\le p(mn,X)\le p_*,
 \qquad A(t,X)=\log z_X(t)+t(\log\rho_X-vp_*).
$$
Thus $A$ is nonincreasing in $t$ for these spectators, even when $A$ is negative. Axes can be exchanged at every step.

Let $K\ge1$ be an integer, $r=2^K$, $n_i=2^i n$ and $A_i=A(n_i,n_i,n_i,n_i)$. Write $F_i(t)=A(tn_i,n_i,n_i,n_i)$ for the integral clocks used below. Put
$$
 Y_i=2F_i(1/2)-A_i,\qquad
 \Theta_i=F_i(1/2)+F_i(3/2)-2A_i .
$$
The subtractions cancel exactly. Both quantities are nonnegative. At the starting side $0\le A_0\le Y_0=2C_n(1)$, by monotonicity of $p$ for the lower bound and $F_0(1/2)\ge A_0$ for the upper bound. For $1\le i\le K$, start with the previous cube, enlarge three directions and then lengthen the remaining clock. This gives
$$
 A_{i-1}\ge F_i(1/2)\ge A_i\ge F_i(3/2),\qquad
 \max\{\Theta_i,Y_i-A_0\}\le A_{i-1}-A_i.                         \tag{2}
$$

**Bounding the last value.** For $m\ge r$ keep the clock $mn$ and extend each spatial side from $n$ to $rn$ in turn. Denote the pressures after $s$ changes by $q_s$, $q_0=p_*$, and set $u=p(mn,n,n,n/2)$. At change $s$ let $q^-$ use $n/2$ on the changing axis with the same spectators. The chord for $\log Z$ at $n$ between $n/2$ and $rn$, divided by volume, gives
$$
 (2r-1)q_{s-1}\le(r-1)q^-+r q_s,\qquad q^-\le u .
$$
Consequently $u-q_s\le(2-1/r)(u-q_{s-1})$. Since $n^4(u-p_*)=2 C_n(m)/m$, and shortening the final clock from $mn$ to $rn$ only raises the pressure,
$$
 -A_K\le r^4 n^4(p_*-q_3)
       \le r^4\,2[(2-1/r)^3-1]\frac{C_n(m)}m
       \le14\,16^K\frac{C_n(m)}m .                                 \tag{3}
$$
The residual $A$ decreases on enlargement in (2), and the **per-site** pressure increases on shortening in (3).

Sum (2) over $1\le i\le K$ and use (3). For some such $i$,
$$
 \boxed{\displaystyle
     Y_i\le 2C_n(1)+\eta,\qquad \Theta_i\le\eta,\qquad
     \eta=\frac{2C_n(1)+14\,16^K C_n(m)/m}{K}.}                    \tag{4}
$$
This is a finite inequality with $m\ge2^K$. No bulk limit, rectangular extraction or spectral comparison between different spatial triples is required.

## 3. Choosing the reference scale before refinement

Take $M$ strictly greater than $2\sup_j\mathcal U C_{n_j}(1)$ in (1), and $B=\lceil\exp(M+1)\rceil$. Use the common constants $\epsilon,c,n_*$ from [K1381–82](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_seed.md) for $1\le k\le B$ at aspect bound $\max(8,B+1)$. Fix $0<e<1/6$ with $3e\le\epsilon$. Choose $K$ so large that
$$
    (M+1)/K\le\min\{1,\log(1+e^2/B^3)\}.
$$
Now fix one $j$ with $m_j\ge2^K$ and $14\,16^K\mathcal U(C_{n_j}(m_j)/m_j)<1$. Eventually both $2C_n(1)\le M$ and $14\,16^K C_n(m)/m\le1$ hold. By (4) the selected $n_i$ satisfies
$$
  Y_i\le\log B,\quad \Theta_i\le\log(1+e^2/B^3),\quad
  n_*\le n_i\le U D
$$
for a fixed finite $U$ such as $2^{K+1}L_j$. The index $i$ may depend on the fine reference. This is [A216](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md). The size $U$ need not be practical.

Assume that finite propagation argument and the [A199 field hypotheses](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/finite_rank.md#1-inputs-at-the-actual-large-volume), including common limits of bounded cylinder approximations, separated-copy and translation estimates, continuity away from coincidences, reconstruction with a nonnegative Hamiltonian $H$ and the required density of words and smearings. Then [A217](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md#2-proof-and-tolerances) gives
$$
      \dim E_H([0,c/U))\mathcal H\le B^2 .
$$
This separates zero from the positive spectrum by some positive amount. With the additional covariance and spectrum assumptions of A200 or the two-direction variant there, $(0,c/U)$ itself has zero spectral projection. This conclusion permits multiple vacua. All uses of the companion propagation and field results are conditional.

## 4. What the long cut measures

Here all infinite-period limits are at one fixed finite-cutoff coefficient. Let $p_s$ denote the pressure with $s$ specified finite periods and all others tending to infinity, and $f=p_0$. They exist as infima by monotonicity and the uniform bound on the action per site at fixed coefficient. Define
$$
 X_n=n^4[p(n,n,n,n)-f],\qquad c_n=n^4[p_3(n,n,n)-f],\qquad
 B_n(m)=n^4[p(mn,n,n,n)-f].
$$
The quantity $c_n$ is the dimensionless vacuum correction. For every $m\ge2$,
$$
 0\le c_n\le B_n(m)
    \le\min\left\{c_n+\frac{X_n-c_n}{m},
                      \frac{14C_n(m)}{m-1}\right\},\qquad
 X_n\le 2C_n(1)+c_n .                                               \tag{5}
$$
Indeed $B_n(m)=c_n+m^{-1}\log z_{(n,n,n)}(mn)$ and $X_n-c_n=\log z_{(n,n,n)}(n)$. The latter is at most $2C_n(1)$ by monotonicity of $z$ between the half and whole clocks.

For the second upper bound in (5), perform the same three spatial changes as in §2 with arbitrary integer $r$ tending to infinity, keeping the original time $mn$. The chord step does not require $m\ge r$. We omit the subsequent shortening of time and get
$$
  n^4[p(mn,n,n,n)-p_1(mn)]\le 14 C_n(m)/m .
$$
It remains to control the pressure with only one finite period. For every finite spectator triple $X$ of volume $v$, let $p(\infty,X)=\log\rho_X/v$. The exact comparison is
$$
 m[p(mn,X)-p(\infty,X)]
   =\frac{\log z_X(mn)}{nv}
   \le\frac{\log z_X(n)}{nv}=p(n,X)-p(\infty,X).
$$
On sending the three spectator lengths to infinity, $p(\infty,X)\to f$ since the successive infima commute. Thus
$$
 m n^4[p_1(mn)-f]\le n^4[p_1(n)-f]\le c_n\le B_n(m).
$$
Adding the two comparisons gives $(m-1)B_n(m)\le14 C_n(m)$, proving (5). There is no uniform-in-cutoff interchange of limits in this argument.

**Equivalent pressures up to shifting the chosen side.** The existence of a sequence satisfying (1) is equivalent to the existence of one with $\sup_j\mathcal U X_{n_j}<\infty$ and $\liminf_j\mathcal U c_{n_j}=0$. For the forward direction pass to a subsequence attaining the second bound in (1) and apply (5). In reverse, choose $m_j\to\infty$ and use
$$
  \frac{C_{2n}(m)}{m}
       \le 8 n^4[p(2mn,2n,2n,n)-f]\le8 B_n(m)
$$
for $m=m_j$ and for $m=1$. This follows by dropping the nonnegative excess pressure of the larger box and using monotonicity. The shift $n\mapsto2n$ keeps the shortened side at least $n$.

One can eliminate the bulk also in this pressure formulation. Write
$$
 \delta_n(m)=\frac{\log Z(mn,n,n,n)}m
        -\frac{\log Z(2mn,2n,2n,2n)}{16m}.
$$
Then $B_n(m)\le16\delta_n(m)\le16 B_n(m)$. To see the first inequality start at the doubled rectangle $2\ell$ with $\ell=(mn,n,n,n)$ and send one side at a time to infinity. For each step the same chord as above, now at the current side between its half and an arbitrarily large multiple, bounds the pressure drop by the difference between the half-side pressure and the current pressure. The former is at most $p(\ell)$ by monotonicity. This remains true with any previous periods infinite by taking limits from finite spectators. The difference from $p(\ell)$ therefore grows by at most a factor two at each of four steps. Hence $p(\ell)-f\le16[p(\ell)-p(2\ell)]$. In particular one may use a bounded $16\delta_n(1)$ and a vanishing $\delta_n(m)$ along a common sparse subsequence.

**Two long aspects.** A further sufficient variant takes integer $a_j\ge2$ in place of aspect one, even allowing $a_j\to\infty$. Require $\sup_j\mathcal U C_n(a_j)<\infty$ and $\liminf_j\mathcal U[a_j^4 C_n(m_j)/(m_j-1)]=0$. With $a=a_j$, the bulk-subtracted log partition increases by at most $c_n/n^4$ times the added volume when enlarging the three sides of $(an,n,n,n)$ to $an$. This follows from the residual monotonicity proof with $p_*=p_3(n,n,n)$, since $\log\rho_X/v=p_3(X)\le p_3(n,n,n)$ for every spectator triple there. Consequently
$$
  X_{an}\le a B_n(a)+(a^4-a)c_n
       \le \frac{14a}{a-1} C_n(a)+(a^4-a)c_n,\qquad
  c_{an}\le a^4 c_n .
$$
By (5), along a subsequence the excess $X_{an}$ stays bounded and $c_{an}$ tends to zero in the prescribed upper limits. The preceding equivalence applies. This shows explicitly the extra cost of letting the first aspect grow.

## 5. Controls and limitations

For a constant finite multiplicity $Z(\ell)=k\exp[f V(\ell)]$, $C_n(m)=\tfrac12\log k$ at every aspect, $c_n=0$ and $\Theta_i=0$. The test permits any fixed $k$. For the [gapless symmetric power-sum example](WILSON_DYADIC_TEST.md#4-a-gapless-control-with-exactly-the-same-rectangular-symmetry), $X_n$ is independent of size and $c_n$ is a strictly positive constant. The short cost stays bounded, but (5) forces $C_n(m)/m\ge(1-1/m)c_n/14$. Thus the required long-box input cannot follow just from axis symmetry, positive spectra and a uniform cube bound.

Under the [unconstrained adjoint comparison](WILSON_AVERAGE_CUT.md#4-two-other-ways-of-testing-1) the additive errors on each cost are bounded by $\tfrac32\log 8+1548mn^4\exp[-b(k+1)/512]$ with range parameter $k$ as there. If $b\ge\kappa\log D$ and $k+1>2048/\kappa$, the exponential term tends to zero at every fixed $j$. The bounded remainder is harmless on the first box and vanishes after division by $m_j$ on the second as $j\to\infty$. This transfers the test to the corresponding adjoint integrals under those hypotheses. It supplies no bound on their actual values.

Run `python3 -B scripts/wilson_two_cut_scales.py` to reproduce the [record](data/wilson_two_cut_scales.json). These are finite arithmetic and synthetic transfer checks. They do not evaluate a weak-coupling Wilson integral or establish the field or propagation inputs.
