# The full thermal trace from single-link predictions in alternating time sweeps

31 December 2026 · Finite proof for review · [Two-strip report](wilson_swarm/results/transfer-20261231T214725855047Z.md) · [Pinned predictions](WILSON_CUBE_CHANNELS.md) · [Parity sweeps](WILSON_TEMPORAL_HEAT_SWEEP.md) · [Wilson face bound](WILSON_FACE_LAPLACE_ORDER.md)

A [Gaussian observation on the full initial cut](WILSON_DYNAMICS_SPECTRUM.md) permits a different spectral test with bounded total weight per spatial link.

## 1. A reduction with no unknown earlier trace

Use the ordinary periodic four-dimensional pure $SU(2)$ Wilson law at coefficient $b>0$ multiplying the plaquette half-trace, with time period $N=2m$ ticks and spatial side $n\asymp N$. Use all electric sectors. Let $X_t$ be the complete spatial cut, $Y=X_m$, $Q$ the gauge-projected transfer in Perron units, and $Z=\operatorname{Tr}Q^N$.

There is a list of $2n^3-2$ individual spatial links at time zero with preceding links held fixed in their true law. For each link $e$ let $\sigma_e$ be the nonnegative spectral measure in §3 of one normalized link density in a two-parity conditional sweep. With $k=\lfloor(m-1)/2\rfloor$, define
$$
 \mathcal L_k(\sigma)=
 \inf_{\deg p\le k,\ p(1)=1}\int_0^1 |p(x)|^2\,d\sigma(x) .
$$
These are ordinary real polynomials. For all sufficiently large $N$, with constants independent of $b$,
$$
 \boxed{\displaystyle
 \log Z\le I_0+C N^{-11}+\sum_e \mathcal L_k(\sigma_e),
 \qquad \sum_e \sigma_e([0,1])\le C n^3(1+\log N)^{3/2}.}             \tag{1}
$$
Here $I_0$ is the mutual information of three straight winding holonomies and $Y$. In particular
$$
             I_0\le C e^{-c n/(1+b)}\qquad(n\ge 2(1+b),\ n\ge8).    \tag{2}
$$
If desired, for **all** $b$ one may instead add the three winding links to the list with no truncation, put $I_0=0$, and add $C(1+b)^{3/2}$ to the total spectral mass bound.

Consequently, for any fixed $\gamma>3$, writing $\lambda=(\gamma\log N/N)^2$, one has
$$
 \boxed{\displaystyle
 \log Z\le I_0+\sum_e\sigma_e((1-\lambda,1))
                +O\big(N^{3-\gamma}(\log N)^{3/2}+N^{-11}\big).}     \tag{3}
$$
Here (3) uses the first list. This removes all faster modes unconditionally. In particular if $n/(1+b)\to\infty$ and $n=3N$ with $6\mid N$ as in the report, a mesh upper limit below $\log 1.36$ for this sum suffices for the $.360$ premise of the [third-period comparison, §§6–9](wilson_swarm/results/transfer-20261231T214725855047Z.md). The slower modes are those of the conditional resampling operators. They do not represent physical energies.

The proof starts from complete cuts, so it bypasses the rounding and exchange steps in the two-strip report. The weighted density normalization avoids any lower bound on a pinned link density. The number of required sweep moments is linear in $N$ even though the spectral window shrinks nearly quadratically. The upper estimate on the sum in (3) remains open.

## 2. Ordering the cut and disposing of the winding data

The square root of the joint density of $(X_0,Y)$ under product slice Haar is $Q^m/\sqrt Z$ pointwise, by positivity. Its affinity with the product of the two marginal laws is at most $1/\sqrt Z$ by operator norm and at least $\exp[-I(X_0;Y)/2]$ by Jensen. Therefore
$$
                       \log Z\le I(X_0;Y).                           \tag{4}
$$

Use coordinates $1,2,3$ from $0$ through $n-1$. Reveal first the tree consisting of all nonwrapping 1-links, all nonwrapping 2-links on $x_1=0$, and all nonwrapping 3-links on $x_1=x_2=0$. Reveal the three wrapping links completing the three coordinate circles through the origin. The tree and these edges together have exactly the same information about $Y$ as the three based holonomies. Indeed the tree links and the three products determine this record bijectively. The vertex gauges at time zero with identity at the origin act transitively on the tree links while fixing the products and $Y$. Thus the tree links are independent product Haar even given the products and $Y$.

For (2), on each of the three circles leave free just the straight segment of edges with initial axial coordinate from 2 through $n-3$. Condition on every other link of the spacetime lattice. No two free links occur in a common plaquette, so the three products are conditionally independent and each contains $n-4$ independent factors. A free link has a translated central density proportional to $\exp(r\operatorname{Re}U)$ with $0\le r\le6b$. By [the one-link Bessel estimate §7](WILSON_PERIMETER_HEAT.md#7-from-characters-to-the-heat-law), its Fourier matrix in dimension $l+1$ has norm
$$
              I_{l+1}(r)/I_1(r)\le \exp[-c l/(1+b)] \quad(l\ge1)
$$
with the limiting interpretation at zero. Indeed each successive ratio is at most $\exp[-\operatorname{arsinh}((\nu+1/2)/r)]$ for $\nu\ge1$. Fixed pieces multiply by unitaries. The squared $L^2$ distance of each conditional product density to one is at most
$$
                 \sum_{l\ge1}(l+1)^2 e^{-2cl(n-4)/(1+b)}
                        \le C e^{-c' n/(1+b)}
$$
in the indicated range by matrix Plancherel. The conditional laws need not be central. Relative entropy to Haar is bounded by this squared distance. The three relative entropies add. Their expectation bounds the information about the entire conditioned exterior, which includes $Y$, proving (2).

Order all remaining links so each is the fourth edge of an elementary spatial plaquette with the other three known already. Here are explicit steps.

* On $x_1=0$ propagate the full 3-circle from $x_2=0$ to successive $x_2$ values by nonwrapping 2-links. Propagate the wrapping 2-link along this plane in the 3-direction.
* Propagate all 2- and 3-links including wraps from this plane to successive planes using the nonwrapping 1-links.
* Propagate the wrapping 1-link over the transverse plane along a spanning tree of that plane.

Each propagation uses one square. There are $3n^3-(n^3-1)-3=2n^3-2$ remaining links. For such $e$ denote its preceding list at time zero by $J$, including the tree and winding links. Denote by $S_e(v,J)$ the price $1-\operatorname{Re}U_p$ of the known square when $e$ has value $v$. The chain rule reads
$$
                 I(X_0;Y)= I_0+\sum_e I(U_e;Y\mid J).
$$

## 3. One density in two alternating projections

The marginal law of the entire list of spatial cuts has cyclic density $\prod_t Q(x_t,x_{t+1})/Z$. Let $P_{\rm e}$ denote conditional expectation retaining the even cuts. Let $P_{\rm o}^J$ retain the odd cuts **and** $J$. Form the positive self-adjoint contraction
$$
                 R_J=P_{\rm o}^J P_{\rm e}P_{\rm o}^J
$$
on the space of the odd list and $J$. Each step integrates the other parity independently given its two neighbors, with exactly the stated pins on cut zero when integrating it. For each $e$ let
$$
 \pi(v)=\frac{d\mathcal L(U_e\mid J)}{dv},\quad
 f(v)=\frac{d\mathcal L(U_e\mid X_{-1},X_1,J)}{dv},\quad
 r(v)=\frac{d\mathcal L(U_e\mid Y,J)}{dv}
$$
relative to probability Haar. The density $f$ is also the conditional density given the entire odd list and $J$. Use $T=64\log N$, $B=\{v:bS_e(v,J)\le T\}$ and the Hilbert-valued readings
$$
 F(v)=\mathbf1_B(v)\frac{f(v)-\pi(v)}{\sqrt{\pi(v)}},\qquad
 G(v)=\mathbf1_B(v)\frac{r(v)-\pi(v)}{\sqrt{\pi(v)}} .
$$
The measure $\sigma_e$ is $\langle F,\mathbf1_{dx}(R_J)F\rangle$ with the inner product averaging the ordinary field and integrating $v$. Operators act on the field coordinate. There is no atom at one. In fact the intersection of the two retained spaces consists of the functions of $J$ by equivalence to product Haar at finite volume. Equality of norms for the two projections requires membership in their intersection, and $F$ has mean zero given $J$.

For every $0\le i\le k$,
$$
                      \langle R_J^i F,G\rangle=\|G\|_2^2.            \tag{5}
$$
First, given $X_{-1},X_1,J$, the response of $U_e$ is independent of $Y$ for $m\ge2$, so $\mathbb E[F\mid Y,J]=G$. Each parity integration on the left expands the free time support by at most one, starting with $\{-1,1\}$. A retained pin is never integrated. Before the $a$-th integration the free support is within time distance $a$ of zero. For $a\le 2k\le m-1$ it therefore misses $Y$. If $Y$ is retained, the pairing is unchanged by projection. If it is integrated, conditional independence across the integrated sites means the two test functions use disjoint integrated sites, so again the pairing is unchanged. This proves (5).

It follows that $\|G\|_2^2\le\|p(R_J)F\|_2^2$ for every polynomial in (1), by Cauchy–Schwarz. One may even pick the coefficients as measurable functions of $J$, with $p_J(1)=1$, by the same argument on fibers. Thus the infimum may be taken separately at each prefix in that version. No probability cost is needed for the size of the prefix alphabet.

## 4. The entropy error and total spectral mass

All three densities in §3 are bounded above by $M=C(1+b)^{3/2}$. Indeed condition first on all links other than $e$. The single-link tilt has norm at most $6b$, and on a cap of radius $(1+b)^{-1/2}$ around a maximizer its exponent is within an absolute constant of its maximum. The cap has Haar volume at least $c(1+b)^{-3/2}$. Conditional averaging gives the same upper bound in all three cases.

For fixed $J$, the variable $v$ enters $S_e$ through an isometry of the unit quaternions. Since $1-\operatorname{Re}U=|1-U|^2/2$, the Haar volume satisfies
$$
                  M\,|\{v:bS_e(v,J)\le u\}|\le C(1+u)^{3/2}.
$$
This follows from the cap volume for $b\ge1$ and the total volume for $b<1$. Thus
$$
     \sigma_e([0,1])=\mathbb E\int_B
                 \frac{\mathbb E[f(v)^2\mid J]-\pi(v)^2}{\pi(v)}\,dv
               \le M\,\mathbb E|B|\le C(1+T)^{3/2}.                 \tag{6}
$$
This step uses $f^2\le Mf$ together with the exact conditional mean. A minimum pinned density would be too expensive at large $b$.

For the mutual information use the integrand $r\log(r/\pi)-r+\pi$. On $B$ it is at most $(r-\pi)^2/\pi$. On a shell $D_l=\{l\le bS_e<l+1\}\setminus B$, its conditional expectation given $J$ is at most $\pi\log(M/\pi)$. With $a_l=\mathbb E\int_{D_l}\pi\,dv$, Jensen in the joint measure of $J,v$ bounds the shell contribution by
$$
              a_l\log\frac{C(l+2)^{3/2}}{a_l}.
$$
A zero mass costs zero. By the [simultaneous Wilson face estimate (1)](WILSON_FACE_LAPLACE_ORDER.md#1-bound) applied to this one face with $u=1/4$, $a_l\le 2^{3/4}e^{-l/4}$. This estimate is unconditional. Increasing $C$ makes the last entropy bound increasing in $a_l\in[0,1]$. Summing for $l\ge\lfloor T\rfloor$ gives
$$
                I(U_e;Y\mid J)
                 \le\|G\|_2^2+C(1+T)e^{-T/4}.                      \tag{7}
$$
The shell loss summed over all links is $O(N^{-13}\log N)$. Together (4)–(7) prove (1). For the variant including the three initial winding links use $B=SU(2)$ on them, giving no shell error and mass at most $M$ each.

## 5. Which part of the conditional dynamics still matters?

For $0<\lambda<1$ the admissible polynomial
$$
          p(x)=\frac{T_k(2x/(1-\lambda)-1)}
                      {T_k((1+\lambda)/(1-\lambda))}
$$
uses the first-kind Chebyshev polynomial. It has modulus at most one throughout $[0,1]$ and at most $2e^{-2k\sqrt{\lambda}}$ on $[0,1-\lambda]$ since $\operatorname{arcosh}((1+\lambda)/(1-\lambda))=2\operatorname{artanh}\sqrt\lambda$. Use (6) and $4k=N-O(1)$ to get (3).

The optimal polynomial can be substantially better if the slow weight is concentrated on a few isolated values. In fact define $M^{(e)}_{ij}=\langle F,R_J^{i+j}F\rangle$ for $0\le i,j\le k$. Then the scalar minimization in (1) is
$$
           \mathcal L_k(\sigma_e)=
                  \min_{\mathbf 1^\top c=1} c^\top M^{(e)}c .
$$
The entries are autocorrelations in the stationary conditional sweep. The matrix is positive semidefinite. For a nonsingular matrix the value is $1/(\mathbf1^\top (M^{(e)})^{-1}\mathbf1)$. In a singular case retain the stated minimum. If there are at most $k$ support points, annihilate all of them since none is one. More generally for any set of at most $r<k$ isolated atoms $x_a<1$ one can first multiply by $\prod_a(x-x_a)/(1-x_a)$ and apply any degree $k-r$ bound to the remaining measure weighted by the square of this product. This explicitly records the cost on the other modes. Discarding arbitrary slow atoms without such a cost would be unjustified.

A separate sufficient estimate uses no sharp cutoff in rate. For $l=\lfloor k/2\rfloor+1$ and $\theta=\arccos(2x-1)$ use the square of the normalized Fejér polynomial
$$
             p(x)=\left(\frac{\sin(l\theta/2)}
                                    {l\sin(\theta/2)}\right)^4 .
$$
It has degree $2(l-1)$ and $p(1)=1$. Thus
$$
   \log Z\le I_0+C N^{-11}+
      \sum_e\int_0^1 \min\{1,[l^2(1-x)]^{-4}\}\,d\sigma_e(x).       \tag{8}
$$
For example a bound $\sum_e\sigma_e([1-u,1])\le C n^3(1+\log N)^{3/2} u^{3/2+\epsilon}$ for all $l^{-2}\le u\le1$, for any fixed $0<\epsilon<1$, would make the right side minus $I_0$ vanish. Split into the first interval and dyadic shells in $1-x$ starting at $l^{-2}$. The shell ratio is $2^{3/2+\epsilon-4}<1$, and the first bound costs $O(N^{-2\epsilon}(1+\log N)^{3/2})$.

The remaining requirements concern only the responses of the individual links with their **actual** preceding pins. Rates and conditional laws change with these pins. Controlling an additional conditioning on entire local box exteriors could leave slow functions of those exteriors and would not suffice. No estimate here proves the needed smallness of the surviving sum for refining Wilson tori or constructs the continuum field.

## 6. Isolated slow modes and a necessary alternative for a nonvanishing trace excess

There is a quantitative consequence of choosing the polynomial **after** specifying the prefix. Fix $0<a<1$, $0<b_*<1-a$ and set
$$
       u=N^{-2a},\qquad v=e^{-N^{b_*}},\qquad
       r_*=\lfloor N^{1-a-b_*}/8\rfloor .
$$
Use the spectral measure of the same $F$ at the fixed value of $J$ under conditional probability. Call that prefix exceptional for $e$ if the measure has **any** mass in $(1-v,1)$ or its restriction to $(1-u,1)$ has more than $r_*$ distinct support points. Here $v<u$ for large $N$. The support is that of the restriction, within the open interval. These are measurable tests, since positive mass on finitely many disjoint rational intervals detects the number of support points. Write $\beta_e$ for the probability of an exceptional prefix.

Then
$$
 \boxed{\displaystyle
       \log Z\le I_0+C N^{-11}
                   +C(1+\log N)^{3/2}\sum_e\beta_e.}                \tag{9}
$$
For a nonexceptional prefix let $x_1,\ldots,x_d$ be the support points in $(1-u,1)$, with $d\le r_*$. In §3 use the product of the $d$ annihilating factors above and the degree $k-d$ Chebyshev polynomial for cutoff $u$. The product of the annihilating factors has modulus at most $v^{-d}$ on $[0,1]$. The full polynomial vanishes at every slow point, and on the remaining interval its modulus is at most
$$
            2\exp(d N^{b_*}-2(k-d)N^{-a})
                       \le 2\exp(-N^{1-a}/4)
$$
for sufficiently large $N$. At each exceptional prefix use the constant polynomial one. Inequality (6) holds at fixed $J$ before its outer expectation, so the squared norms summed on these prefixes cost at most $C(1+\log N)^{3/2}\sum_e\beta_e$. On the others the exponential error beats every power. One can equally apply the polynomial inequality pointwise at almost every prefix without a selection issue by taking a countable dense list of coefficient vectors in the affine space $p(1)=1$.

For example take $a=b_*=1/3$. Along any sequence with $n/(1+b)\to\infty$ and $\log Z$ bounded below by a positive constant, some edge has exceptional prefix probability at least $c n^{-3}(1+\log N)^{-3/2}$. On these prefixes the response sees a mode within $e^{-N^{1/3}}$ of one, or more than $\lfloor N^{1/3}/8\rfloor$ distinct values within $N^{-2/3}$ of one. This assertion concerns only the stated single-link spectral measure. It has no converse. As a practical matter moment inversion near one can be ill-conditioned.

For a finite algebra check of (5), a positive three-state transfer was generated as $K=AA^\top+.49I$ from independent unit-interval entries with NumPy generator seed 5141, advancing once per $m=3,\ldots,7$. Pin the state at zero to the subset $\{0,1\}$ and use the normalized response of the event that this state is zero. Enumerate odd and even lists with weights $\prod_j K(O_j,E_j)K(O_j,E_{j+1})$, keeping $E_0$ in the pinned subset. Alternately averaging those rows and columns verified (5) for every $i\le k$, for both parities of $m$, with absolute residual below $10^{-15}$. This checks the support and projection algebra on finite examples. It gives no numerical estimate on Wilson theory.
