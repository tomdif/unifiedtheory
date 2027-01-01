# Low-energy spectral weight from one Wilson information increment

Research note · [Wilson overview](WILSON_MASS_GAP_PROGRESS.md) · [Finite checks](scripts/wilson_fixed_clock.py) · [Lean](UnifiedTheory/Audit/WilsonFixedClock.lean)

The [paired reflection argument](WILSON_REFLECTED_INCREMENT.md) sharpens (1)–(2) for fixed bands and adds a quantile test with a spatial ergodicity assumption.

The [companion increment test D249](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md) takes the physical clock $q$ proportional to $\log P$ on a torus of physical side $P$. Here the spacing of the observations can be chosen independently of $P$. This allows the volume limit **at fixed clock** and gives a quantitative bound on the weight of each positive-energy interval. The main changes are a simultaneous complex translation estimate and a time filter whose response stays bounded below as its order grows.

**Status.** This is a conditional analytic result for ordinary isotropic four-dimensional $SU(2)$ Wilson weights. It uses the single-reference pressure and complex translation inputs specified below. The exponential rate required of the Wilson increment remains open.

## 1. A bound at one clock

Use $D$ ticks per physical unit, $s=PD\in4\mathbb N$, and the actual bare coefficient at each cutoff and volume. Let $X_j$ denote the complete spatial cut at tick $j$. Use nats and put
$$
 j_{P,D}(q)=P^{-3} I(X_0;X_{qD}\mid X_{(q+1)D}),\qquad
 j_P(q)=\limsup_{D\to\infty} j_{P,D}(q).
$$
All three cuts belong to the original cube. Choose a real reading $|F|\le1$ in a fixed patch at positive times at most $w$, with $w\ge1$ also bounding the spatial radius. It may vary with $P,D$. Let $\theta$ be time reflection at zero. Use the positive finite measure from [D256](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#3-from-varying-differences-to-a-fixed-spectral-interval),
$$
 c_F(t)=\mathbb E[(\theta F)\tau_t F]=\int e^{-tE}\,d\nu_{P,D}(E).
$$
The energies here are *signed differences* of two transfer energies in physical units, and $\nu_{P,D}(\mathbb R)\le1$.

Assume the single-reference pressure bound of [D34](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md) uniformly along the extraction, and the analytic inputs in §2. For $0<u<v$ and $A>0$, there are finite constants $C,q_0$ depending on $u,A,w$ and the reference bounds such that for integer $q\ge q_0$ and $P\ge C q^2\log^2(2q)$,
$$
 \boxed{
 \limsup_{D\to\infty}\nu_{P,D}([u,v])
 \ \le\ C e^{qv}\big[e^{-Aq}+q^4\log^3(2q)\sqrt{j_P(q)}\big].
 }                                                              \tag{1}
$$
This estimate holds with the same mesh subsequence on both sides. Equivalently one may keep $\sqrt{j_{P,D}}$ inside the comparison before the mesh limit, with an additive error tending to zero at fixed $P,q$.

For example if the left side stays above $\rho>0$ along a sequence in this range, choosing $A>v$ gives, for large $q$,
$$
 j_P(q)\ \ge\ c\rho^2 q^{-8}\log^{-6}(2q)e^{-2qv}.              \tag{2}
$$
Here the sequence must satisfy the size threshold for the chosen $A$. There is no loss of a power of the physical side. The dependence on $u$ matters, so the claim excludes no state at zero.

## 2. Simultaneous complex translations at fixed spacing

Use the spatial grid of spacing $4d$, $\lfloor P/(4d)\rfloor$ sites on each axis. Take $P\ge C_0 d$ for a sufficiently large constant. In this section $J$ is any nonempty subset of sites. For each $i\in J$ take a mark of modulus at most one within space and time radius $h$ of its site on the central layer. Assume
$$
                  d\ge C_1 h\log^2(2d),\qquad h\ge1 .
$$
For large $d$, every mesh sequence has a further extraction with a jointly analytic limiting pairing of these marks at independent time shifts, satisfying
$$
 {\cal G}(z)=\lim\mathbb E\prod_{i\in J}\tau_{z_i} F_i
       \ \text{on the real grid in the limit},\qquad
 \sup_{|z_i|\le h}|{\cal G}(z)|\le \exp(|J|).                     \tag{3}
$$
We only require the weaker product bound shown here, in contrast to the constant two of [D240](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/many.md). Its advantage is that $P$ has no upper bound at fixed $d$. In particular an error for each coefficient can be charged to the number of marks in *that coefficient*.

### Analytic inputs and the vertices

Use [D241–242](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/many.md#1-a-first-bound-in-the-full-product) up to the product bound, retaining its factor $|J|d^4$ in the logarithm. To specify the uniformity needed here, the input is holomorphy on $|z_i|<r d$ with log modulus at most $C|J|d^4$ and agreement for rounded real lists. It uses [K905](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_pulses.md) with support radius small compared with the cell size, as in D241. The row count on each axis is at most $P/(4d)$ apart from rounding. With $m=2\lceil P/(2d)\rceil$ and tick length $2\lfloor PD/(2m)\rfloor$, the physical cell size differs from $d$ by relative $O(d/P)+o_D(1)$. The fractional mark positions can be chosen relative to the actual cell. Each occupied row fits and there are fewer than $m$ occupied rows. Thus the shortening and the Cauchy estimate of D242 still use one fixed power per mark. All lists are finite at each fixed $P$ and the mesh limit is first.

Put $U=B h\log(2d)$ with $B$ a sufficiently large absolute constant. At vertices $z_i=x_i+i\epsilon_i h$ with $|x_i|\le 2U$ and $\epsilon_i\in\{-1,1\}$, use
$$
                   G(v)={\cal G}((x_i+\epsilon_i v)_i).
$$
On the vertical sides $\Re v=\pm 4U$ of the rectangle $|\Im v|\le rd/4$, the two groups have separated time supports. By the [two-strip estimate GBR857](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/entropy_plane.md#6-one-sided-complex-translation-bound) and the identity theorem, $|G|\le1$ there. Each group is one bounded reading of width at most $4U+2h$. The spare gap allows padding to widths between $5U$ and $6U$ with even Schatten exponents since $P/U$ is large. If one group is empty use translation invariance. Agreement can first be checked for a countable dense set and then extended as in D243. The horizontal sides cost at most $C|J|d^4$ in the logarithm. The same rectangle majorant as in [D243](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/many.md#2-the-vertices-in-the-imaginary-directions) therefore gives
$$
                  \log|G(ih)|\le C |J| d^4 e^{-c d/U}
                                      \le |J|/2 .                 \tag{4}
$$
Choose $C_1$ sufficiently large after $B$.

### A single analytic disc for all coordinates

Fix a target $x_i+i y_i$ with $|x_i|,|y_i|\le h$. On the unit circle with normalized arclength, take consecutive arcs of lengths $2^{-1},2^{-2},\ldots,2^{-k}$ and a remaining arc of length $2^{-k}$, where $k=\lceil 10\log_2 d\rceil$ and $\tau=2^{-k}$. For every $i$ independently, put signs on the first $k$ arcs using the first $k$ binary digits of $(1+y_i/h)/2$ to indicate the positive arcs. Split the last arc as needed to make the positive measure exact. For a fraction of one use all positive signs. Denote this sign function by $\epsilon_i(t)$. The same $k+1$ arc endpoints suffice for all coordinates outside the short last arc.

For $|\zeta|<1$ let
$$
 Z_i(\zeta)=x_i+i h\int_0^1\epsilon_i(t)
                \frac{e^{2\pi it}+\zeta}{e^{2\pi it}-\zeta}\,dt .
$$
Then $Z_i(0)=x_i+i y_i$ and $|\Im Z_i|\le h$. Remove from the open disc the closed Euclidean $\tau$-neighborhood of the common endpoints and of the last arc. Use the component containing zero. Throughout it
$$
                |\Re Z_i|\le h+C h\log(2/\tau)\le 2U.
$$
Indeed for $1-|\zeta|\ge\tau/2$ integrate the absolute kernel bound. Otherwise subtract the sign at the nearest radial point, which is constant on a boundary interval of length at least $c\tau$ on either side. Its constant integral makes no real contribution after multiplication by $i$. The remaining kernel is bounded in integral by $C\log(2/\tau)$. These estimates also hold on the interior boundary by continuity. At each remaining circular boundary point the analytic functions extend locally with $\Im Z_i=\pm h$ by the same subtraction.

For clarity, let $H$ be the Poisson integral of the indicator of boundary arcs enlarged to distance $B'\tau$ from the removed endpoints and last arc, with $B'$ a large absolute constant. Then $H(0)\le C(k+1)\tau$ and $H\ge1/2$ along the removed interior boundary. For the latter, radial depth is at most $\tau$ and the outside Poisson tail is bounded by $C/B'$ by integrating $C\tau/t^2$ past distance $(B'-2)\tau$ from the radial point. Hence
$$
 \log|{\cal G}((Z_i(\zeta))_i)|\le |J|/2+2C |J| d^4 H(\zeta)
$$
by the subharmonic maximum principle, using (4) on the retained circle and the coarse input on the interior boundary. At zero the last term is at most $|J|/2$ for large $d$. This proves (3). The common exceptional set has size $O(\tau\log d)$ even if the number of distinct desired imaginary coordinates is much larger than $d$.

## 3. An order-$n$ filter with a fixed response

For $n\ge2$ use integer nodes and weights
$$
 {\cal A}_n=\{0,1\}\cup\{4j^2:1\le j\le n-1\},\quad
 w_0=1,\qquad w_a=-\!\!\prod_{b\in{\cal A}_n\setminus\{0,a\}}\frac{b}{b-a}
 \quad(a>0),\qquad p(z)=\tfrac14\sum_a w_a z^a .
$$
Lagrange interpolation of degree below $n$ at zero from the $n$ positive nodes gives $\sum_a w_a a^k=0$ for $0\le k<n$, using the constant polynomial for $k=0$. Equivalently $p(z)=(1-z)^n Q(z)$. For $N=n-1$ the product factors give
$$
 |w_1|=\prod_{j=1}^N\left(1+\frac1{4j^2-1}\right)< e^{1/2},
 \qquad w_{4j^2}=\frac{2(-1)^j(N!)^2}{(1-4j^2)(N-j)!(N+j)!}.
$$
In fact $\sum_{j\ge1}1/(4j^2-1)=1/2$ by telescoping, and the factorial ratio is at most one. Thus $\sum_{a>0}|w_a|\le3$ and
$$
 \|p\|_1\le1,\qquad p(z)\ge 1/8\ \ (0\le z\le1/6),\qquad
 \|Q\|_1\le {m+n\choose n}\le(14n)^n,\qquad m=\max{\cal A}_n .     \tag{5}
$$
The norms are absolute coefficient sums. For the quotient bound, use $(1-z)^{-n}$ through degree $m$ and $m\le4n^2$. The degree of $Q$ is $m-n$. Choose an integer $\sigma>1+1/u$, rounded to even ticks at finite mesh. Then $p(e^{-2\sigma E})\ge1/8$ for $E\ge u$ at all sufficiently fine meshes, including the rounding. The private signs below use the bounded observation $B=p(\tau_{2\sigma})F$.

### The reflected conditional estimate

Set $L=1024n$. Use a physical integer $l=q+\lceil16(m+nL)\sigma+4w\rceil$ and the two cuts $C=(X_{lD-s/2},X_{lD})$, requiring $l<P/4$. On a spatial grid as in §2 take signs $U_i$ with conditional means $\theta B_i$ and independent private randomization. Use
$$
 h=16(l+w+nL\sigma),\qquad d=\lceil C_2 h\log^2(2h)\rceil
$$
with $C_2$ large enough for §2. For $M=\lfloor P/(4d)\rfloor^3$, we claim
$$
 \limsup_D\left(\log2-\frac{H(U\mid C)}M\right)\le
     \xi_n,\qquad
 \xi_n=e(10nL)\left(\frac{70n}{L}\right)^{2n}.                 \tag{6}
$$
The following details extend the equal-step difference argument of [D246–248](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/conditional.md). All conditional expectations are taken at finite mesh.

Take $\chi$ equal to the convolution of the integer interval indicator $[-2nL,2m]$ with $2n$ uniform probabilities on $\{0,\ldots,L-1\}$. It equals one on $[0,2m]$, vanishes off $[-2nL,2m+2nL]$ and has differences of order $j\le2n$ bounded by $(2/L)^j$, by putting one difference on each of $j$ distinct factors. Fix a nonempty subset $S$ and form the finitely supported $L^2(C)$-valued array
$$
 v(\boldsymbol t)=\left(\prod_{i\in S}\chi(t_i)\right)
       \mathbb E\left[\prod_{i\in S}\tau_{-t_i\sigma}\theta F_i\mid C\right].
$$
Apply $p(T_i^2)$ in each coordinate for unit shift $T_i$. At $\boldsymbol t=0$ this gives $\mathbb E[\prod_{i\in S}U_i\mid C]$. Its squared norm is at most the sum of the squared norms over all $\boldsymbol t$. Expand that sum with indices $a_i,b_i$ from the two copies of $p$, reindex the midpoint as $k_i=t_i+a_i+b_i$, and put $r_i=a_i-b_i$. Each summand uses the inner product of $v(\boldsymbol k+\boldsymbol r)$ and $v(\boldsymbol k-\boldsymbol r)$.

At fixed midpoint this inner product is a product of the two cutoffs per site times the expectation of one pair of marks at each site. Indeed the two halves are conditionally independent reflections given $C$. With $\theta_l$ the reflection at $l$, each pair is
$$
 \tau_{-r_i\sigma}\Big[(\tau_{-k_i\sigma}\theta F_i)
                   (\theta_l\tau_{-k_i\sigma}\theta F_i)\Big].
$$
Only $k_i$ in the cutoff support can contribute, since it is the midpoint of two indices in that interval. There are at most $10nL$ choices per site. Throughout $|r_i|\le m$ the marks used for reflection are strictly inside the time half, and the unshifted pairs fit in radius $h$. The same expression can be used wherever a cutoff vanishes. Take (3) on these pairs with independent time shifts. At fixed $P,q,n$ there are only finitely many required lists.

Writing $T$ now for a unit shift in $r_i$, the weighted sum over $a_i,b_i$ acts by
$$
 p(T)p(T^{-1})=(1-T)^n(1-T^{-1})^n Q(T)Q(T^{-1}).
$$
The total order is $2n$ per coordinate. All shifts stay in $[-m,m]$ by the degree of $Q$. In the mesh limit, separate Cauchy radii $h/2$ and integration along real steps give a bound $e^{|S|}\prod_i(4n\sigma/h)^{j_i}$ for mixed differences of the pairing with $j_i\le2n$. The discrete product rule on the pairing and the two cutoffs thus gives the full bound
$$
 \limsup_D\mathbb E\Big|\mathbb E\Big[\prod_{i\in S}U_i\mid C\Big]\Big|^2
 \le \left[
  10 nL\,e\, (14n)^{2n}(4/L+4n\sigma/h)^{2n}
 \right]^{|S|}\le \xi_n^{|S|}.
$$
Finally conditional relative entropy to fair signs is bounded by the logarithm of the conditional density's second moment. Apply Jensen and Walsh Parseval as in D248. Summing over subsets gives at most $M\log(1+\xi_n)\le M\xi_n$ in the mesh limit, proving (6).

## 4. From the information increment to the measure

Let $V$ read the entire strip on the right supporting $\tau_q B_i$ at every site. It starts at $q$ and ends before $l$. The two sets of observations factor through the cuts at zero and $q$ conditional on $C$, so [D251–253](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#1-exact-formulas-on-the-actual-ring) imply
$$
             I(U;V\mid C)\le(l-q)P^3 j_{P,D}(q).
$$
At every site the reflected pairing equals $\mathbb E[U_i\,(\tau_q B_i)]$. Apply conditional Pinsker relative to a fair bit and Cauchy–Schwarz, then sum and use conditional subadditivity. By (6) and $P^3/M\le(8d)^3$,
$$
          |c_B(q)|^2\le 2\xi_n+2(l-q)(8d)^3 j_{P,D}(q)+o_D(1).     \tag{7}
$$
The error tends to zero at fixed parameters. Expansion in the same transfer eigenbasis before and after shifting each copy of the mark gives
$$
 c_B(q)=\int e^{-qE}p(e^{-2\sigma E})^2\,d\nu_{P,D}(E)
 \ \ge\ \tfrac1{64} e^{-qv}\nu_{P,D}([u,v]).
$$
Positivity is used even for the signed energy differences outside the band. Choose $n=\lceil(A+2)q\rceil$, so $\sqrt{\xi_n}\le e^{-Aq}$ eventually. Then $l,h=O(q^2)$, $d=O(q^2\log^2(2q))$ and $\sqrt{(l-q)d^3}=O(q^4\log^3(2q))$. These choices prove (1).

### A sufficient continuum rate

For example take the ordered upper limit $j(q)=\limsup_{P\to\infty} j_P(q)$ on a common extraction of the fields. Under the reconstructed-field, approximation, covariance and density hypotheses of [D257](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#3-from-varying-differences-to-a-fixed-spectral-interval), a sufficient criterion is
$$
 \limsup_{q\to\infty}\frac{-\log j(q)}{2q}\ge m_*>0
             \quad\Longrightarrow\quad E_H((0,m_*))=0 .            \tag{8}
$$
Use $-\log0=+\infty$. Indeed for any $0<u<v<m_*$ choose $A>v$ and clocks with $j(q)\le e^{-2\alpha q}$ for some $v<\alpha<m_*$. First send $D$ then $P$ to infinity in (1), at **each fixed** such clock. Then send $q$ to infinity. This removes the band for the original bounded reading. The same proof works on growing clocks satisfying the stated size threshold with (1) on a common sequence, including the clocks of D249.

For passage to field words, return to the fixed difference $(\tau_1-1)F$. Its squared multiplier is $(1-e^{-E})^2$. At fixed pairing time $t$ the contribution on $|E|\le u$ is $O_t(u^2)$, and that on $E<-u$ is exponentially small in $P$ by $|c_F(\lfloor P/4\rfloor)|\le1$. For $E\ge v$ use $e^{-tv}$ times the zero-time pairing of the difference. Let $u\downarrow0$ and $v\uparrow m_*$. Real and imaginary parts handle complex readings by the squared matrix element inequality. Bounded approximation and density as in D257 transfer this fixed-difference estimate to the positive spectral measures of the reconstructed words. The fixed multiplier is positive at every $E>0$. No uniqueness of the zero-energy state follows.

**Remaining estimate.** The available [D259–260](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#4-a-one-tick-version-and-the-bound-currently-available) argument gives only $O(q^{-2})$ per volume in the indicated large-volume regime. It does not imply (8). Equation (2) is a necessary cost of a low band. It supplies no dynamical upper bound on that cost.

## 5. Replay and scope

Run `python3 -B scripts/wilson_fixed_clock.py` to reproduce the [record](data/wilson_fixed_clock.json). It checks exact filter moments and quotient norms up to order 32, midpoint identities on finite cyclic products, shared binary arcs and finite two-spin spectral examples. Run `lake build UnifiedTheory.Audit.WilsonFixedClock` followed by `lake env lean scripts/CheckWilsonFixedClock.lean` for seven declarations covering the finite shifted square, appending an interpolation node, the surviving multiplier, the band estimate and the volume arithmetic. The complex continuation, Wilson measure bounds, entropy passage and reconstruction have not been formalized.
