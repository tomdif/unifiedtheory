# A gauge flip rules out the raw Wilson covariance test

30 December 2026 (New York) · Proof for review · [Question](WILSON_NOISY_BANDS.md) · [Early probes and sharper criterion](WILSON_RARE_PROBES.md) · [High density](WILSON_DENSE_PROBE_TAILS.md) · [Checks](scripts/check_wilson_probe_tails.py) · [Record](data/wilson_probe_tails.json)

## 1. A lower bound inside the Wilson experiment

Take $SU(2)$ links $Y$ on the periodic four-dimensional cube of side $r$. Use $d=16r^4$ real coordinates of positive links, and $j$ independent probes given the field. Each chooses a uniform coordinate $a$ and reports a sign of mean $Y_a/2$. Let $L_j$ include the indices and signs, $\Sigma_j=\operatorname{Cov}(Y,Y\mid L_j)$, $t=j/d$, and $U_\theta$ the mean on the largest probability mass $\theta$, splitting ties. All logarithms are natural.

Assume vertex gauge invariance and the following bound for every list of $k$ distinct prescribed plaquettes used below (faces parallel to axes $1,3$ or $2,3$ with distinct bases),
$$
        \Pr\{|1-U_f|>1/10\text{ for all listed faces}\}
                                                    \le p_*^k.       \tag{1}
$$
Under the ordinary isotropic Wilson law with weight $\exp(b\sum_f\operatorname{Re}U_f)$ this holds with $p_*=2^{3/4}e^{-b/800}$ by the [simultaneous Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound). Indeed $1-\operatorname{Re}U_f=|1-U_f|^2/2$. The [sampled bound T2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#2-a-joint-bound-for-large-plaquette-chords) also gives (1) under its hypotheses for sufficiently large level coefficient, since its threshold tends to zero. We explain the distinct bases in §3.

For every fixed $a\ge0$ and $0<\epsilon<1$, there are $t_0<\infty$, $c_0>0$, $p_0>0$ such that for all sufficiently large $r$,
$$
 \boxed{\displaystyle
   p_*\le p_0,\quad t_0\le t\le c_0\log r
     \quad\Longrightarrow\quad
   U_{r^{-a}}\big(\|\Sigma_j\|_{\rm op}\big)
          \ge (1-\epsilon)\frac{(4+a)\log r}{4t}.}                 \tag{2}
$$
This includes the ordinary mean at $a=0$. The lower bound is from directions supported on links whose conditional means are **exactly zero even given the gauge orbit**.

Write $C_\theta[i,n)=d^{-1}\sum_{j=i}^{n-1}U_\theta(\|\Sigma_j\|_{\rm op})$. On the bare lattice, if $b\to\infty$ and $\liminf (M/d)/\log r>0$, for any $J=o(d)$ we obtain
$$
 \boxed{\displaystyle
      \liminf_{r\to\infty}
      \frac{C_{r^{-a}}[J,M)}{\log r\,\log\log r}
                        \ge\frac{4+a}{4}.}                         \tag{3}
$$
For $b\ge c\log r$ a [direct proof with a line of sites](#5-a-stronger-elementary-proof-on-the-bare-lattice) improves the lower coefficient to $4+a$ using only a one-face estimate. In particular both proposed bare bounds with $a=2$ fail on the raw matrix for $b\asymp\log r$, including the [shortened experiment](WILSON_RARE_PROBES.md#6-the-remaining-interval). On the sampled law at sufficiently large **fixed** level coefficient with (1) and $M/d\ge2t_0$, the raw test with $a=132$ also fails for all sufficiently large sizes. These conclusions concern sufficient criteria. They make no claim of gaplessness. The smaller orbit matrix has a different behavior on the very same records, as proved in §6.

## 2. A balanced record on the boundary of a square

Put $Q=\{1,\ldots,L\}^2\times\{0\}^2$, or a translate, with $2\le L\le r/4$. Let $\partial Q$ be the unoriented links with exactly one endpoint in $Q$, indexed by their positive orientations. There are
$$
                          m=4L^2+4L
$$
such links, four transverse links per site plus the in-plane boundary. This edge set is a forest. Every outside endpoint has just one neighbor in $Q$, so the graph is a disjoint union of stars. In a gauge invariant field the links of any forest are independent Haar variables **independent of the orbit**. At any fixed field rotate by independent Haar vertex frames and successively integrate the leaf frames to see this assertion.

Take $n=2\lfloor t/2\rfloor$. On **every** boundary link require zero visits to its real coordinate, exactly $n$ visits to each imaginary coordinate and as many plus as minus answers on each. Impose no other condition. Call this record event $E_Q$. The sign likelihood on this event, apart from constants, is the product over boundary links of
$$
              h(q)=\prod_{\alpha=1}^3(1-q_\alpha^2/4)^{n/2},
                          \qquad H=\int h(q)\,dq ,
$$
where $\alpha$ runs over the imaginary coordinates. Thus conditional on $E_Q$ alone these links still have a product law, now of density $h/H$, and the orbit law is unchanged. For $t\ge4$,
$$
    H\ge c n^{-3/2},\qquad
    \Pr\{|q-\operatorname{sgn}(\operatorname{Re} q)|>\rho\mid E_Q\}
                         \le C n^{3/2}e^{-n\rho^2/16},\quad 0<\rho<1 .
                                                                    \tag{4}
$$
Integrate on an imaginary ball of radius $1/\sqrt n$ in the hemisphere about $1$, with Haar density bounded below there. Each factor stays bounded below. For the upper estimate use $h\le e^{-n|\operatorname{Im}q|^2/8}$ and $|\operatorname{Im}q|^2\ge |q-\operatorname{sgn}(\operatorname{Re}q)|^2/2$. Ties in any sign choice may be resolved deterministically.

Here is the probability of the event, including the random design. With $K=3mn$ and $(j)_K$ the falling factorial,
$$
 p_m=\Pr(E_Q)=
 \frac{(j)_K}{d^K(n!)^{3m}}(1-4m/d)^{j-K}
                \left[\left(2^{-n}\binom n{n/2}\right)^3 H\right]^m .
                                                                    \tag{5}
$$
The $K$ prescribed coordinate visits occupy distinct positions and all remaining visits avoid the full boundary. The sign count uses the product Haar integral. Uniformly when $t\ge4$ and $m t=O(\log r)$,
$$
       p_m=(1+o(1))
       \left[e^{-4t}\frac{t^{3n}}{(n!)^3}
              \left(2^{-n}\binom n{n/2}\right)^3 H\right]^m
          \ge (1-o(1))e^{-m(t+C\log t)} .                          \tag{6}
$$
Indeed $(j)_K/j^K=\exp(O(K^2/j))$ and the error in replacing the avoidance factor by $e^{-4mt}$ has logarithm $O(Km/d+jm^2/d^2)$. Use Stirling with $0\le t-n<2$ and (4). For any two patches whose boundary stars have disjoint vertex sets their union is again a forest, so the joint probability is $p_{2m}=(1+o(1))p_m^2$. The relative error here comes solely from the design factors. No spatial mixing of the field is assumed.

The essential symmetry holds conditional on the **whole** record in $E_Q$. Make the central gauge transformation $-1$ on $Q$, $+1$ elsewhere. It reverses every boundary link and fixes every other link. The full likelihood is unchanged, including all the observations in the interior and exterior. This gives a common undetermined sign. The next step shows that many relative signs can nevertheless be read accurately.

## 3. Reading the relative signs

Take only the positive third-direction boundary links $q_x=Y_{x,x+\hat 3}$ for $x\in Q$. Write $\sigma_x=\operatorname{sgn}(\operatorname{Re}q_x)$. For each positive grid edge $xy$ of $Q$ take the link $U=Y_{xy}$ and the parallel link $V=Y_{x+\hat 3,y+\hat 3}$. Both are off the boundary. Estimate each quaternion by twice the empirical mean of its signs on each coordinate, clipped to $[-1,1]$, with zero for empty counts. Use the record statistic
$$
                      s_{xy}=\operatorname{sgn}
                                  \operatorname{Re}(\widehat U\overline{\widehat V}).
$$
If the plaquette $Uq_y\overline V\overline q_x$ is within chord $1/10$ of one, the two $q$'s are within $1/10$ of their signs, and both link estimates have Euclidean error at most $1/10$, then $s_{xy}=\sigma_x\sigma_y$. Indeed replacing the two boundary factors by their signs costs at most $2/10$, and the estimated product costs at most $2/10+1/100$ more. The sum including the initial chord is below one.

For any prescribed $k$ different grid edges, conditional on $E_Q$,
$$
           \Pr\{s_{xy}\ne\sigma_x\sigma_y
                    \text{ on every prescribed edge}\mid E_Q\}
                        \le p^k,                                   \tag{7}
$$
where $p$ can be made arbitrarily small by taking $t_0$ large and $p_0$ small in (2), uniformly in the side. Extract a matching of size $k'\ge k/7$ greedily by maximum degree four. On this matching the $q$ links are distinct, the off-boundary links are distinct, and the faces have distinct bases. Choose one of the five failure witnesses on each edge. At least $k'/3$ of these witnesses are of one type among boundary deviations, plaquette deviations and estimate failures.

* Boundary deviations have the joint product bound (4).
* For the plaquettes, (1) is unchanged because $E_Q$ leaves the orbit law intact. This is also why T2 on distinct sites suffices.
* Given $E_Q$ and the field, the $j-K$ other trials have independent uniform indices on the $d-4m$ other coordinates and their usual sign laws, after ignoring their positions. Their density $(j-K)/(d-4m)$ is at least $t$ since $K\le3mt$. For $l$ distinct prescribed off-boundary links the chance that all estimates fail is at most $(8e^{-c t})^l$. Choose a coordinate with error greater than $1/20$ on each link and use the joint sign bound in [the exponential moment proof](WILSON_DENSE_PROBE_TAILS.md#2-a-joint-exponential-moment).

If the largest one-witness bound is $u$, sum over the choices to get $(5u^{1/3})^{k'}$. For $5u^{1/3}<1$ take $p=(5u^{1/3})^{1/7}$. This step does not multiply probabilities of different failure types.

### Recovering a sign vector up to reversal

Given the record, take a sign assignment $\widehat\sigma$ minimizing the number of edges where $\widehat\sigma_x\widehat\sigma_y\ne s_{xy}$, with deterministic tie breaking. We claim
$$
 \mathbb E\!\left[\min_{\tau=\pm1}
     \#\{x:\widehat\sigma_x\ne\tau\sigma_x\}\,\middle|\, E_Q\right]
              \le 4 L^2\sum_{k\ge2} k^2(8\sqrt p)^k .              \tag{8}
$$
Use the planar square grid, with one outer vertex in the dual and parallel dual edges retained. The cut where $\widehat\sigma_x\sigma_x$ changes sign is even at every dual vertex, since each face boundary has an even number of changes. Decompose it into edge-disjoint simple dual cycles, allowing length two. Each cycle is itself a cut in the primal grid. For instance, parity along a primal path from a base vertex defines its sides because any closed walk is, modulo two, a sum of elementary face boundaries, each meeting the cycle evenly. This includes cycles visiting the outer vertex.

For each such cycle at least half its edges must be observation errors in (7). On its cut, the estimated products are opposite the true products. Flipping the estimated signs on one side would strictly improve the fit if fewer than half were errors. For a cut of size $k$, its smaller side has at most $k^2$ vertices. This is immediate for $k\ge L$. Otherwise at most $k$ rows and $k$ columns can be mixed, and a constant row and column exist and agree. Every vertex of the opposite sign is in the intersection of mixed rows and mixed columns. The symmetric difference of the smaller sides of all cycles has the original cut, hence agrees with the discrepancy set up to complementation since the grid is connected.

There are at most $4L^2\,4^k$ simple dual cycles of length $k$. Start at the outer vertex if used, otherwise anywhere, using at most $4L^2$ directed first edges in total. Each subsequent departure is from a bounded face of degree four. For any fixed cycle the required error event has probability at most $2^k p^{k/2}$ by (7). Summing the bounds for the smaller sides proves (8).

For the unit vector $v_Q(L_j)$ supported on the real coordinates of these $L^2$ links with entries $\widehat\sigma_x/L$, the central flip gives $v_Q^t\mathbb E[Y\mid L_j]=0$ throughout $E_Q$. Therefore, for every $\eta>0$, after increasing $t_0$ and decreasing $p_0$ if needed,
$$
       \Pr\{v_Q^t\Sigma_j v_Q\ge (1-\eta)L^2\mid E_Q\}
                                                      \ge 1-\eta . \tag{9}
$$
In detail the conditional mean given the record of $(L^{-2}\sum_x\widehat\sigma_x\operatorname{Re}q_x)^2$ is the Rayleigh quotient divided by $L^2$. For each realization, one minus this square is at most four times the best fraction of sign errors plus twice the mean of $1-|\operatorname{Re}q_x|$, by aligning the common sign and using $1-z^2\le2(1-z)$ on $[-1,1]$. The former has arbitrarily small expectation by (8), the latter by (4) at any fixed small threshold. Make the sum at most $\eta^2$ in mean given $E_Q$ and use Markov. No true field value enters the measured direction.

## 4. Many candidate patches

Put $A=4+a$ and take $0<\eta<1/4$ small. For each $j$ use the largest $L$ such that
$$
                   m=4L^2+4L\le(1-\eta)A\log r/t .
$$
By decreasing $c_0$ we may assume $L\ge2$ and $L^2\ge (1-\eta)^2 A\log r/(4t)$ uniformly. Indeed the next value of $m$ is $4(L+1)(L+2)$, and the ratio $(L+1)(L+2)/L^2$ tends to one. We also have $L=O(\sqrt{\log r})$. By (6), after increasing $t_0$ the probability $p_m$ is at least $r^{-A(1-\eta/2)}$ for all sufficiently large $r$.

Take $N\ge c r^4/(L+4)^4$ translates with disjoint star vertex sets by placing one patch in each disjoint box of side $L+4$. Write $u=Np_m$, and let $G$ count the events $E_Q$ on these translates for which the Rayleigh bound in (9) holds. We have
$$
    \mathbb EG\ge(1-\eta)u,\qquad
    \mathbb E G^2\le u+(1+o(1))u^2,\qquad
    \Pr(G>0)\ge\frac{(1-\eta)^2 u}{1+(1+o(1))u}.                    \tag{10}
$$
Use the pair probability after (6) for the upper estimate and Cauchy–Schwarz for the last one. This needs no independence of the decoding errors between patches. Now $u/r^{-a}\to\infty$ uniformly, because $A=4+a$. For $a>0$ the probability in (10) is eventually at least $r^{-a}$. For $a=0$ it is at least $(1-\eta)^2-o(1)$. On this event the operator norm is at least $(1-\eta)L^2$. These statements yield (2) by taking $\eta$ sufficiently small compared with $\epsilon$.

For (3) first fix $\epsilon>0$, shrink $c_0$ to lie strictly below the lower limit for the terminal density and use $p_*\to0$. Sum (2) over $\lceil dt_0\rceil\le j\le\lfloor d c_0\log r\rfloor$. The sum of $1/j$ here is $\log\log r+O_{\epsilon,a,c_0,t_0}(1)$. Take the lower limit before sending $\epsilon$ to zero. In fact if the upper endpoint is replaced by any fixed $dT$ with $T>t_0$, the lower bound for $C_\theta/\log r$ is $(1-\epsilon)A\log(T/t_0)/4$ in the lower limit. With $\epsilon=1/2$, $a=132$ and $T=2t_0$ this is $17\log2>11$, enough to contradict both coefficients $11/2$ and $6$ on sampled cubes under the uniform conditions in §1. This last calculation requires only the subinterval below $2t_0$ and works with a ceiling for the terminal count. Excluding a single endpoint changes the harmonic sum by $o(1)$.

## 5. A stronger elementary proof on the bare lattice

For $b\ge c\log r$ with any fixed $c>0$, assume $\liminf (M/d)/\log r>0$ and $J=o(d)$. In this regime a line of sites suffices. We get the stronger result
$$
       \boxed{\displaystyle
        \liminf_{r\to\infty}
          \frac{C_{r^{-a}}[J,M)}{\log r\,\log\log r}\ge 4+a .}      \tag{11}
$$
This proof uses the forest calculation in §2 and the elementary counting step (10). It bypasses (1), planar decoding, the chart estimates and all continuum assumptions.

**One plaquette.** Normalize the Haar product to one, let $X_f=1-\operatorname{Re}U_f$ and set $Z_b=\int\exp(-b\sum_f X_f)$. For $b\ge2$, restricting each link to chord $1/\sqrt b$ of $1$ costs at most $C(1+\log b)$ per link in negative log probability, by Haar volume on the three-sphere. Telescoping the four factors gives $X_f\le8/b$ on this event. Thus $-\log Z_b\le C r^4(1+\log b)$. Nonnegativity of relative entropy with respect to Haar gives $b\mathbb E_\mu\sum_f X_f\le-\log Z_b$. By the symmetries of the isotropic cube and Markov,
$$
             \Pr_\mu\{|1-U_f|>1/10\}
                       \le C(1+\log b)/b
                       \le C_c\log\log r/\log r.                  \tag{12}
$$
This applies in either orientation at any corner of the plaquette since inversion and conjugation preserve the chord.

**A line and its boundary.** Write $x=\log r$. Use all trial counts with
$$
                 (\log x)^2\le t=j/d\le x/\log x .
$$
Fix $0<\eta<1/4$ and take $Q$ to be a segment of $L$ consecutive sites in direction 1. Choose $L$ largest with $m=6L+2\le (1-\eta)(4+a)x/t$. Each site has six transverse exits and the two endpoints have one extra axial exit each. Every exterior neighbor is distinct, so this boundary is again a forest. Orient each exit outwards, conjugating the positive link when necessary. The real coordinate and the balanced weight in §2 are unchanged by this convention. Equations (4)–(6) and the same central flip apply. We have $m\to\infty$ uniformly and
$$
          m\ge (1-\eta)(4+a)x/t-6,\qquad
          m\le C_a x/(\log x)^2 .
$$

We can read the relative signs of **all $m$ exits** by a connected graph with $m-1$ comparisons, as follows.

* At the same vertex connect exits in any two perpendicular directions $u,w$ using the square in those directions. The path $P$ from the first exterior endpoint through the opposite corner to the second exterior endpoint uses two links with both ends outside the segment. The loop is $q_u P\overline q_w$. The sign of the real part of the estimated path product gives the relative sign when the face chord and the four link errors are at most $1/10$ as in §3. Here two of the errors are the deviations of the exits from their signs. Each opposite pair can be connected through a perpendicular exit.
* At consecutive vertices connect their common positive third-direction exits by the comparison in §3, using one internal link and one exterior link. These comparisons connect the groups at all vertices. Choose a fixed spanning tree of this graph.

Conditional on the balanced event, the probability of even one failed chord test in the tree is at most $C_c m\log x/x=o(1)$ by (12) and orbit independence. Link estimate failures have probability at most $C m e^{-c' t}=o(1)$ in total as in §3. Boundary deviations above $\rho=(\log x)^{-1/4}$ have total probability at most $C m n^{3/2}e^{-n\rho^2/16}$. Here $n\rho^2$ is of order at least $(\log x)^{3/2}$, and $\rho<1/10$ eventually. All these bounds are uniform in the trial interval. No joint tail estimate is needed.

Multiply the relative signs along the tree from a fixed root to obtain signs $\widehat\sigma_e$ from the record. With conditional probability tending to one, all signs agree with the true signs up to a common reversal, and every real part has magnitude at least $1-\rho^2/2$. Use the unit vector on these real coordinates with entries $\widehat\sigma_e/\sqrt m$. Its posterior mean is zero by the flip, and the expected Rayleigh quotient given the event is at least $(1-o(1))m$. Since the quotient is at most $m$, it is at least $(1-\eta)m$ on a conditional fraction tending to one.

**Counting and summing.** At least $c' r^4/(L+4)^4$ translates have disjoint star vertices. Apply (6) and (10) to these segments using the new Rayleigh threshold. The single-record probability is at least $r^{-(4+a)(1-\eta/2)}$ eventually. For $a>0$ the union has probability at least $r^{-a}$, and for $a=0$ it has probability tending to one because the conditional success fraction tends to one. Hence uniformly over the interval,
$$
             U_{r^{-a}}(\|\Sigma_j\|_{\rm op})
                \ge ((1-\eta)^2-o(1))(4+a)x/t .
$$
The interval lies between $J$ and $M$ eventually. Summing with factor $1/d$ gives the harmonic multiplier $\log x-3\log\log x+o(1)$ from the endpoints. Divide by $x\log x$ and let $\eta\downarrow0$ to prove (11). For the original bare tail $r^{-2}$ the lower coefficient is at least six **on the larger scale $\log r\,\log\log r$**. Even an upper bound $K\log r$ with arbitrarily large fixed $K$ is impossible for this raw sum.

## 6. What survives on the invariant space

Let $O=[Y]$ be the gauge orbit. At fixed $L_j\in E_Q$ the central flip in §2 preserves the conditional distribution given $O$ as well. Consequently on **every boundary link**
$$
          \bar Y_e=\mathbb E[Y_e\mid O,L_j]=0,\qquad
          \operatorname{Cov}(Y_e,f(O)\mid L_j)=0 .
$$
In particular $v_Q$ is in the kernel of $\Sigma_j^{\rm inv}=\operatorname{Cov}(\bar Y,\bar Y\mid L_j)$. The lower bound just proved occurs entirely in fluctuations at fixed orbit on the exhibited directions. The same sign on a large group of links is a gauge choice. It supplies no evidence for a physical zero-energy mode.

A simpler removal is available without doing the full orbit integral. Form the graph on vertices with a link present if **any** of its four coordinates has unequal counts of positive and negative answers. Retain in the raw matrix only links whose endpoints belong to the same connected component of this graph, with zeros elsewhere. A central flip on one entire component preserves the likelihood, since every crossing coordinate is balanced. So all omitted rows have zero conditional covariance with every invariant reading, by the same argument. The projected raw matrix is therefore also valid in the [one-bit and variance bounds](WILSON_RARE_PROBES.md#6-the-remaining-interval), restricting the variational calculation to the retained coordinates and keeping the original $d$ in the random-index average. It dominates the smaller orbit matrix by conditional total covariance on the retained coordinates. This observation removes the exhibited obstruction exactly. It gives no estimate for the remaining directions.

A [different patch with an extra observed link](WILSON_ORBIT_PATCH.md) rules out the full-orbit test at sufficiently large fixed sampled coefficient under its stated hypotheses. The [three-link argument](WILSON_STAPLE_SIGN.md) rules out the bare orbit bound (11) at growing coefficient. The [distant-band test](WILSON_REMOTE_PROBES.md) and its [version on complete probe histories](WILSON_PAIRED_PROBE_DECAY.md#the-remaining-interval-with-a-fixed-amount-of-slack) remain open. The [orbit version on complete histories](WILSON_TYPICAL_ORBIT.md) fails in the regimes specified there. None of the obstructions settles the continuum gap.

## 7. Checks

The [finite replay](scripts/check_wilson_probe_tails.py) and [record](data/wilson_probe_tails.json) check boundary and comparison links on six square grids and five line segments, the balanced quaternion Haar integrals for four multiplicities, and the fixed-count event formula by sequential allocations. On the $3\times3$ grid all 4,096 error sets give 11,008 optimal fits up to global reversal. The replay checks every such fit against the cycle condition in (8). It includes 2,816 cases with a tie.

On a finite two-layer central sign model the raw Rayleigh quotient in a transverse direction is $1052761/411361$ while its orbit counterpart is zero. The other tests cover 72 multiset bounds, 4,800 quaternion exchange masks, the component covariance identity on two sign faces, and 336 weighted prefix laws for the [two-band decomposition](WILSON_REMOTE_PROBES.md). These are finite comparisons. The asymptotic estimates above are mathematical arguments.

The [Lean file](UnifiedTheory/Audit/WilsonProbeTails.lean) with its [axiom check](scripts/CheckWilsonProbeTails.lean) covers 46 finite deductions across the four notes. It includes the odd-average cancellation, the effect of relative sign errors, the second moment implication and the scalar absorption of the mixed variance term. It leaves the full probability laws, planar argument, continuum assumptions and limiting claims outside the formal proof.

Run from the project root.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_probe_tails.py | diff -u data/wilson_probe_tails.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_probe_tails.py --lean
~~~
