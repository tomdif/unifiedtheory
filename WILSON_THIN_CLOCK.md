# One short clock on a single spatial cube

[Two-cut selection](WILSON_TWO_CUT_SCALES.md) · [Cut information](WILSON_AVERAGE_CUT.md) · [Checks](scripts/wilson_thin_clock.py) · [Record](data/wilson_thin_clock.json)

A single ordinary partition ratio suffices in the analytic gap argument. The upper bound can be arbitrarily large but must be common to the refinements. The time period must be sufficiently short **relative to the spatial side**. Both lengths can be large in physical units. The implication below holds uniformly in the cutoff. Establishing its hypothesis along the weak-coupling trajectory is open.

The [integer-time improvement](WILSON_CLOCK_PROPAGATION.md) allows a logarithmically growing trace. With refinement first at fixed aspect, the [exterior-power comparison](WILSON_ASPECT_PRESSURE.md) allows substantially faster growth across shapes. [Selected configurations](WILSON_CUT_PROBES.md) turn an upper bound on the trace into a lower bound on a finite matrix eigenvalue.

## 1. The test

At the actual bare coefficient of the periodic reference, use the ordinary four-dimensional isotropic Wilson integral with all sectors. On a spatial cube of side $n$ divisible by four, take $4\le s\le n/2$ and measure
$$
 \mathcal R(s,n)=\frac{Z(s,n,n,n)^2}{Z(2s,n,n,n)}.
$$
For even $s$ let $q$ be the joint law of the complete opposite spatial link records at times $0,s/2$ on the **time-$s$ ring**. The [complete-cut identity](WILSON_AVERAGE_CUT.md#1-what-to-measure) gives
$$
 1\le z_n(s)\le\mathcal R(s,n)=\frac{z_n(s)^2}{z_n(2s)}
 \le z_n(s)^2,\qquad
 \log\mathcal R(s,n)\le\min\{2I(q),-4\log(1-\mathrm{TV}(q,q_1\otimes q_2))\}.
 \tag{1}
$$
Here $z_n$ is the trace divided by the Perron eigenvalue to the same power. The first inequalities use $1\le z_n(2s)\le z_n(s)$. A fixed positive overlap $1-\mathrm{TV}$ suffices.

Take $\mathcal U=\limsup_{P\to\infty}\limsup_{D\to\infty}$ on the field extraction, where $D$ counts ticks per physical unit and $P$ is the physical reference side. A single extracted sequence works as well. Choose pairs $n_j,s_j$ with $n_j/D\to L_j\in(0,\infty)$ at each fixed $j$. A sufficient condition is
$$
  \boxed{\displaystyle
   \sup_j\mathcal U\log\mathcal R(s_j,n_j)<\infty,\qquad
   \liminf_{j\to\infty}\mathcal U(s_j/n_j)=0 .}                  \tag{2}
$$
An upper bound on $z_{n_j}(s_j)$ works directly. Only one sufficiently favorable **fixed** $j$ will be used. Section 3 specifies the required relative clock for a given bound and the constants of the finite propagation argument. There is no further test on enlarged spatial boxes.

## 2. Increasing the aspect after squaring

Use [positivity in each direction and monotone pressure](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods). Write $p=\log Z/V$ with $V$ the four-volume. Set
$$
 p_*=\lim_{a\to\infty}p(a,n,n,n)=n^{-3}\log\rho_{n,n,n},\qquad
 F(t,x)=\log Z(t,x,n,n)-txn^2p_*,\quad x\ge n .
$$
Here $\rho$ is the spectral radius of the ordinary unnormalized transfer. For each fixed $x\ge n$,
$$
 e^{F(t,x)}=\sum_i a_i(x)^t,\qquad
 0\le a_i(x)=\lambda_i(x,n,n)e^{-xn^2p_*}\le1 .                \tag{3}
$$
Indeed $p(a,x,n,n)\le p(a,n,n,n)$ for every long clock $a$, so the same holds on taking $a\to\infty$. Thus $F$ decreases weakly in $t$. Also
$$
 F(t,x')\le (x'/x)F(t,x)\quad(x'\ge x),\qquad
 F(n,x)=\log z_n(x)\ge0.                                        \tag{4}
$$
The first follows by dividing by the new volume, the second by exchanging axes. Only finite spatial volumes enter the spectral normalization.

**Packing a trace.** For an integer $k\ge1$ set $H=k+1/2$. If $0\le u_i\le1$ and $\sum_i u_i\le H$, then
$$
                   \sum_i u_i^2\le k+\tfrac14=H-\tfrac14.       \tag{5}
$$
Indeed put $b_i=\mathbf1_{u_i\ge1/2}$. Both $2u_i^2\le u_i+b_i$ and $2u_i^2\le3u_i-b_i$ hold. Sum the first when $\sum b_i\le k$ and the second when $\sum b_i\ge k+1$. Only finitely many $b_i$ can be nonzero. Equality is possible with $k$ unit entries and one half. The half-integer ceiling guarantees a fixed gain even when the actual trace is an integer.

**One step.** Define
$$
    r=\frac{\log H}{\log(H-1/4)}>1,\qquad d=r-1.
$$
Apply (5) to $u_i=a_i(x)^t$, then (4) to the longer side. One obtains
$$
 e^{F(t,x)}\le H,\quad x\le x'\le rx
 \quad\Longrightarrow\quad
 F(2t,x')\le(x'/x)\log(H-1/4)\le\log H.                        \tag{6}
$$
The eigenvalues on the two spatial boxes need never be matched.

**Integer lengths.** Suppose $z_n(s)\le H$ and $n\ge 2/d$. Start at $x_0=n$ and use $x_{i+1}=\lfloor rx_i\rfloor$. Then $x_{i+1}\ge(1+d/2)x_i$. With $h=\lfloor\log_2(n/(2s))\rfloor$, the time $2^h s$ is at most $n/2$. Every integer $x\in[n,x_h]$ is covered by (6), using the first step that reaches $x$ and then increasing time at fixed $x$. For **every** integer $1\le m\le(1+d/2)^h$,
$$
    0\le C_n(m)=F(n/2,mn)-\tfrac12F(n,mn)\le\log H.             \tag{7}
$$
The last inequality uses the sign in (4). At $m=1$ one also has $2C_n(1)\le\log\mathcal R(s,n)$ since $2\log z(t)-\log z(2t)$ is nonincreasing by log convexity.

## 3. A finite threshold and the order of limits

One can now invoke [the two-cut estimate (4)](WILSON_TWO_CUT_SCALES.md#2-a-finite-loss-estimate). For any integer $K\ge1$ and $2^K\le m\le(1+d/2)^h$, at one side $N=2^i n$, $1\le i\le K$, the [three-clock quantities](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md) satisfy
$$
 Y_N\le 2\log H+\eta,\qquad
 \Theta_N\le\eta,\qquad \eta=\frac{(2+14\cdot16^K/m)\log H}{K}. \tag{8}
$$
Here $Y_N$ is twice the half-clock log partition minus the unit-clock log partition and $\Theta_N$ is the second difference at the half, unit and three-halves clocks. For a second consequence, the [vacuum excess bound (5)](WILSON_TWO_CUT_SCALES.md#4-what-the-long-cut-measures) gives $n^4[p_*-f]\le14\log H/(m-1)$ when $m\ge2$, with $f$ the bulk pressure. This is power decay in $s/n$ for fixed $H$.

Choose a half-integer $H$ strictly larger than the uniform upper limit of $z_{n_j}(s_j)$, available from (1)–(2). Set $B=\lceil\exp(2\log H+1)\rceil$. Use the common constants $\epsilon,c,n_*$ of [K1381–82](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_seed.md) for $1\le k'\le B$ at aspect bound $\max(8,B+1)$. Take $0<e_0<1/6$ with $3e_0\le\epsilon$ and choose in order
$$
 \frac{3\log H}{K}\le\min\{1,\log(1+e_0^2/B^3)\},\qquad
 m=14\cdot16^K,\qquad
 h_*\ge\frac{\log m}{\log(1+d/2)}
$$
with integer $K,h_*$. Fix one $j$ with $\mathcal U(s_j/n_j)<2^{-h_*-1}$. Eventually $n_j\ge\max(n_*,2/d)$, $z_{n_j}(s_j)\le H$, and $h\ge h_*$. By (8), the selected $N$ meets A216 with $N\le U D$, for example $U=2^{K+1}L_j$. The selected $i$ may depend on the mesh. All other choices precede the refinement. The constants can be extremely large.

Under that finite propagation argument and [the A199 field hypotheses](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/finite_rank.md), including existence and density of the reconstructed fields and the separated-copy estimates, A217 gives
$$
             \dim E_{\mathsf H}([0,c/U))\mathcal H\le B^2 .
$$
This isolates zero from positive spectrum. Excluding all positive energies below the particular $c/U$ needs the extra hypotheses stated there. Vacuum uniqueness does not follow. The finite bound (7) requires none of these continuum or propagation inputs.

## 4. Direct alternatives and a slower divergence test

For even $s$ the pointwise square root kernel of the opposite-cut law is $T^{s/2}/\sqrt{\operatorname{Tr} T^s}$ in product Haar. Its operator norm is $z_n(s)^{-1/2}$. Consequently it suffices that $q$ have a fixed positive Hellinger affinity with **some product law**, even one chosen separately at each cutoff. The optimal product uses the squared Perron vector in both factors. This also follows from the [bridge formulation](WILSON_BRIDGE_ENTROPY.md#2-information-under-the-squared-kernel) at its endpoint. The [conditional seam energy theorem](WILSON_SEAM_SCORE.md) applies directly with the two replica clocks of length $s$ and half length $s/2$, giving an alternative upper bound on $\tfrac12\log\mathcal R$.

One can even let the short-clock trace grow, provided the ordinary half-clock cost stays bounded. Suppose $z_n(s)\le H_j$ for half-integers $H_j$ fixed at each index, and $h=\lfloor\log_2(n/(2s))\rfloor\ge h_j$ eventually, with
$$
 \sup_j\mathcal U C_{n_j}(1)<\infty,\qquad
 \frac{h_j}{H_j\log H_j\,\log(2+\log H_j)}\longrightarrow\infty .
$$
Since $d\ge1/(4H_j\log H_j)$, $\log(1+d/2)\ge c/(H_j\log H_j)$ with an absolute $c>0$. Thus $m_j=\lfloor(1+d/2)^{h_j}\rfloor$ grows faster than $\log H_j$. By (7), $C_n(m_j)/m_j\to0$ in the ordered upper limits. Apply [the two-cut criterion](WILSON_TWO_CUT_SCALES.md#3-choosing-the-reference-scale-before-refinement) with the separate bound on $C_n(1)$. For instance $H_j=O(h_j^{1-\delta})$ for any fixed $0<\delta<1$ suffices as $h_j\to\infty$.

The [Lean proof](UnifiedTheory/Audit/WilsonThinClock.lean) and [axiom checks](scripts/CheckWilsonThinClock.lean) cover the summable trace estimate and iteration through (7) given the spectral, exchange and pressure properties. Run `python3 -B scripts/wilson_thin_clock.py` for the finite record. These arithmetic and synthetic transfer checks do not establish the required ratio bound for physical Wilson boxes.
