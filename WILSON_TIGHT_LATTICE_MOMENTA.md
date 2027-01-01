# Bounded momentum indices at finite energy on arbitrary refining spatial periods

26 December 2026 · Proof for review given rectangular convergence · [Rectangular spectrum](WILSON_PERIODIC_TRACE_LIMIT.md) · [Pressure](WILSON_UNIFORM_BULK_LIMIT.md) · [Rational shifts](WILSON_SHEARED_PERIODS.md) · [Companion frequency argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md)

## 1. Statement

Work at a common Wilson coefficient $B_n$ on each collection of auxiliary tori with $d=2^n$ ticks to the length unit. Assume the positive-axis transfer and the rectangular convergence of the first two links, including the convergence with arbitrary rounding and the earlier-clock tail bound. Use the Wilson diagonal transfer on this lattice. The proof below does not need a rate in the convergence, nor a growth assumption as the limiting side approaches zero.

Let $N_i$ be the three spatial periods in ticks. Use a simultaneous eigenbasis of the bare gauge-invariant transfer and the spatial translations. Put
$$
 E=d\log(\lambda_0/\lambda),\qquad
             k_i\in(-N_i/2,N_i/2]\cap\mathbb Z ,
$$
where translation by one tick has phase $\exp(2\pi i k_i/N_i)$. For every $R<\infty$ and compact $K\subset(0,\infty)^3$ there is a finite bound
$$
  \boxed{\displaystyle
     E\le R,\quad (N_1,N_2,N_3)/d\in K
            \quad\Longrightarrow\quad\max_i |k_i|\le C(R,K).}         \tag{1}
$$
It holds for all sufficiently fine grids, including odd periods. The constants can be uniform over a compact set of the scale parameter $u$ in the sequential sense of the rectangular theorem. In particular a bounded-energy sequence cannot have a principal-zone momentum escaping to infinity while passing every fixed congruence test. The proof uses all sectors in the ordinary trace.

We prove this separately in one spatial direction, writing $N$ for its length and suppressing two spectator periods comparable to $d$. First we recall the fixed-list argument of [the companion unit-shift proof](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) and its [integer construction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_variation.md#2-the-change-of-one-increment), allowing any step $b$ with $2b\mid N$. On $N=2^n$ this already suffices. The main additional issue is to handle a shift on the scale of a given mode **without** requiring any divisibility of $N$ by that shift. We use a pair of crossings at arbitrarily many clocks to preserve a finite cluster, and move the length to a suitable multiple at vanishing cost. The final odd-period issue is removed by comparing an odd modulus at neighboring lengths.

## 2. Comparisons at integer ticks

Write $Q_N(t;a)$ for the Wilson trace with time $t$, longitudinal translation $a$, and true bulk subtracted in the exponent. Use integers for all tick arguments. For $N/d,t/d$ in compact positive intervals,
$$
        c\le Q_N(t;0)\le C,\qquad |Q_N(t;a)|\le Q_N(t;0).
$$
It is even in $a$. Its change when varying time by $v$ ticks within these intervals is bounded by $C|v|/d$ uniformly in $a$, by the earlier-clock estimate in [the rational shift proof §2](WILSON_SHEARED_PERIODS.md#2-limits-at-rational-translations). Use the analogous estimate in the spatial length for the unshifted trace. The eigenvalues contributing to $Q_N$ are written as $r_j^{t/d}$ with the true bulk included. Thus $r_j/r_0=e^{-E_j}$.

For $r=\ell/m>0$ in lowest terms and $a=o(d)$ take $m\mid N$, $\ell\mid a$. Then
$$
 \left|Q_N(rN-a;a)
   - Q_{rN-2a}\big(N-a/r;a/r\big)\right|\le C_r |a|/d .             \tag{2}
$$
All lengths here and below stay positive for large $d$ at each fixed $r$. The sign of $a$ is free. The geometric calculation is [the rational shift proof (3)](WILSON_SHEARED_PERIODS.md#3-diagonal-motion-at-fixed-rational-aspect) with $h=1/r$, including the reflection to make the sign of the new shift immaterial. In detail, replace $(rN-a,a)$ by $(rN-2a,0)$ and $(0,N)$ by $(-a/r,N-a/r)$. The fixed primitive diagonal spatial period is $B(1,-1)$ with $B=m(rN-a)$. The diagonal clock changes from $U=N/(2m)$ by $-a/\ell$, with unchanged closing along $(1,-1)$.

Here are the details for the possible half-integer diagonal clock. The [wall factorization (A4)–(A5)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights) gives successive one-height operators $A,A^*$, with $P=AA^*$ on one wall type. Absorb the common bulk factor for each strip into these operators. Two heights correspond to one diagonal clock tick. With $U$ integral the trace has the form $\operatorname{Tr}(P^U J)$ with fixed unitary closing $J$. With $U=k+1/2$ it is $\operatorname{Tr}(P^k A J)$ with a fixed measure-preserving identification $J$ between opposite wall types. Indeed identify walls of the same type two heights apart by $(1,1)$. The closing displacement for the odd remaining height differs from the integral period by $k(1,1)$, an integer vector independent of $k$ when changing $U$ by an integer at fixed transverse component. It translates the oriented wall chords and the other links and hence their product Haar and Gaussian measures. The polar decomposition $A=P^{1/2}V$ gives the sum $\sum_i c_i\mu_i^U$, $|c_i|\le1$, with the **same** $c_i$ for both clocks in (2). This step uses only an absolute comparison. A pointwise positivity inequality for a fractional power is not being used.

For the unshifted trace of $P$ at $w=\lfloor U/2\rfloor$ a uniform bound follows by reducing the two diagonal lengths $B,w$ to the common smaller one. Indeed the bulk-subtracted log per site is nonincreasing in each integer diagonal period by the positive transfer in that direction, using reflection for the other direction. At equal periods $v$ the columns $(v,v),(v,-v)$ give the axial period $(0,2v)$ up to sign. Dropping the axial closing bounds that trace by the ordinary rectangular one at $v,2v$. The ratio of site counts is bounded for fixed $r$, and the two clocks being compared stay a fixed distance above $w$ in physical units. The earlier-clock estimate now proves (2) with either parity. In particular none of the ordinary shape bounds depend on factors of a period.

## 3. A test at any divisor of half the width

Take even $N$, $2b\mid N$ and $b=o(d)$, $b$ a positive integer. At clock $N$ use the spectral probability weights $r_j^{N/d}/Q_N(N;0)$, and put
$$
                 F(i)=Q_N(N;ib)/Q_N(N;0).
$$
For each fixed integer $m\ge4$,
$$
             |F(m+1)-F(m)|\le C/m+C_m b/d.                            \tag{3}
$$
Here $C$ is uniform in $m$ for fixed compact bounds on the lengths. Choose nonnegative integers $i,j$ with
$$
       N/(2b)=(m+1)^2i + m(m+1)+m^2j .
$$
First take $0\le i<m^2$ in the required congruence, which gives $j\ge0$ eventually. Run $i$ comparisons (2) with $r=1$ from width $N$ at shift $(m+1)b$, then one with $r=(m+1)/m$, then $j$ at $r=1$ and shift $mb$. At the middle step $N-2i(m+1)b$ is divisible by $2m$ by the equation. The final width is exactly $N$. No spectator shift is present. The sum of the decreases at ratio one is at most $N(m+1)/m^2$. The length jump at the other ratio is $O(N/m)$, and all widths and axial times stay within fixed compact bounds independent of $m$ for sufficiently large $d$ at each $m$. Consecutive times at ratio one differ by twice the shift, including the short changes needed between comparisons. The two joins and endpoint time changes cost $O(N/m)$ ticks in total. Thus the accumulated time and ratio-one errors are $O(1/m)$ and the single remaining error is $O_m(b/d)$. This proves (3) after dividing by the common unshifted trace.

For every bounded-energy state it follows that
$$
                        \|bk/N\|_{\mathbb R/\mathbb Z}\to0 .         \tag{4}
$$
For detail, a bounded-energy state has probability at least some $\rho>0$ uniformly here. The Fejér sum $\sum_{|j|<M}(1-|j|/M)F(j)e^{-2\pi i j\theta}$ is an average of nonnegative kernels. At $\theta=bk/N$ it is at least $M\rho$. By (3), evenness and the bound one, the total variation of the tapered coefficients extended by zero is at most $C\log(2M)+C_M b/d$. Multiply the sum by $1-e^{2\pi i\theta}$ and shift indices. Take $d\to\infty$ first and then $M\to\infty$ to obtain (4). In particular all such states have $|k|=o(N)$ on even widths by taking $b=1$.

If $N=2^n m_0$ with $m_0$ fixed, an unbounded $|k|=o(N)$ would allow a power of two $b$ with $1/4\le b|k|/N\le1/2$ and $2b\mid N$ eventually, contradicting (4). We next remove this arithmetic restriction.

## 4. Moving an isolated cluster at a sublinear shift

In this section $N$ is even. Let $a=o(d)$ be a nonzero integer divisible eventually by every fixed positive integer. Suppose $M$ is an integer of either sign, allowed to vary with the mesh, with $|Ma|=o(d)$. We compare widths $N$ and $N+4Ma$, keeping the same shift $a$ in ticks.

For each fixed positive integer $l$, apply (2) with $r=l$ and then $r=1/l$. With the same sign in the two changes and reflection as needed, the successive widths and shifts are
$$
  (x,a),\qquad (lx-2a,a/l),\qquad (x-4a/l,a).
$$
All divisibilities hold since $l\mid a$. The two inner clocks are $x-a/l,x-3a/l$. The initial and final clocks are $lx-a,lx-3a$. Adjust the initial and final times to $lx,l(x-4a/l)$ and the inner ones to agree, costing $C_l |a|/d$. Repeat $l|M|$ times, using the opposite sign throughout if necessary. It follows that
$$
       |Q_N(lN;a)-Q_{N+4Ma}(l(N+4Ma);a)|
                                  \le C_l |Ma|/d=o(1).              \tag{5}
$$
The same argument works for $M=0$ directly. At no point is $l$ sent to infinity on a single lattice.

Suppose both endpoints converge to the same positive spatial shape and take a fixed group of leading entries separated from all entries below it in the limiting list. Denote by $C_N(a)$ the **unweighted sum** of the phases on that group on the lattice. For all large $d$ the group is separated at both endpoints. Then
$$
                          C_N(a)-C_{N+4Ma}(a)\longrightarrow0.       \tag{6}
$$
Indeed the two lists of $r_j^{N/d}$ and $r_j^{(N+4Ma)/d}$ have the same fixed-index limits. These numbers stay bounded, and the sums stay bounded by the ordinary traces. Choose a continuous cutoff of the positive entries equal to one on the group and zero below it, vanishing near zero. Approximate it uniformly with error at each entry $y$ bounded by $\epsilon y$ using a polynomial with zero constant term. Apply (5) at its finitely many powers and then let $\epsilon\to0$. This is why a whole list of **fixed** clocks is used in (5). It prevents cancellation between the chosen group and higher energies at the one clock $N$.

## 5. All even periods

Suppose (1) fails along even $N$. Pass to a subsequence with limiting shape, parameter, and an unbounded index in the first direction at bounded energy. Choose a group of the first $J$ entries containing those states, with a positive last limiting entry and a strict separation from the next one. This is possible by the earlier-clock tail and finite multiplicities. Shrink to an open interval $I$ of the first spatial length about the limit, with compact closure in the positive half-line, so the separation and a lower bound on the last entry hold also on the closure at the limiting spectators. All first $J$ energies stay bounded and the group is well defined there for sufficiently large $d$, by the sequential rectangular convergence. Hold the actual spectators and coefficient fixed at each mesh.

For even $x$ with $x/d\in I$ put $K(x)=\max_{j<J}|k_j(x)|$ over the group, indexing from zero, and $\rho(x)=\operatorname{dist}(x/d,\partial I)$. Reselect $N$ to maximize $K(x)\rho(x)$ there. With $K_*=K(N)$ and $\rho_*=\rho(N)$,
$$
 K_*\rho_*\to\infty,\qquad K_*/d\to0,\qquad
 K(x)\le 2K_*\quad\text{if } |x-N|\le d\rho_*/2 .                   \tag{7}
$$
The second assertion uses (4) at step one. We can pass to a further subsequence with $N/d$ convergent in the closure. The reselected shape may be at an endpoint; the separation is valid there.

Choose integers $L$ increasing sufficiently slowly, divisible eventually by every fixed positive integer, so
$$
                    L^2=o(K_*\rho_*),\qquad L=o(d/K_*).
$$
One may use a slowly increasing sequence of factorials. Set $M=L^2$. Take $b\equiv1\bmod 2L$ nearest to $N/(4K_*)$, and let $a$ be the nearest multiple of $L$ to $b$. Then
$$
            a\sim b\sim N/(4K_*),\qquad |a-b|\le L .
$$
Choose $N'$ divisible by $2b$ with $N'\equiv N\bmod 4L$ and $|N'-N|\le4Lb$. Existence follows by solving for $N'/(2b)$ modulo $2L$, since $(b,2L)=1$. Write
$$
 \begin{aligned}
     (N'-N)/(4L)&=M B+R_0,\qquad 0\le R_0<M,\\
     c&=LB,\qquad |c|\le Lb/M+L=o(b).
 \end{aligned}
$$
We can now move from $N$ to $N'$ by the following four changes. The middle column is the shift at which (6) is applied separately on that row.

| Change of width | Shift in ticks | Multiplier in (6) |
|---|---|---|
| $4M(a+c)$ | $a+c$ | $M$ |
| $-4Ma$ | $a$ | $-M$ |
| $4R_0(a+L)$ | $a+L$ | $R_0$ |
| $-4R_0a$ | $a$ | $-R_0$ |

All shifts are eventually positive multiples of $L$, comparable to $b$. The total distance moved is $O(M b)=o(d\rho_*)$. Thus all endpoints are covered by (7) and converge to the same shape. At any endpoint changing the shift from $a$ to $a+c$ or $a+L$ costs at most
$$
             C J K_*(|c|+L)/d=o(1)
$$
in the cluster sum, by the actual phases there. Changing from $a$ to $b$ costs the same order. Using (6) four times gives
$$
                             C_N(b)-C_{N'}(b)\to0 .
$$
By (4) at $N'$ this last cluster sum tends to $J$, since $b=o(d)$ and $2b\mid N'$. At $N$ the state of index magnitude $K_*$ has phase with real part tending to zero since $bK_*/N\to1/4$. The other real parts are at most one. This contradiction proves (1) for every even period in the tested direction, with no restrictions on the two spectator periods.

## 6. Odd periods

First take any sequence of odd $N$ and integer $v=o(d)$. Apply (2) with $r=2$, $a=2v$. The new width $2N-4v$ is even and the new shift is $v$. At that width the shifted trace differs from the ordinary one by $o(1)$ at clock $N-v$: (1) on even widths handles the bounded energies, and the earlier-clock bound controls the rest. The two ordinary rectangles have the same limit by axial exchange and rounding. Hence
$$
                 Q_N(2N;0)-Q_N(2N;2v)\to0
$$
after a time adjustment of $2v$ ticks. Every real phase loss is nonnegative. Since a bounded-energy state has a positive lower bound on its thermal weight, $\|2vk/N\|_{\mathbb R/\mathbb Z}\to0$ for each such state and every such $v$. Thus the centered residue $p$ of $2k$ modulo $N$ stays bounded. Indeed $v=1$ first gives $p=o(N)$ and if $|p|\to\infty$ choose $v$ nearest to $N/(4|p|)$. This leaves the possibility $2k=p\pm N$.

For odd lengths $N_*$ divisible eventually by **every fixed odd integer**, this possibility is excluded. Here are details without assuming uniqueness of any shifted limit. Take an isolated leading group of $J$ states containing a putative exception on a subsequence with fixed limiting shape, exactly as in §5. Compare to nearby even widths $N_e$ with $N_e/d$ tending to the same length, divisible eventually by every fixed integer. On the two lists $|p|$ at the odd width and $|k|$ at the even width stay uniformly bounded in the group. Choose a fixed odd positive $q$ larger than the bound on $|p|+2|k|$ for these two groups. Each width is eventually a multiple of $q$.

At the translated fractions $j/q$ of the respective widths the two traces converge to one another at every fixed positive physical time. To see this reduce the fraction and use the width as clock divided by its reduced denominator, exactly as in [the rational reading §2](WILSON_SHEARED_PERIODS.md#2-limits-at-rational-translations). The new spatial geometry and closing are identical across the two readings, since the original clock and spectators are fixed in ticks. The width-clock change is $o(d)$ and its cost tends to zero. The cluster cutoff argument of §4, now at common integer physical times, shows that the sums of phases on the two groups differ by $o(1)$ for each $j/q$. Fourier inversion on the finite cyclic group gives equality of the multiplicities of each residue eventually. Thus each odd-width $k$ matches some even-width $k'$ modulo $q$, and $p\equiv2k'\bmod q$. By the size of $q$ we have $p=2k'$, which is even. The alternative $2k=p\pm N_*$ is impossible.

Finally any odd $N$ has an odd neighbor $N_*$ at distance $o(d)$ with the required divisibility. Take a nearest odd multiple of a slowly growing odd common multiple. At clock $x$ and fixed shift one, the $r=1$ case of (2), with the time changes of one tick on either side, gives
$$
                 |Q_x(x;1)-Q_{x-2}(x-2;1)|\le C/d .
$$
Iterate over the odd lengths between $N$ and $N_*$. The total cost is $o(1)$. At $N_*$ the shift-one loss tends to zero by the just-proved bound and the trace tail. The same is true at $N$ by ordinary continuity. This contradicts $2k=p\pm N$ for any bounded-energy state, since its shift-one phase would tend to $-1$. This proves (1).

The result is local in the physical lengths and in the energy cutoff. It gives no bound uniform in growing volumes or an inequality of the form $E\ge |p_{\rm physical}|$. The argument uses the fine Wilson integral without assigning a transfer spectrum to a blocked action.

## 7. Checks

[Sixteen Lean deductions](UnifiedTheory/Audit/WilsonTightLatticeMomenta.lean) cover integer changes of period and parity. The [exact replay](scripts/wilson_tight_lattice_momenta.py) checks [9,234 closed paths, 6,816 width changes and 12 toy spin tori](data/wilson_tight_lattice_momenta.json). The [axiom replay](scripts/CheckWilsonTightLatticeMomenta.lean) uses only the standard three axioms. These checks leave the analytic estimates as mathematical inputs.
