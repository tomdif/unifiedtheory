# Recovering slow Wilson states after hiding one quarter of the spatial links

22 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier entropy comparison](WILSON_THERMAL_BOUND.md) · [Wall extension](WILSON_WALL_STRIP.md) · [Transfer direction](WILSON_TRANSFER_AUDIT.md) · [Checks](scripts/wilson_log_strip.py) · [Record](data/wilson_log_strip.json) · [Lean](UnifiedTheory/Audit/WilsonLogStrip.lean)

## 1. What can be discarded

Work on an even spatial cube of side $n$ with stationary infinite time, the ordinary four-dimensional pure $SU(2)$ Wilson action with coefficient $b$ multiplying $1-\tfrac12\operatorname{Tr}U_p$, and all electric sectors. Let $P$ be the positive one-step transfer divided by its largest eigenvalue, conjugated into the stationary $L^2$ space by the positive Perron vector. Thus $P1=1$. Use the spatially gauge-invariant space. The estimate below is a written proof for review.

Use the [four colors](WILSON_THERMAL_BOUND.md#2-why-the-omitted-links-separate). For an even-parity triple $z\in\{0,1\}^3$, omit the positive $i$-links based at $x$ with
$$
        x_{i+1}+z_{i+1}=0,\qquad x_{i+2}+z_{i+2}=1\pmod 2 ,
$$
using cyclic axis indices. This hides $3n^3/4$ links, exactly one on every spatial plaquette. In a slab $[0,h]$ retain the other spatial links throughout, with the temporal transports. Equivalently take the orbit of the retained spatial arrays in a common temporal frame. Write $R$ for this record and
$$
                 Uf=\mathbb E[f(X_0)\mid R].
$$
The record needs no access to the omitted links. The conditional expectation itself uses the true equilibrium law.

Suppose
$$
              b\to\infty,\qquad \log b=o(\log n).
$$
For every $c>3/\log 4$ there are integers $h\sim c\log n$ with
$$
 \boxed{\qquad P^h\le U^*U+\epsilon_n I,\qquad
          0\le\epsilon_n\le n^{3-c\log 4+o(1)}.\qquad}                \tag{1}
$$
This is a quadratic-form bound, uniform over **all** square-integrable cut functions in the indicated space. It permits functions that depend on the cutoff and concentrate on very rare configurations. The coefficient assumptions include $b\sim (11/(3\pi^2))\log n$. The [earlier information bound](WILSON_THERMAL_BOUND.md) used a strip of power-law thickness on that history. The argument here controls the spectral loss directly. Although the slab is thin in physical units, it contains more link coordinates than a single cut.

For $c=3$ the error is at most $n^{-1.15}$ eventually, since $3\log 4-3>1.15$. Let $D$ be ticks per physical unit with $n\asymp D$. On the band $-D\log P\le E$,
$$
                \|Uf\|^2\ge(e^{-Eh/D}-\epsilon_n)\|f\|^2 .          \tag{2}
$$
Thus every bounded-energy state is recoverable up to vanishing mean square error from **each** of the four records. If $Uf=0$ and $\|f\|=1$, the spectral weight of that band is at most $e^{Eh/D}\epsilon_n$. In fact the weight at tick energies $\le 1/4$ is at most $n^{-0.39}$ eventually for $c=3$.

Let $q$ be the largest excited eigenvalue of $P$. Take a backward record on $[-h,0]$ and a forward record on $[s,s+h]$ of the same color, reversing the time order in the first. Write $\rho_s$ for the maximal correlation of the two records. Then
$$
                 \boxed{q^{s+h}-\epsilon_n\le\rho_s\le q^s.}         \tag{3}
$$
At $s/D\to t>0$ the difference $\rho_s-q^s$ tends to zero uniformly in $q$, since $q^s(1-q^h)\le h/(s+1)$ for $s\ge1$. The strip therefore preserves any positive physical rate and any failure of such a rate on the chosen finite-volume sequence. A uniform bound $\limsup \rho_s\le\theta<1$ in the mesh limit for every sufficiently large physical cube at one common $t$ would give a finite-volume physical gap at least $-\log(\theta)/t$ for $0<\theta<1$. The bound on $\rho_s$ and the field passage remain open.

## 2. A record test whose failure has small operator norm

Use temporal gauge on the open strip, transporting all spatial links to the initial frame. Each spatial plaquette containing an omitted link $x_i\in S^3$ at time $i$ contributes $b\,v\cdot x_i$ up to a constant, where $v$ is a unit vector determined by retained links. Write $H_i$ for the sum of the four such vectors at that link. Given the visible array, interior variables of different hidden links have separate actions. A hidden chain of $m$ steps contributes the kernel
$$
  K(x_0,x_m)=\int\exp b\left(\sum_{i=0}^{m-1} x_i\cdot x_{i+1}
                      +\sum_{i=1}^{m-1}H_i\cdot x_i\right)
                              \prod_{i=1}^{m-1}dx_i,                   \tag{4}
$$
with normalized Haar. Spatial weights at the endpoints can be included separately. This leaves arbitrary endpoint weights, including the full spatial Perron functions. The projection to gauge orbits in the record is legitimate because gauge transformations at the initial sites rotate the entire array and preserve the conditional law of every invariant endpoint reading. One can compute with representatives and then pass to the orbit.

For example take
$$
 m=\left\lceil\sqrt{(1+\log b)\min(b,\log n)}\right\rceil,\quad
 N=\lceil c\log n/m\rceil,\quad h=Nm,\quad
 k=\lceil h/\sqrt{bm}\rceil .
$$
Then $\log b=o(m)$, $m=o(\min(b,\log n))$, $k=o(N)$ and $kb/h\to\infty$. Split each hidden trajectory into the $N$ successive runs. Call a run clean when all its interior fields have $|H_i|\ge3.9$ and consecutive **interior** unit directions $u_i=H_i/|H_i|$ differ by at most $0.1$ in chord distance. Call the record bad if at least $k$ runs fail on some one hidden link. This event is observable from $R$, gauge invariant and unchanged by time reversal.

For any actual completion of a failed run, at least one of the four incident spatial plaquettes per interior tick or one of the hidden temporal faces in the run has price $d_p=1-\operatorname{Re}U_p>1/5000$. Otherwise $H_i\cdot x_i\ge4(1-1/5000)$, hence $|u_i-x_i|\le0.02$, and $|x_{i+1}-x_i|\le0.02$. The direction change is at most $0.06$. These candidate face sets are disjoint between runs and between successive slabs. For each link there are fewer than $5h$ candidates in a slab.

Let $B_h$ be the part of the normalized $h$-step transfer contributed by bad records. Apply the [marked-face moment bound](WILSON_SLAB_TRUNCATION.md#2-counting-simultaneously-without-independence) with $\lambda=1/2$ on a periodic time ring of length $2jh\ge n$. Its per-face cost $A$ is bounded independently of $j$ and $n$ for all large $n$, because $\log b=o(\log n)$. The probability of bad records in all $2j$ consecutive slabs is at most
$$
        \eta_n^{2j},\qquad
        \eta_n= n^3 2^{5h}\exp[-k(b/10000-A)] .
$$
Indeed, choose one hidden link per slab and any $k$ distinct witnesses among its candidates, then use exponential Markov on the full union. No independence is assumed. By cyclic integration
$\|B_h\|^{2j}\le\operatorname{Tr} B_h^{2j}\le\eta_n^{2j}\operatorname{Tr}P^{2jh}$.
The bad kernel is symmetric and Hilbert–Schmidt, also after conjugation to stationary form. Send $j\to\infty$ first at each $n$ to obtain
$$
                        \|B_h\|\le\eta_n=n^{-\omega(1)}.             \tag{5}
$$
This is why an estimate on typical records can be used even for unbounded $L^2$ readings.

## 3. Forgetting an endpoint in a clean run

Here the left endpoint $x$ may lie in the closed Euclidean unit ball for interpolation. Compare two realizations of the interior law in (4) with this same left endpoint and arbitrary, possibly different, right endpoints.

**Tilt estimate.** A unit quaternion $X$ tilted from Haar by $\exp(tu\cdot X)$ with $|u|=1$ has $Y=t(1-u\cdot X)$ distributed as a Gamma variable of shape $3/2$ and rate one with extra density factor $(2-Y/t)_+^{1/2}$. This follows by projecting area measure to the real coordinate. The decreasing factor reduces expectations of increasing functions by the two-copy covariance identity. In particular $\mathbb E Y\le3/2$ and $\mathbb E Y^2\le15/4$.

For a chord 1-Lipschitz function $f$, $\operatorname{Var}f(X)\le\mathbb E|X-u|^2\le3/t$. The radial derivative of its mean is $\operatorname{Cov}(f(X),u\cdot X)$, of magnitude at most $\sqrt{45/(4t^3)}$. For a unit variation of the field $tu$ orthogonal to $u$, rigid rotation couples the distributions at speed at most $1/t$. Combining the orthogonal derivatives, the mean as a function of the field has gradient norm at most
$$
               t^{-1}\sqrt{1+45/(4t)}\le (81/80)t^{-1}
                                    \qquad(t\ge600).
$$
This applies to Lipschitz tests directly by differentiation of the normalized integral. By transport duality for chord distance, if the segment joining two field vectors has minimum distance $t_*\ge600$ from the origin, their laws have 1-Wasserstein distance at most $81/(80t_*)$ times their Euclidean difference. Here duality can equally be obtained by rounding the sphere to finite nets, using the finite transport linear program and extending tests by the infimum Lipschitz extension, then taking the net radius to zero.

**Misalignment probability.** The conditional tilt vector at interior site $i$ is $b(H_i+l+r)$ with the neighboring values $l,r$. Even for arbitrary neighbors of norm at most one, $|H_i+l+r|\ge1.9$ and its direction has projection on $u_i$ at least $17/20$. Indeed a ball of radius two about a vector of length at least $3.9$ subtends a half-angle with sine at most $2/3.9$. If $X_i\cdot u_i<0.4$, then $X_i$ is at distance at least $0.45$ from the tilt direction. Thus $Y\ge1.9b(0.45)^2/2$. Using $\mathbb E e^{(2/3)Y}\le 3^{3/2}$ from the same Gamma law, this event has probability at most $\tau/2$, $\tau=e^{-b/10}$ for all sufficiently large $b$. This holds in both realizations uniformly over endpoints.

**Couple the interiors.** Minimize the expected sum of chord distances between corresponding sites over all couplings of the two interior laws. A minimizer exists by compactness. Write $d_i$ for the expected distance at site $i$ under this coupling. Updating the pair at $i$ from their one-site conditionals by an optimal coupling preserves both marginals. Thus $d_i$ cannot exceed the expectation of the conditional Wasserstein distance. Measurability can be handled by using fixed finite nets as above, selecting the first optimal feasible basis in the finite transport problem and sampling within each bin from the respective conditional law. The extra cost is bounded by four net radii and disappears in the limit.

If a neighboring interior spin is aligned in both realizations, its projections on $u_i$ are at least $0.4-0.1=0.3$. For $2\le i\le m-2$ the two neighbors are aligned in both realizations except on an event of probability at most $2\tau$. On the complement the segment of conditional fields stays at projection at least $4.5b$ on $u_i$. At $i=1$ the common left endpoint may have projection $-1$, but we still have $3.2b$ except with probability at most $\tau$. Charge distance two on each exception. The tilt estimate yields
$$
 \begin{split}
 d_{m-1}&\le2,\\
 d_i&\le\tfrac9{40}(d_{i-1}+d_{i+1})+4\tau \quad(2\le i\le m-2),\\
 d_1&\le\tfrac13 d_2+2\tau .
 \end{split}                                                       \tag{6}
$$
For $i\ge2$ use $z_i=4^{i+1-m}$ and put $z_1=z_2/3$. The upper comparison $d_i\le2z_i+8\tau$ follows because $(9/40)(4+1/3)<1$, $(9/40)16+4\le8$ and the left endpoint inequality also holds for the comparison. A positive maximum of the difference contradicts (6) at that site since every nonterminal row sum is strictly below one.

**Endpoint cross ratio.** The gradient of $\log K(x,y)$ in $x$ is $b\,\mathbb E[X_1\mid x,y]$. Change $y$ to $y'$ and integrate the difference of gradients along the chord from $x$ to $x'$. For every clean run the resulting log cross ratio satisfies
$$
 \Omega(K):=\sup_{x,x',y,y'}\log\frac{K(x,y)K(x',y')}{K(x,y')K(x',y)}
 \le 2b\left(\tfrac23\,4^{3-m}+8\tau\right)=:\delta_m .
$$
Since $\log b=o(m)$ and $m=o(b)$, we have $\log\delta_m=-(\log 4+o(1))m$.

## 4. Concatenation and projection onto the retained record

A positive kernel $K$ sends positive functions $f,g$ to $Kf,Kg$ with
$$
 \operatorname{osc}\log(Kf/Kg)
 \le \min(1,e^{\Omega(K)}-1)\operatorname{osc}\log(f/g).
$$
For the proof apply $K$ to $g(f/g)^t$ and differentiate the log from $t=0$ to $1$. Two rows normalized against the same multiplier have likelihood ratio between $e^{-\Omega(K)}$ and $e^{\Omega(K)}$. Their expectations of $\log(f/g)$ differ by at most its oscillation times the stated variation bound. Positive one-end factors cancel from the cross ratio.

For arbitrary fields a run has log cross ratio at most $4b$, by varying the first endpoint in the single adjacent interaction. Start with the rightmost run, apply the preceding inequality to its two columns through the remaining runs, and insert the positive single-time factors at the junctions. On a good record at least $N-k$ of these other runs are clean on **each** chain. Log cross ratios add for products across links. Thus the entire hidden endpoint kernel has log cross ratio at most
$$
        \omega_n=3bn^3\min(1,e^{\delta_m}-1)^{N-k}
             \le n^{3-c\log 4+o(1)} .                               \tag{7}
$$
This remains true when the two endpoint weights couple all links at a given end. Integrate the cross-ratio inequalities against the unnormalized opposite pair of variables to see that the joint conditional density of the two ends relative to the product of its marginals lies in $[e^{-\omega_n},e^{\omega_n}]$.

For real $f$, write $f_i=f(X_i)$ and $g_i=\mathbb E[f_i\mid R]$. The good part of $\mathbb E[f_0 f_h]$ is at most
$$
   \tfrac12\mathbb E(g_0^2+g_h^2)
                       +(e^{\omega_n}-1)\|f\|_2^2 .
$$
Indeed the product-law term is bounded by half the sum of the two squares, and the density error times the product of the two absolute first moments is bounded using Cauchy–Schwarz and stationarity. Both squared norms in the first term equal $\|Uf\|_2^2$ by time reversal. The bad part of the **original pairing** has absolute value at most $\eta_n\|f\|_2^2$ by (5). This proves (1) with $\epsilon_n=\eta_n+e^{\omega_n}-1$, also for complex functions by separating real and imaginary parts. In particular it avoids dividing by the probability of good records or trying to control a bad conditional product law.

The spectral theorem gives (2). For (3), the Markov property gives the two-record correlation operator $UP^sU^*$, whose norm on centered functions equals $\|P^{s/2}U^*UP^{s/2}\|$ there. The upper bound follows by contraction, and (1) inserted between two copies of $P^{s/2}$ gives the lower bound. In particular the largest correlation across the records measures any slow positive spectral mode including modes invisible to any one fixed test function.

## 5. Scope and checks

This rules out a low-energy state whose conditional expectation on one of the four retained records is small. It gives no reason all centered states have that property. In particular a smooth collective variable can be visible in each record. There is no claim that the marginal on visible links is itself a Wilson action, or that the same argument can be iterated on it.

Run `python3 -B scripts/wilson_log_strip.py` for the numerical [record](data/wilson_log_strip.json). The [Lean audit](scripts/CheckWilsonLogStrip.lean) includes the direction, tilt and barrier inequalities, quadratic-form comparisons and the [sign check](WILSON_TRANSFER_AUDIT.md). The disintegration, transport, probability bounds and spectral identifications above remain analytic arguments.
