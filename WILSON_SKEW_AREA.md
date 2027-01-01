# The pressure of a Wilson torus with rational closing shifts

[Wide-box estimate](WILSON_BULK_TRACE.md) · [Local clock and the area term](WILSON_LOCAL_CLOCK.md#7-size-of-the-outstanding-estimate) · [Return inequality A3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift) · [Charge bound K1282](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_rational.md#8-ground-characters-and-an-independent-charge-gap) · [Checks](scripts/wilson_skew_area.py) · [Record](data/wilson_skew_area.json) · [Small translations](WILSON_SHIFT_RESTRICTION.md)

A rational translation in the temporal closing has an exact thermodynamic pressure. Its denominator multiplies the physical time. This holds for simultaneous shifts along all three spatial axes and for arbitrary relative growth of the spatial periods. The lower bound uses a return comparison in each spatial direction. At fixed cross section it uses positivity to rule out cancellation of the top levels, allowing a degenerate top space.

For a shift along one axis there is a quantitative estimate even when the denominator grows. These results identify a way to test the coefficient $D_\infty$ by measuring **only a translation character**. They do not determine whether $D_\infty$ vanishes in the Wilson theory.

## 1. The result

Use the ordinary four-dimensional periodic isotropic $SU(2)$ Wilson action, all sectors, a common actual coefficient at each cutoff, and the one-reference bound and physical rectangular extraction of [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md#1-input-and-conclusions). Write $p_k$ for pressure above the common infinite-volume bulk, per physical four-volume, with $k$ finite periods and the others infinite. As in [the wide-box proof](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate), fix an interior threshold $R$ and $C_0\ge\max(1,R^2 p_4(R,R,R,R))$. Use A76 for the estimates involving $d(t)=t^2p_1(t)$ and for §4.

On lengths $t,X_1,X_2,X_3$ let the temporal generator be
$$
  (t,\beta_1 X_1,\beta_2 X_2,\beta_3 X_3)
$$
and the other generators the three ordinary spatial periods. The vector $\beta\in(\mathbb Q/\mathbb Z)^3$ has order $q$, the least common multiple of its reduced denominators. Let $p_\beta(t;X)$ be the log of this partition divided by the four-volume after the same bulk subtraction. We allow upper and lower mesh limits separately. The ordinary finite integral is positive. A lower limit of minus infinity at an individual skew geometry is allowed initially.

Take mesh limits at each fixed geometry first. Use tick counts eventually divisible by every fixed integer, including in the temporal direction. For example round each physical length to a multiple of $k!$ ticks with $k\to\infty$ and $k!$ times the mesh tending to zero. The fractional shifts and changes of generators below are then exact at every sufficiently fine cutoff. The statements hold for any such approximants on the same ordinary extraction. No estimate is needed at a varying aspect ratio simultaneous with mesh refinement.

For each fixed $t>R$,
$$
 \boxed{\displaystyle
     \lim_{\min X_i\to\infty} p_\beta(t;X)=p_1(qt).}             \tag{1}
$$
The two mesh limits have the same large-volume limit. Write $\chi_\beta$ for the ordinary thermal expectation of the simultaneous translation character at this time, namely the skew partition divided by the rectangular partition. The common volume and bulk cancel. Since the translations commute with the ordinary transfer this ratio is real, in $(0,1]$ before extraction, and is the corresponding Fourier coefficient of the thermal momentum law. Thus
$$
 \lim_{\min X_i\to\infty}
 \frac{-t\log\chi_\beta}{X_1 X_2 X_3}
        =d(t)-q^{-2}d(qt).
                                                                    \tag{2}
$$
For $q>1$ the right side lies in $[(1-q^{-2})d(t),d(t)]$ since $d$ is nonincreasing. Its large-$t$ limit is $(1-q^{-2})D_\infty$. For instance the expectation of the sign of half-period translation in one direction suffices. A subexponential lower estimate in $X_1 X_2 X_3/t$ with exponent tending to zero on any unbounded sequence of such thermodynamic clocks would imply $D_\infty=0$. The missing bound concerns an imbalance of probabilities which can be exponentially small.

[Earlier rational resonances K1325](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_envelopes.md) compare angular envelopes at fixed transverse sizes. Here the transverse periods also go to infinity. The argument below gives both bounds for the prescribed rational fractions. It gives no assertion for arbitrary displacements about those fractions.

## 2. Changing the clock and controlling charged levels

**A spatial reading.** Fix $i$ and permute it to the first spatial coordinate. Write $x=X_i$, $\beta_i=a/k$ in lowest terms, and $y,z$ for the two other displacements. For $k>1$ choose $b,c$ with $ab-kc=1$ and replace the temporal and first spatial generators by
$$
       (bt,x/k,by,bz),\qquad(kt,0,ky,kz).
$$
Their basis change has determinant $-1$. The new clock $l=x/k$ has a spatial slice with generator $v=(kt,ky,kz)$ and the two untouched transverse periods. The closing translation is $b v/k$ modulo spatial periods. For $k=1$ read the untouched coordinate $x$ as clock with no twist. In both cases dropping the twist leaves the torus with ordinary period $x/k$ in that direction and temporal period $kt$ carrying the two remaining fractions multiplied by $k$. Their joint order is $q/k$. Therefore
$$
 p_\beta(t;X)\le p_{\beta'}(kt;x/k,X_{\ne i}),
       \qquad \beta'=(0,k\beta_{\ne i}) .                        \tag{3}
$$
In (3) the first fraction in the new spatial triple is zero. The determinant preserves the four-volume, and the site-counting constants and common bulk term agree. The exchanged transfer is the Wilson transfer on the skew spatial quotient. Its spatial plaquettes are multiplication factors on the two ends and its time plaquettes give the positive kinetic kernel followed by gauge averaging, as in [the transverse shift comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_shift.md). It has nonnegative spectrum and a strictly positive kernel. The spatial translation acts by a measure-preserving permutation of the field coordinates and commutes with the transfer. The absolute trace bound after dropping this unitary proves (3).

**A charge estimate at fixed cross section.** We give the part of [K1282](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_rational.md#8-ground-characters-and-an-independent-charge-gap) needed here. It uses a root of the particular translation, so we need no representation of the full continuous translation group in the limit. Suppose at this fixed geometry the Perron-normalized trace $z(r)$ of the exchanged transfer at an earlier physical clock $r$ is eventually at most $B$, for some $B\ge1$. Let $M$ be an integer with $M>eB$. In the physical energy units of each sufficiently fine cutoff, every level charged under $U$, the translation by $b v/k$, has
$$
                          E\ge 1/(rM^2).                          \tag{4}
$$
Here and below clock lengths in a cutoff inequality denote the actual tick count times the mesh. Divisibility gives a commuting translation $V$ by $b v/(kM!)$ with $V^{M!}=U$. A common eigenfunction charged under $U$ has $V$ character of order greater than $M$.

For detail, conjugate the transfer by its strictly positive Perron eigenfunction and normalize to get a reversible Markov step $K$ with stationary density the square of that eigenfunction. The eigenfunction is translation invariant by uniqueness. Let $N$ be the tick count at time $r$ and take $f$ a unit eigenfunction as above. For $1\le j\le M$ set $f_j=|f|(f/|f|)^j$, assigning zero at zeros. This scalar map on $\mathbb C$ is $j$-Lipschitz by separating radii and using $|u^j-w^j|\le j|u-w|$ on the unit circle. Hence the Dirichlet form of the one-tick step on $f_j$ is at most $j^2(1-e^{-rE/N})$, by the squared-difference formula. If $rE<1/M^2$ then
$$
       \langle f_j,K f_j\rangle\ge1-j^2(1-e^{-rE/N})\ge1-1/N .
$$
By spectral Jensen $\langle f_j,K^N f_j\rangle\ge(1-1/N)^N$. These vectors and the constant are orthonormal, since their $V$ characters are distinct. Thus $z(r)\ge1+M(1-1/N)^N>B$ for all sufficiently large $N$, a contradiction. This proves (4), including for an arbitrarily small first gap in the invariant sector.

It follows that the trace twisted by $U$ in Perron units at $l\ge r$ is bounded below by
$$
                1-B\exp[-(l-r)/(rM^2)].                          \tag{5}
$$
The invariant terms include the Perron vector, and the sum of absolute weights of the charged terms is bounded by the subtracted quantity. In (4)–(5) $B,M$ may depend on the fixed spatial geometry but are independent of the mesh. The large divisibility requirement on the mesh is used only for fixed parameters.

## 3. Removing dependence on the order of the spatial limits

A return estimate extends one sufficiently favorable rectangle to **every** larger spatial rectangle. Use the $i$ reading of §2. At a shorter spatial length $A>kR$, a larger length $x\ge A$, and all other periods at least $R$, apply [A3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift) to the twist at clocks $A/k,x/k$, using earlier untwisted clock $R$. The spatial quotient and twist are fixed as $x$ varies. Let $w(x)$ be the shifted pressure and $w_0(kR)$ the untwisted pressure in this reading. The volume-normalized inequality is
$$
 w(x)\ge w(A)-\frac{kR}{A-kR}(1-A/x)\,[w_0(kR)-w(A)] .          \tag{6}
$$
Indeed the coefficient of $w(A)$ is $(x-kR)A/[x(A-kR)]$ and the coefficients sum to one. This holds first in ticks using even approximants, with any common linear pressure subtraction. On the untwisted slice drop the remaining transverse shifts in the $kt$ reading. Thus $w_0(kR)\le C_0/R^2$ in upper mesh limit by ordinary pressure monotonicity. A lower bound on $w(A)$ above $-1$ loses at most $(1+C_0/R^2)kR/(A-kR)$ in passing to any $x\ge A$. All bounds can be applied to lower limits, keeping the unchanged spatial ticks identical within each comparison.

We prove (1) by induction on the number of nonzero components of $\beta$. For none it is the ordinary pressure infimum. Otherwise take an active $i$. Equation (3) and induction give the upper bound. For a lower bound fix $0<\epsilon<1/8$. The untwisted pressure on the right of (3) has lower mesh limit at least $p_1(qt)-\epsilon$ once all three spatial lengths there exceed some $B_0$, by induction. Fix the other two spatial lengths above $B_0$, as large as desired. Their values are kept fixed in the next step.

Let $h$ be the log Perron eigenvalue of the exchanged transfer in physical units after bulk subtraction, divided by its spatial volume. At every cutoff, the log partition minus that linear term decreases with the clock. Thus for $l_0>R$ the untwisted pressure gives
$$
 h\ge\frac{l_0 w_0(kl_0)-R w_0(kR)}{l_0-R}.
$$
Apply the preceding bounds at any fixed $l_0>B_0$, then let $l_0\to\infty$. This gives $\liminf h\ge p_1(qt)-\epsilon$. In particular $z(R)$ is bounded uniformly through refinement of this fixed spatial quotient, since its log is $R$ times the spatial volume times $w_0(kR)-h$. This is where the induction supplies the needed lower control on the ordinary transfer of a skew slice.

By (5), at all sufficiently large fixed $x$ the shifted trace in Perron units is at least $1/2$ eventually. Its log divided by four-volume is therefore at least $-(\log2)/(t x\prod_{h'\ne i} X_{h'})$. Choose one such $x$ so large that the lower mesh limit of $w(x)$ is at least $p_1(qt)-2\epsilon$. We have produced a single rectangle whose shortest spatial side can be required to exceed any prescribed constant. The initial two lengths may be chosen before the possibly much larger third length.

Now enlarge all three spatial lengths from this rectangle, one by one. Choose the minimum starting size so large that each loss in (6) is below $\epsilon$. All intermediate lower bounds are then above $-1$. Hence every larger rectangle has lower mesh limit at least $p_1(qt)-5\epsilon$. This proves the desired joint lower limit. The argument is uniform in the sense of approximants specified in §1. One can start with any proposed larger rectangle and round the intermediate lengths on that same mesh, matching unchanged periods exactly. The bound on $z(R)$ above is uniform for these roundings by the two displayed pressure bounds at fixed geometry. No common limiting skew law has been assumed.

## 4. A quantitative regime on cubic slices

Take just one nonzero component of order $q$, with spatial periods all equal to $P$. Define
$$
      a=qt,\qquad H=P/q,\qquad \Lambda=\log(H/a).
$$
Increase $R$ to at least one before choosing $C_0$. For $t>R$, $\Lambda\ge400 C_0 a^2$, put
$$
             U=\sqrt{\Lambda/(100 C_0)}.
$$
Then $2a\le U\le H$. We claim
$$
 \boxed{\displaystyle
     p_1(a)-\frac{72C_0+4\log2/(tP)}{U^2}
           \le p_\beta(t;P,P,P)\le p_1(a)+\frac{6C_0}{H^2}.}    \tag{7}
$$
For any sequence of fixed geometries with $qt=o(\sqrt{\log(P/(q^2t))})$ and $\Lambda\to\infty$ this gives
$$
      a^2 p_\beta(t;P,P,P)=d(a)+O_{C_0}(a^2/\Lambda).
$$
In particular if $qt\to\infty$ the left side tends to $D_\infty$. There is no need to know the rate of convergence of $d$ itself.

For the upper bound exchange axes, drop the twist, shorten both transverse periods to $H$, and apply [the full-volume remainder (2)](WILSON_BULK_TRACE.md#2-a-two-sided-remainder), in the form $0\le p_4(a,L,L,L)-p_1(a)\le6C_0/L^2$ at $L\ge a$. For the lower bound first keep both spectators at $U$. In the exchanged reading the spatial torus is rectangular of lengths $a,U,U$. Its earlier trace at time $a$ has
$$
    \limsup\log z(a)\le a^2 U^2 p_4(a,a,U,U)
            \le 6 C_0 U^2 .
$$
Here the vacuum correction is nonnegative and one can shorten both spectator periods to $a$ and use the [cube bound](WILSON_BULK_TRACE.md#2-a-two-sided-remainder). Take $B=e^{\Lambda/10}$ and $M=\lceil e^{\Lambda/5}\rceil$ in (5) with the mesh convention there. We have $6C_0 U^2<\log B$, $M>eB$ and $(H/a-1)/M^2\ge e^{3\Lambda/5}/8>\Lambda$. The residual is at least $1/2$ eventually. The largest bulk-subtracted exponent per spatial volume in the exchanged reading tends to $p_3(a,U,U)\ge p_1(a)$ by the [ordinary long-clock limit](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures). Consequently at spectators $U,U$ the lower bound is $p_1(a)-(\log2)/(tP U^2)$.

The two spectator axes are untwisted, so (6) applies with $k=1$, $A=U$ and earlier length $U/2$. At the earlier period drop the twist in the exchanged reading and shorten the other large sides to $U/2$. The pressure is at most $p_1(a)+24C_0/U^2$. If the initial lower error against $p_1(a)$ is $e$, the new lower error is at most $2e+24C_0/U^2$. Applying this twice yields (7).

The estimate applies at very long spatial periods compared with the clock. It does not cover $t=P/(\log P)^3$ at a fixed positive integer $q$.

## 5. Implications and remaining issue

For any fixed nontrivial rational vector $\beta$ let $J_\beta(t)$ be the exponent on the left of (2). The thermal pressure at every $t>R$ is recovered from the same translation at a sequence of clocks,
$$
  d(t)=\sum_{i=0}^{n-1}q^{-2i}J_\beta(q^i t)+q^{-2n}d(q^nt).
$$
This follows by telescoping (2), and the remainder lies between zero and $C_0 q^{-2n}$. In particular $D_\infty$ is the limit of $J_\beta(t)/(1-q^{-2})$ at large $t$. By [the local clock comparison (11)](WILSON_LOCAL_CLOCK.md#7-size-of-the-outstanding-estimate), a vanishing rate in this normalization is equivalent to excluding the contribution of order $L^2$ to the elongated clock curvature per elongation. A positive $D_\infty$ would require an exponential cancellation of every such fixed-order translation. On one axis, (7) gives this conclusion even on the displayed growing family. The upper bound on the **absolute** characteristic ratio obtained by dropping a twist alone cannot rule out this cancellation. No lower estimate strong enough to prove $D_\infty=0$ is established here. Even that equality would leave the smaller scale required for a physical mass gap unresolved.

For a finite check on the denominator, take a tensor product of $n$ copies of a symmetric positive two-state transfer with eigenvalues $1,\lambda$ in $(0,1]$. A cyclic shift of order $q$ permutes the $n$ factors in $n/q$ cycles of length $q$. Each cycle in the twisted trace at time $t$ contributes $1+\lambda^{qt}$. The ordinary trace is $(1+\lambda^t)^n$. This example tests the multiplied time and volume normalization without a spatial Wilson interaction.

Run `python3 -B scripts/wilson_skew_area.py` for the [record](data/wilson_skew_area.json). The finite checks concern generator changes, the charge and return inequalities, and the pressure error budget. They do not evaluate the weak-coupling Wilson integrals.
