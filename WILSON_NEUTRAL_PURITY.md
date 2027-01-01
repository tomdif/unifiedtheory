# Recovering the full decay exponent from neutral Wilson purity

24 December 2026 AST · Proof for review · [Earlier neutral criterion](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md) · [Sparse amplification](WILSON_SPARSE_PURITY.md) · [Finite checks](scripts/wilson_neutral_purity.py) · [Lean calculations](UnifiedTheory/Audit/WilsonNeutralPurity.lean)

## 1. The result and the symmetry issue

Take the ordinary four-dimensional periodic $SU(2)$ Wilson lattice with probability Haar and isotropic weight $e^{b\operatorname{Tr}U_p/2}$ at any real $b\ge0$. For a time circle of length $s$ and spatial cube of side $2s$ let $Z^0$ denote the partition restricted to the electric-neutral space in that time direction. Use the neutral purity deficit
$$
 F^0_s(b)=1-\frac{Z^0(2s;2s,2s,2s)}{Z^0(s;2s,2s,2s)^2}.
$$
For a direction $x$ we also write $Z^x$ for the neutral partition defined relative to $x$. The issue in [Gemini Route D, W41-2E](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE41_SINGLE_DOUBLING_AND_TORELON_AUDIT_OF_MOVING_LEGENDRE.md) is real. The neutral projection distinguishes a time direction. One cannot use the permutation step in the [sparse proof](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides) with $Z^x$ unchanged.

We prove three statements. Throughout, $\Lambda(X)$ is the ordinary top transfer value on spatial triple $X$, $z$ denotes a partition divided by $\Lambda(X)^T$ at time $T$, $U=z-1$, and the gap is minus the log of the second eigenvalue in these units. A missing excitation has infinite energy.

1. **One cube.** There are absolute $\epsilon>0$ and $s_0$ such that $s\ge s_0$ and $F_s^0(b)\le\epsilon$ give
$$
       \gamma_L^0\ge5/s,\qquad U^0(T;L,L,L)\le e^{-5T/s}
       \qquad (L\ge 2\lceil3s/2\rceil,\quad T\ge L/2).             \tag{1}
$$
One of two permutation-invariant traces containing the neutral transfer has the same bounds. If $F_s^0$ stays below $\epsilon$ on **all** of $[0,b]$ at this same $s$, the ordinary transfer has (1) on that entire interval. The threshold $\epsilon$ and starting size are ineffective.
2. **Sparse exponent.** At a fixed coupling suppose $F_s^0\le e^{-ms+o(s)}$, $m>0$, on any unbounded set of integers. Then $\liminf_{L\to\infty}\gamma_L^0\ge m$, with $U^0(T;L,L,L)\le e^{-\alpha T}$ for every $0<\alpha<m$, all sufficiently large $L$ and every $T\ge L/2$. The ordinary periodic local limits have a simple vacuum and energy exclusion $(0,m)$ on the time reflection space. If just one sufficiently large test in part 1 holds throughout the preceding coupling interval, the **full** ordinary spectrum has the sparse conclusion too.
3. **Extra sectors.** In the successful symmetric trace, the part outside the neutral $SU(2)$ transfer satisfies
$$
 U^\diamond(T;L,L,L)-U^0(T;L,L,L)
             \le 3\exp[-g L T/(6k)],\qquad
 k=\max\left(t_*,\left\lceil\frac{4\log(gL)+2}{g}\right\rceil\right),  \tag{2}
$$
where $g=5/s$ and $t_*=\lceil3s/2\rceil$ from any one successful test. Use $gL\ge1,\ L\ge4k,\ T\ge 2k$. In particular at time $L/2$ these contributions are smaller than every fixed exponential in $L$. The proof of (2) works for any input $g,t_*$ giving (1) for the symmetric trace on $L\ge2t_*$. At a varying mesh, if $g t_*$ stays between two positive constants and $g$ stays bounded, the suppression at $T=L/2$ is at least of order $\exp[-c(gL)^2/\log(gL)]$ for $gL$ large.

These are conditional implications. The new steps are the choice of a symmetric trace at the **original cube**, the flux estimate (2) and the preservation of the rate in the ordinary local limit. The neutral test itself is a dynamical input. Section 7 explains its relation to the real pressure tests.

## 2. The two symmetric traces

We recall the [twist identities N1–2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md). Six bits $\omega_{ij}$ specify closed center sign backgrounds modulo link sign changes. Write $Z_\omega$ for the Wilson integral with this choice of plaquette signs, $Z=Z_{\omega=0}$. In a time reading $x$ let $a$ be the three bits involving $x$, $m$ the others. With $T_m$ the positive transfer in spatial magnetic sector $m$, $U_a$ the electric seam flips and $P_e$ their eight character projections, we have
$$
 Z_{m,a}=\operatorname{Tr}(U_aT_m^t),\quad
 P_e=2^{-3}\sum_a(-1)^{a\cdot e}U_a,\quad
 Z^x=2^{-3}\sum_a Z_{0,a}=\operatorname{Tr}(P_0 T_0^t).
$$
Each signed Boltzmann weight is positive, and the seam flips commute with the transfer. Erasing all twists involving one chosen direction increases the integral weakly, by removing a unitary insertion. In particular $0<Z_\omega\le Z_{ij}\le Z$ whenever $\omega_{ij}=1$, by erasing at the two other coordinates. Here $Z_{ij}$ has just the indicated bit set.

Our symmetric choices are $Z$ itself and
$$
             Z^*=2^{-3}\sum_\omega Z_\omega
                    =\sum_m \operatorname{Tr}(P_0 T_m^t).        \tag{3}
$$
The latter is an ordinary positive power sum with **unit multiplicities** in every direction. Both include the neutral transfer, including the simple vacuum of $T_0$. The magnetic sectors have spectral radii at most $\Lambda$, by the integral comparison at arbitrarily long times. Hence the same $\Lambda$ is appropriate even if a top level is repeated. We have $Z/8\le Z^x\le Z$ and $Z^x\le Z^*\le8Z$.

The neutral partition $Z^x$ has another useful property. Read it along $y\ne x$. Two of the three twist bits being averaged specify four possible static magnetic backgrounds. The remaining $xy$ bit gives projection onto the invariant subspace for that single seam. Thus $Z^x$ read along $y$ is **one quarter** of a positive power sum with unit multiplicities. In particular the zero magnetic sector in this sum includes every ordinary state whose electric $x$ bit is zero.

## 3. A dichotomy on the same four-cube

We first prove the sequential assertion
$$
 s\to\infty,\quad U^0(s;2s,2s,2s)\to0
 \quad\Longrightarrow\quad
 \min\big(U(L;L,L,L),U^*(L;L,L,L)\big)\to0,\qquad L=2s.          \tag{4}
$$
Couplings can vary arbitrarily. Set $\Lambda=\Lambda(L,L,L)$ at that index. Choose two axes $x,y$ and keep the last two lengths $L,L$. For integer lengths $a,d$ on $x,y$ define
$$
              A_L(a,d)=Z^x(a,d,L,L)/\Lambda^{ad/L}.
$$
The scalar in the denominator is exponential in each length. We work in units of $L$.

### Compactness with just one variable spatial side

Write $\xi=U^0(s;L,L,L)$. Then $1\le A_L(a,L)\le1+\xi$ for $a\ge s$. For $a\ge L$, the terms in the transverse power sum, after normalization and before taking their powers, are at most one. Indeed the ordinary top value for spatial lengths $a,L,L$ is at most $\Lambda^{a/L}$ by the spatial power inequality $Z(a,d,L,L)\le Z(L,d,L,L)^{a/L}$ and $d\to\infty$. The magnetic top values obey the same bound. Similarly the axial terms are at most one for $d\ge L$. We also have
$$
 A_L(a,s)\le [8(1+\xi)]^{a/L}\quad(a\ge L),\qquad
 A_L(s,d)\le [8(1+\xi)]^{d/L}\quad(d\ge L),                        \tag{5}
$$
by applying the ordinary spatial power inequality to $Z$ and $Z(s,L,L,L)/\Lambda^s\le8(1+\xi)$.

Take a subsequence of any given sequence. For rational $q,r\ge1$ let $A(q,r)$ be the simultaneous limits at $a=\lfloor qL\rfloor,\ d=\lfloor rL\rfloor$. At fixed $q$ the $r$ reading has the form $\frac14\sum_j b_j^r$ with $0<b_j\le1$, analytic on $\Re r>1/2$. At fixed $r$ the $q$ reading is $\sum_j c_j^q$ with $0<c_j\le1$, on the analogous half-plane. Indeed extract each list of normalized eigenvalues raised to $L$ in decreasing order and omit limiting zeros. The uniform bound at exponent $1/2$ in (5) bounds the count above any positive threshold and makes the remaining tail uniformly small on compact subsets of the half-plane. A diagonal extraction over the rational spectators suffices. Rounding lengths changes the limiting exponents by zero.

### Transferring rank one and using the quarter weights

We include the [order-of-vanishing argument of N10](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md#3-propagating-one-surviving-neutral-level). For rational $q\ge1$ put
$$
         H_q(r)=\big(A(q,r)^2-A(2q,r)\big)/2.
$$
This is analytic near $r=1$ and $H_q(1)=0$. For rational $r\ge1$ it equals $\sum_{i<j}(c_i c_j)^q$. If one $H_q$ vanishes identically they all do. Otherwise the finite positive orders $v(q)$ at one satisfy, for rational $p,q\ge1$ and rational $0<\alpha<1$,
$$
 v((1-\alpha)p+\alpha q)\ge(1-\alpha)v(p)+\alpha v(q),\qquad
                   v(2q)\ge2v(q).
$$
These follow from Hölder and $H_{2q}\le H_q^2$ as rational $r\downarrow1$. A finite concave function on the rational interval has bounded secant slopes on compact interior intervals, by using one exterior point on either side. Integer values then force constancy on the interior, contradicting the doubling inequality. Therefore every $H_q$ vanishes. In particular
$$
                        A(q,r)=A(1,r)^q .                           \tag{6}
$$

Here the quarter weights remove the need for a second limit through larger and larger spatial cubes. At $q=1$, the transverse reading contains its ordinary vacuum with weight $1/4$, so $1/4\le A(1,r)\le1$ for $r\ge1$. For every fixed integer $q\ge1$, (6) then stays at least $4^{-q}$ as $r\to\infty$. By summability the transverse list for this $q$ contains at least one term $b_j=1$, so $A(q,r)\ge1/4$ for every $r\ge1$. Letting integer $q$ tend to infinity **in (6)** forces $A(1,r)=1$. Thus the transverse sum at $q=1$ consists of exactly four unit terms and no other surviving term.

### Resolving the eight electric characters

At the original four-cube extract the eight limits $p_e$ of $\operatorname{Tr}(P_e T_0^L)/\Lambda^L$, where the time reading is now $y$. Positivity of all temporal twists gives $0\le p_e\le p_0=1$. If the electric $x$ bit of $e$ is zero, this sector occurred in the transverse list just proved to have only unit terms. Its limit is an integer, hence zero or one. This also follows by taking the subsequence with each of the four surviving terms labeled by magnetic and electric character, since the remaining sum vanishes. By cubic symmetry this covers every $e$ except $111$.

If any nonzero character among those covered has $p_e=1$, the sum of limiting normalized temporal twists with $a\cdot e=1$ vanishes by Fourier inversion. Every term is nonnegative. Permutation symmetry now gives zero for every single temporal twist. On the four-cube this holds for all six single twists and hence, by erasure, for every nonzero twist. Equation (3) gives $z^*\to1$ since $z^0\to1$. If instead all those nonzero characters have zero weight, a double temporal twist has limiting normalized weight $1+p_{111}$ and a single temporal twist $1-p_{111}$. The former cannot exceed the latter by erasure, so $p_{111}=0$ and $z\to1$. This proves (4) by the subsequence criterion.


## 4. Amplification and continuity from zero coupling

For any of these positive time traces define $R=2\log z(s)-\log z(2s)$. Then $\log z(s)\le R\le2\log z(s)$. In particular $F_s^0\le\epsilon$ implies $\xi\le\epsilon/(1-\epsilon)$. By (4) there are $s_0\ge1000,\ 0<\epsilon\le1/2$ such that one symmetric choice $D\in\{Z,Z^*\}$ has
$$
                           U^D(L;L,L,L)\le10^{-20}.                 \tag{7}
$$
Otherwise take $s\ge j,\ F_s^0\le1/j$ violating (7) as $j\to\infty$.

The two closed alternatives (7) are disjoint. On the four-cube a single twist divided by $\Lambda^L$ is at least $2z^0-z$, by reading it as a temporal flip. In (3) retain the neutral term and three single spatial twists to get $z^*\ge z^0+3(2z^0-z)/8$. Thus even $z\le1.1$ implies $z^*\ge1.3375$. The top value and all integrals are continuous in the coupling by compactness at fixed volume and operator norm continuity. At $b=0$, $z=1$ and $z^*=8$. If the same neutral test holds along $[0,b]$, connectedness forces the ordinary alternative everywhere on that interval.

The following elementary spatial estimate is useful twice. For a symmetric choice $D$, time $u$, one spatial length $v>u$ and two fixed spectators, enlarge $v$ to $w\ge v$. Then
$$
               \log z^D(u;w)\le\frac{w}{v-u}\log z^D(u;v).         \tag{8}
$$
Indeed $(v/u)\log D(u;w)-\log D(v;w)$ is at least $(v/u-1)\log z^D(u;w)$ by decreasing normalized powers. The first partition satisfies $D(u;w)\le D(u;v)^{w/v}$ by the unit multiplicities in the spatial reading. The second equals $D(w;v)$ by symmetry. After cancellation of the old vacuum the upper bound is $(w/u)\log z^D(u;v)-\log z^D(w;v)$, proving (8).

At $t_*=\lceil3s/2\rceil$, log convexity of the excited sum and $z^D(s)\le64(1+\xi)\le128$ on side $L$ give $U^D(t_*)\le\sqrt{128\cdot10^{-20}}$. Enlarge each side from $L$ to $2t_*$ using (8). Every factor is at most seven. At the resulting spatial cube,
$$
 R^D_{t_*}\le2\cdot7^3\sqrt{128\cdot10^{-20}}<e^{-12}\le h_2(12),
 \qquad h_2(x)=2\log(1+e^{-x})-\log(1+e^{-2x}).
$$
Apply the [sparse finite comparison](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides) to $D$. Its proof uses positive power sums with unit multiplicities, permutation symmetry and the common top eigenvalue, all available here. Since $(12-3.01)/t_*\ge5/s$, this yields (1) and its symmetric extension. The small initial ceiling also excludes a second top term in the successful trace on the large cubes.

## 5. A short clock in the direction of a flux

Suppose $U^D(t;n,n,n)\le e^{-gt}$ at all integer $n\ge2t_*, t\ge n/2$. Fix $L,k$ as in (2). Put $a=2k$ and $r=L/k\ge4$. We have $gk\ge 4\log(gL)+2\ge2$, so $2r^2\le e^{gk/2}$. At clock $k$, enlarge two spatial sides from $2k$ to $L$ by (8). Then
$$
 \log z^D(k;a,L,L)\le r^2 e^{-gk}\le\tfrac12 e^{-gk/2}.
$$
Consequently $U^D(k;a,L,L)\le e^{-gk/2}$, using $e^x-1\le2x$ for $0\le x\le1/2$. Taking powers of just the excited weights gives
$$
                        U^D(L;a,L,L)\le e^{-gL/2}.                \tag{9}
$$
At clock $a$ enlarge three sides from $2a$ to $L$ to obtain $\log z^D(a;L,L,L)\le(r/2)^3 e^{-2gk}\le1/2$, so $z^D(a;L,L,L)\le2$.

Here are the flux numerators $D_i$ for a distinguished spatial direction $i$ and time $x$.

* For $Z$ select the electric $i$ bit equal to one, giving $D_i=(Z-Z_{xi})/2$.
* For $Z^*$ select the magnetic bit on the complementary pair $j,k'$ of spatial axes equal to one, giving $D_i=2^{-3}\sum_{\omega:\,\omega_{jk'}=1} Z_\omega$. This is the sum of the corresponding magnetic-sector neutral traces.

Each numerator is a positive sum of levels of $D$ excluding the ordinary vacuum. Both the numerator and the denominator are invariant under **interchanging the two lengths $x,i$ together with their roles**. For the second numerator the bit selected is untouched by that interchange. Hence
$$
 \frac{D_i(a;L,L,L)}{\Lambda(L,L,L)^a}
 =z^D(a;L,L,L)\frac{D_i(L;a,L,L)}{D(L;a,L,L)}
 \le 2 e^{-gL/2}\le e^{-gL/3}.                                  \tag{10}
$$
The comparison uses (9) in the new normalization, avoiding any estimate of a ratio of two vacuum values. Raise the selected weights to $T/a\ge1$. Summing the three bounds counts every extra sector at least once, proving (2). Only integer periods are used, even when the exponent for comparing two power sums is fractional.

### Recovering the sparse exponent

Fix $b$ and take one sufficiently large successful neutral test from the assumed sparse sequence. This fixes $D,t_*,g$ independently of all later tests. In (2), $k=O_g(\log L)$ as $L\to\infty$ at fixed $t_*$. For all later tested $s$, use $L=2s$ and $T=s$. Then
$$
 U^D(s;2s,2s,2s)
       \le F_s^0/(1-F_s^0)+3e^{-g(2s)s/(6k)}
       \le e^{-ms+o(s)} .
$$
The [sparse calculation](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides) now recovers every rate $\alpha<m$ for $D$, hence also for the neutral transfer, on all sufficiently large cubes. In particular there is no fixed numerical loss in the exponent from the qualitative first test. The factor $1/\log L$ in the flux energy estimate does not affect this conclusion.


## 6. Preserving the rate for local observations in the ordinary measure

Even if $D=Z^*$, the actual local law used in this section is the **ordinary** periodic Wilson law. We give the argument because the rate for a second state in an arbitrary electric character could be smaller than the neutral gap. We can avoid that loss by first comparing a whole marked strip, including all fixed separations, to the ordinary vacuum.

Use the normalization $T=T_0/\Lambda$, with real positive unit vacuum $\psi$. Write $l$ for the spatial cube side and set $t=\lceil l/2\rceil$. Suppose the neutral gap is at least $\alpha>0$ and $\operatorname{Tr}T^t\le C$ on all sufficiently large cubes. Both follow for any $\alpha<m$ from §5 and $Z\le8Z^0$. For a bounded reading $|F|\le1$ in a strip of width $w$, let $B_F$ be its normalized transfer insertion. Then $|B_F(u,v)|\le T^w(u,v)$, in particular $\|B_F\|\le1$. A gauge-invariant reading in a fixed contractible spatial box commutes with the seam flips by moving the seams away. This applies to any finite set of fixed local readings for sufficiently large $l$.

Take a joint real eigenbasis for the ordinary transfer and electric flips. If $f$ has energy $E$ and norm one, $|f|$ is neutral. For integer $d\ge1$,
$$
 \||f|-\psi\|^2\le2(1-\langle |f|,\psi\rangle^2)
         \le\frac{2(1-e^{-dE})}{1-e^{-d\alpha}}.
$$
This is [the modulus estimate N3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md#2-at-most-one-very-low-state-in-each-electric-sector), by positivity and the neutral gap. The pointwise difference $|f(u)f(v)|-f(u)f(v)$ is nonnegative. Kernel domination as in [N8](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/local.md#1-local-insertions-on-slow-states) gives
$$
 \left|\langle f,B_F f\rangle-\langle\psi,B_F\psi\rangle\right|
 \le 1-e^{-wE}+2\sqrt{\frac{2(1-e^{-dE})}{1-e^{-d\alpha}}}.        \tag{11}
$$

On the ordinary four-cube the expectation is $\operatorname{Tr}(B_F T^{l-w})/\operatorname{Tr} T^l$. For $E>l^{-1/2}$ the absolute numerator contribution is at most $C e^{-(l-w-t)/\sqrt l}$ by the trace bound. The corresponding denominator tail is bounded the same way. For $E\le l^{-1/2}$ the right side of (11) tends uniformly to zero at fixed $w,d$. Replacing the numerator weight $e^{-(l-w)E}$ by $e^{-lE}$ costs a relative error at most $e^{w/\sqrt l}-1$. Summing and dividing gives
$$
                 \mathbb E_l F-\langle\psi,B_F\psi\rangle\to0.
$$
There is no count of exceptional states in this argument.

For $F_1,F_2$ separated by $h$ empty ticks, use this result with $B_F=B_{F_1}T^h B_{F_2}$ and $w=w_1+h+w_2$, and with the single insertions separately. **Hold $h$ fixed while $l\to\infty$.** In the resulting vacuum pairing $B_{F_2}\psi$ is neutral. After subtracting the vacuum term the covariance is bounded by $e^{-\alpha h}$ for every $h$. For a reflected pair of centered local readings, positivity of the energy measure excludes support in $[0,\alpha)$, since any positive mass strictly below $\alpha$ would violate this bound at large $h$. Use density of the local reflection vectors and let $\alpha\uparrow m$. The vacuum is simple on that space. The argument applies to gauge-invariant readings, or to the local gauge averages of cylinder readings on disjoint time supports.

The fixed-width comparison also works in physical units with $D_0\ge1$ ticks per unit. If $l=P D_0$, $P\to\infty$, take $d=\lceil D_0\rceil$, gap $\alpha/D_0$, cutoff $E\le P^{-1/2}/D_0$ and $w=O(D_0)$. The errors just estimated vanish uniformly when the physical widths and separations are fixed and the trace bound is uniform. Additional tightness, field normalization, reconstruction and identification assumptions are required to transfer this to continuum Yang–Mills fields.

## 7. Neutral one-sided pressure tests

In [the one-sided Legendre test](WILSON_ENDPOINT_PRESSURE.md#1-a-real-prediction-error) replace the ordinary deficit everywhere by $F_s^0(\psi(x))$, using $t=s$ even. The neutral time trace has positive powers with the same top eigenvalue. On the initial interval the [small-disk trace bound](WILSON_TANGENT_TRACES.md#1-a-finite-volume-bound) already holds on the neutral space. Negative small arguments may also be treated directly by that bound. For real nonnegative arguments $0\le F_s^0\le1$. The real approximation proof is unchanged. Assume the coordinate $\psi$ is increasing, continuous and covers the target interval from zero.

* If $\log M=o(s)$ on an unbounded sequence in that test with $n=\lfloor\sigma s\rfloor$, it bounds $F_s^0$ exponentially and uniformly on every fixed interval from zero through $\psi(X)$, $X\ge\ell$. The uniform bound on the left edge covers $[0,\ell]$. Thus the symmetric choice is ordinary by §4. At $\psi(X)$, §5 yields
$$
        \liminf_{L\to\infty}\gamma_L\ge
                   (\sigma u/c)e^{-\kappa X}
$$
for the **full** ordinary transfer, with the constants of the one-sided test.
* If $M$ stays bounded at all sufficiently large even $s$, choose the large fixed threshold $Q_0$ in that proof so that its deficit bound is below the absolute $\epsilon$ of §4 for $Q\ge Q_0$. Use the least even $s\ge(Q_0+1)e^{\kappa X}/\sigma$. Then the entire interval is covered and (1) holds for the ordinary spectrum. Hence at all large $X$ and $L\ge A e^{\kappa X}$ the gap is at least $a_0 e^{-\kappa X}$ for fixed $A,a_0>0$. These constants are ineffective here.

This removes the need to estimate the electric flux contributions in those **real** tests. The uniform Wilson estimate of $M$ at increasing coupling remains open. Continuity from zero is essential to this argument for selecting the ordinary spectrum. At an isolated coupling the neutral data alone give the alternatives in §1.


## 8. Reproduction and checks

Run from the repository root.

~~~sh
work=$(mktemp -d)
python3 -B scripts/wilson_neutral_purity.py --bits 160 > "$work/160"
python3 -B scripts/wilson_neutral_purity.py --bits 256 > "$work/256"
cmp "$work/160" data/wilson_neutral_purity.json
cmp "$work/256" data/wilson_neutral_purity.json
lake build UnifiedTheory.Audit.WilsonNeutralPurity
lake env lean scripts/CheckWilsonNeutralPurity.lean
~~~

The two runs agree with the [record](data/wilson_neutral_purity.json). The [control program](scripts/wilson_neutral_purity.py) checks the character alternatives by exact interval intersection for the potentially fractional weight at $111$. It tests indexing on the 64 twist backgrounds of a small binary gauge example and its rotation, enumerating all 32768 distinct plaquette coboundaries on each. A product of independent plane models checks permutation effects with all four lengths different. These are controls for the identities and multiplicities. They estimate no physical $SU(2)$ purity.

[Fifteen Lean deductions](UnifiedTheory/Audit/WilsonNeutralPurity.lean) include a four-point proof of the integer-order obstruction, the character alternatives, separation of the two tests, the enlargement factor, the flux switch and the whole-strip comparison. The [axiom check](scripts/CheckWilsonNeutralPurity.lean) returned only the standard three axioms. For the four-point proof, if $b=v(2)$, use $k=b+1$ and the orders at $1,2,2+1/k,4$. The chord from two to four forces the third order strictly above $b$, hence at least $b+1$. The chord through two between the first and third points makes that impossible. Analytic extraction, the transfer identities and the limit arguments are external to the Lean file.

As a further consequence of the ordinary alternative alone, the [Wilson loop estimate](WILSON_RECTANGLE_FLUX.md) gives an infinite-volume decay exponent proportional to area divided by its logarithm.

