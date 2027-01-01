# A permutation-invariant trace that retains the neutral Wilson sector

25 December 2026 AST · Proof for review · [Improved two-flux threshold](WILSON_MAGNETIC_SHIFT.md) · [Twist identities](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md#1-sign-conventions-and-two-traces) · [Integer one-box theorem](WILSON_FINITE_ENTROPY.md) · [Neutral purity](WILSON_NEUTRAL_PURITY.md)

## 1. Finite test without an electric vacuum assumption

Use the ordinary four-dimensional periodic $SU(2)$ Wilson action, any fixed coefficient $b\ge0$, normalized Haar. The six twist bits are the cohomology class of a closed plaquette sign background. Denote a class by the edge set of a graph on axes $0,1,2,3$, its positive partition integral by $Z_F$, and the ordinary one by $Z$. Axis zero will usually be time. Let $N(t)$ be the **neutral** partition for time $t$ on fixed spatial side $2s$, and define
$$
       P_s^0=\frac{N(2s)}{N(s)^2},\qquad
       \tau_s=\frac{Z_{\{23\}}-Z_{\{23,01\}}}{N(s)}
                     \quad\text{on }(s,2s,2s,2s).
$$
The two terms of the difference use a single **spatial** twist and that same twist with the disjoint temporal pair added. No infinite-volume value is needed.

**Sufficient test for review.** At any integer $s\ge3500$,
$$
              \boxed{\displaystyle
           \frac{P_s^0}{(1+7\tau_s/2)^2}\ge0.94}                       \tag{1}
$$
implies for every spatial cube of side $M\ge2s$,
$$
         \gamma^0_M\ge\frac{3}{80s},\qquad
         z^0_M(t)-1\le \exp(-3t/(80s))\quad(t\ge M/2).                \tag{2}
$$
Here $\gamma^0$ is the first energy above the Perron state **in the neutral sector**, and $z^0$ the neutral trace normalized by the ordinary Perron value to the time power. In particular $P_s^0\ge0.97$ and $\tau_s\le0.004$ suffice. All local gauge-invariant observables on a nonwrapping patch are center neutral, so (2) bounds their connected decay in the stationary vacuum and in limits thereof. It does not require a lower bound on winding energies.

There is a stronger direct test using a signed sum of the 64 integrals, with positive transfer spectra in **all four directions**. We also obtain an explicit separation between electric and magnetic alternatives on larger boxes. Both tests need estimates at the actual bare coupling. Neither has been verified for a refining Yang–Mills family at bounded physical size.

## 2. Matching the two fluxes

When time is $0$ write the temporal bits as $a_i=F_{0i}$ and the static magnetic bits as $m_i=F_{jk}$, with $\{i,j,k\}=\{1,2,3\}$. In particular a magnetic bit is labeled by the **missing** spatial axis. With $G=\mathbb F_2^3$ one has
$$
     Z_{m,a}=\operatorname{Tr}(U_a T_m^t),\qquad
     Z_{m}^{e}=\tfrac18\sum_{a\in G}(-1)^{e\cdot a} Z_{m,a}
                    =\operatorname{Tr}(P_e T_m^t)\ge0.               \tag{3}
$$
Indeed keep the three spatial signs as static plaquette signs on every time slice. Move the other signs to center flips $U_a$ on the final identification. The positive static half weights on either side of the positive projected electric transfer give a positive operator $T_m$ for every $m$. $P_e$ projects to electric character $e$ of the commuting flips. The same construction works in every axis. This is [the Wilson twist representation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md#1-sign-conventions-and-two-traces). Erasing all twists incident on any one vertex of the graph weakly increases the partition, since $Z_{m,a}\le Z_{m,0}$ in that clock. In particular $0<Z_F\le Z$. The top magnetic transfer values do not exceed the ordinary Perron value $\Lambda$ on those spatial periods, by taking long clocks at fixed spectators. The neutral partition in §1 is $Z_0^0$.

Use the quadratic polynomial modulo two
$$
       Q(F)= F_{01} F_{23}+F_{02} F_{13}+F_{03} F_{12}
$$
and the partition
$$
     \boxed{\displaystyle
       Z^\#=\tfrac18\sum_F(-1)^{Q(F)} Z_F
                           =\sum_{m\in G} Z_m^m .}                  \tag{4}
$$
The polynomial is the Pfaffian modulo two and counts the parity of disjoint edge pairs. In the selected clock it is exactly $a\cdot m$. It is invariant under all permutations of the four axes. Thus the signed integral sum has a positive spectral realization in each direction with **unit multiplicities**, the same top value $\Lambda$, and the ordinary neutral subspace as a summand. It is the projection retaining electric and magnetic labels that match. The other two symmetric power sums are $Z=\sum_e Z_0^e$ and $Z^*=\sum_m Z_m^0=\frac18\sum_F Z_F$. In particular
$$
                 N\le Z^\#\le Z^*\le8 Z\le64 N.                      \tag{5}
$$
The second inequality follows from positivity of the signed-background integrals before the Fourier transform. The last follows by retaining the ordinary term in $N$.

Write $P^\#_s=Z^\#(2s)/Z^\#(s)^2$ on the same spatial cube. The [integer finite-size proof](WILSON_FINITE_ENTROPY.md#1-statement) applies to (4) without modification. It uses power norm comparisons in every axis, normalized thermal lists with unit multiplicity, permutation symmetry and the common Perron normalization on each spatial triple. All hold by (3)–(4). Thus $P^\#_s\ge0.94$ gives (2), including the bound for **all** extra summands in (4). A repeated top value would already violate the test. No estimate on the gap of the ordinary electric sectors was used.

## 3. One difference controls all seven extra sums

Here is a uniform comparison on any rectangle. For each $i$ let $j,k$ be the other two spatial axes and put
$$
        D_i= Z_{\{jk\}}-Z_{\{jk,0i\}}\ge0 .
$$
Then
$$
     \boxed{\displaystyle
       \tfrac18\sum_i D_i\le Z^\#-N
                  \le\tfrac12\sum_{m\ne0}\min_{i:m_i=1} D_i .}        \tag{6}
$$
Fix $m_i=1$ and use $e_i$ for the unit bit. In any clock, at fixed spatial background,
$$
          |Z_{m,a}-Z_{m,a+u}|
                       \le Z_{m,0}-Z_{m,u}                           \tag{7}
$$
by (3) and the triangle inequality on the projected sectors. Hence
$$
  |Z_{m,a}-Z_{m,a+e_i}|\le Z_{m,0}-Z_{m,e_i}\le D_i.
$$
In the second step read the middle difference in the **$i$ clock**. The static twist in that clock consists of the single edge $jk$. All other possible edges of $m$ meet $i$. Inserting the edge $0i$ toggles one temporal bit. Applying (7) in the $i$ clock yields exactly the upper bound $D_i$. Equivalently, the cost of toggling an edge whose opposite is present is bounded by the cost with only that opposite present, by applying (7) once at each endpoint.

Fourier positivity gives $2Z_m^m\le Z_{m,0}-Z_{m,e_i}$, proving the upper bound in (6). For the lower bound take magnetic label $e_i$ in time zero. In $8Z_{e_i}^{e_i}$ pair terms with and without the $0i$ edge. Every difference is nonnegative by erasing the entire star at $i$, which in these graphs consists just of that edge when present. The difference with no other temporal bits is $D_i$. Sum over the three choices.

On the spatial cube the $D_i$ agree, and $Z^\#(s)\le(1+7\tau_s/2)N(s)$. Also $Z^\#(2s)\ge N(2s)$. This proves (1)–(2).

**A direct positive measurement.** In the law with static background $\{23\}$, the ratio $Z_{\{23,01\}}/Z_{\{23\}}$ equals one minus twice the thermal probability of the odd $1$ bit, by (3). Equivalently the difference in (1) is twice the unnormalized trace of the odd projection in that static background. The comparison (6) is what makes just one such measurement sufficient on a spatial cube.

## 4. The weak-seam start for the matching trace

In [the geometry of the weak-seam calculation](WILSON_WEAK_PURITY.md) take $N_{\rm side}=4L$, spatial volume $V=N_{\rm side}^3$, and put coefficient $g$ on the same step of each successive interval of length $L$. Let $T_{m,g}$ replace the electric kernel of $T_m$ on such a step, keeping the same static signs and weights. Write
$$
      A_{m,g}=T_m^{(L-1)/2}T_{m,g} T_m^{(L-1)/2},\qquad
      A_g^\#=\bigoplus_m P_m A_{m,g}.
$$
Use $Z^\#_g(jL)=\operatorname{Tr}[(A_g^\#)^j]$ where the power is taken before the trace, $j=2,4$. This is still (4) for the indicated periods by cyclicity and commutation. The two weakened ensembles use their own static signs. No permutation invariance of the inhomogeneous coefficients is required for this identity.

For $0\le g\le0.7453$ one has
$$
      \left|\log\frac{Z^\#_g(jL)}{Z_g(jL)}\right|
                 \le C g^4 V e^{-cL}.                               \tag{8}
$$
Here $Z_g$ is the ordinary inhomogeneous partition. Indeed in each graph with the static signs imposed spatially move the temporal flips to one of the weakened steps. Its integrated kernel changes only by the effect of an electric center flip of one endpoint field. Each cube term of [the local decomposition](WILSON_WEAK_PURITY.md#2-a-local-decomposition-including-derivatives) is unchanged because the flat center cochain restricts to a gauge transformation on the cube, separately in that layer. Only the last winding difference can change the logarithm, by at most $\epsilon=C g^4 V e^{-cL}$. Thus each temporal twist at fixed $m$ has integral between $e^{-\epsilon}$ and one times its untwisted-in-time integral. The upper bound follows from (3) applied to the positive block power. Spatial erasure still gives $Z_{m,0}\le Z_g$ by transfer along spatial axes, as the coefficients are invariant in those directions. The $m=0$ neutral summand lies between $e^{-\epsilon}Z_g$ and $Z_g$. Each $m\ne0$ summand is at most $(1-e^{-\epsilon}) Z_g$ by subtracting the constant temporal list in the Fourier sum. This proves (8), for example with right side $7\epsilon$.

It follows from [the improved estimate there](WILSON_WEAK_PURITY.md#7-improvement-from-the-second-ward-estimate) that
$$
        P^\#(g)=Z^\#_g(4L)/Z^\#_g(2L)^2\longrightarrow 1
$$
uniformly on that interval when $L,b\to\infty$, $L=o(b^{7/6}/\log^{2/3}(2b))$. Write $e^\#_g=A_g^\#/\|A_g^\#\|_{\rm HS}$. As before, the sufficient angle test for (2) at $s=2L$ is
$$
      \arcsin\sqrt{1-P^\#(g_0)}
                   +\int_{g_0}^b\|\partial_g e^\#_g\|_{\rm HS}\,dg
                                  \le 0.175 .                       \tag{9}
$$
This test uses the projective distance to **any** rank-one operator of the indicated positive form. Its squared speed is a mixed derivative of the log of a two-step-strength signed sum, nonnegative by the Hilbert-space identity. Treating the signed coefficients themselves as probabilities would be invalid.

The [electric obstruction on small boxes](WILSON_WINDING_INFRARED.md#5-constants-and-the-remaining-interpolation) applies to the ordinary trace. Electric excitations with $m=0$ and $e\ne0$ are absent from (9). The integral on the remaining interval is still open, including for the matching trace.

## 5. A quantitative electric or magnetic alternative

Here is an additional consequence of the matching trace estimate. Suppose
$$
      U^\#(t;M,M,M)\le e^{-g t}\quad(M\ge2s,\ t\ge M/2),              \tag{10}
$$
where $g>0$ is now an energy rate and $U^\#=z^\#-1$ in Perron units. For example (1) gives $g=3/(80s)$. Write $U$ and $U^*$ for the ordinary and the all-magnetic neutral traces minus one in the same normalization. For every integer
$$
                   l\ge\max(2s,32),\qquad gl\ge50,
$$
one has
$$
       \boxed{\displaystyle
        \min\big(U(l;l,l,l),U^*(l;l,l,l)\big)
                          \le327680 e^{-gl}.}                       \tag{11}
$$
The successful choice is the same for all these $l$. Its first gap has lower limit at least $g$ as $l\to\infty$, and its trace minus one is at most $e^{-\alpha t}$ for all $t\ge l/2$ and every fixed $0<\alpha<g$ at sufficiently large $l$. If the matching criterion is known with the same $s,g$ at every coefficient in $[0,b]$, the choice is the ordinary one throughout. Without this additional hypothesis the neutral result (2) holds in either case.

### 5.1 Estimates in every clock

On the rectangle $(t,l,l,l)$ consider both $t=l$ and $t=2l$. Divide all integrals on it by $\Lambda(l,l,l)^t$. With
$$
            \delta=64e^{-gl},\qquad \sigma=8\delta,\qquad
            \eta=10\sigma ,
$$
every nonzero matching sector in any clock is bounded by $\delta$. For time zero this follows from (10). When $t=2l$ and time is spatial, the spatial triple in that reading is $(2l,l,l)$. By the [spatial power estimate](WILSON_NEUTRAL_PURITY.md#4-amplification-and-continuity-from-zero-coupling), at $u=\lceil l/2\rceil$,
$$
           \log z^\#(u;2l,l,l)\le \frac{2l}{l-u} e^{-gu}
                                                   \le 5e^{-gu}.
$$
At $u=\lceil l/2\rceil$ the last bound yields $U^\#(u;2l,l,l)\le 8e^{-gu}$ since $gu\ge25$. Taking powers of the positive list from $u$ to $l$ gives $U^\#(l;2l,l,l)\le 8^{l/u} e^{-gl}\le\delta$, also for even $l$. Finally $\Lambda(2l,l,l)\le\Lambda(l,l,l)^2$ by the ordinary spatial power comparison and the long-time limit. Thus the same bounds hold in the stated normalization.

The lower bound in (6) in each clock now shows that for any two disjoint pairs $A,B$ of axes,
$$
                  0\le Z_A-Z_{A\cup B}\le\sigma                     \tag{12}
$$
in the normalized notation, and likewise upon exchanging them.

### 5.2 Elementary reductions of the twist graph

Denote the normalized weights of temporal stars with one, two and three edges by $a,b',c$ respectively. Spatial permutations are symmetries. For each fixed nonempty static graph the entries of the temporal list obey the following rules within absolute error at most $\eta$ **per entry**.

| Static graph | Effective temporal list |
|---|---|
| Single edge $jk$ | Ignore bit $i$. For zero, one or two bits to $j,k$ the values are $a,b',c$ respectively. |
| Two edges sharing vertex $k$ | Ignore the two bits to the outer vertices. The value is $b'$ or $c$ according as the bit to $k$ is absent or present. |
| Triangle | Every value is $c$. |

A short proof uses the three pairs of opposite edges. For each pair the four possible bit patterns are $00,10,01,11$. By the two applications of (7) in §3, whenever we keep one edge of that pair present we can toggle the other at cost at most $\sigma$, even if the other four edges are arbitrary. Thus every nonempty pattern can be changed to the temporal edge alone at cost at most $2\sigma$. Apply this to each of the three pairs. In full notation,
$$
                   |Z_{m,a}-Z_{0,m\lor a}|\le 6\sigma ,
$$
with bitwise union. The table follows by spatial permutation symmetry. This proof uses no approximation to the signs of individual twisted plaquette weights.

More generally without spatial permutation symmetry the same comparison gives
$$
   Z_m^e=
    \begin{cases}
     \displaystyle\sum_{j\subseteq m}(-1)^{|j|} Z_0^{e\cup j}
                      + O(6\sigma), & e\cap m=\varnothing,\\
      O(6\sigma), & e\cap m\ne\varnothing ,
    \end{cases}
$$
where the absolute errors are at most $6\sigma$. Indeed substitute the Fourier expansion of $Z_{0,m\lor a}$ into (3) and sum in $a$. The coordinates in $m$ have become constant. This gives the alternating sum on every disjoint label and kills the rest.

### 5.3 The two powers of two different sectors

In the ordinary magnetic background let $p,u,v,w$ denote the normalized weights of a **single** electric sector with zero, one, two or three bits. For $q_i$ use instead zero electric label on a single static background of $i$ bits. In this subsection all are functions of $t\in\{l,2l\}$. Equation (3) gives
$$
       a=p+u-v-w,\quad b'=p-u-v+w,\quad c=p-3u+3v-w .
$$
In particular $b'\ge c$ by erasing a leaf of the star. Averaging the rows of the table, with error at most $\eta$, gives
$$
 \begin{aligned}
      |q_1-(p-u)|&\le\eta &&\big((a+2b'+c)/4=p-u\big),\\
      |q_2-(p-2u+v)|&\le\eta &&\big((b'+c)/2=p-2u+v\big),\\
      |q_3-c|&\le\eta .
 \end{aligned}                                                       \tag{13}
$$
The one-bit and two-bit Fourier coefficients in the two nonignored variables of the first row are $(a-c)/4=u-v$ and $(a-2b'+c)/4=v-w$. The actual coefficients are nonnegative by (3). Consequently
$$
                      v\le u+\eta,\qquad w\le v+\eta.                \tag{14}
$$
The first line of (13) is the key comparison. Since $1\le p\le1+\delta$, the single electric and single magnetic weights satisfy
$$
                     1-\eta\le u+q_1\le1+2\eta
$$
at **both times in the same spatial box**. Each is a power sum with unit multiplicities. In the next calculation use values at $l$ unless time is specified. Thus
$$
         1-\eta\le u(2l)+q_1(2l)\le u^2+q_1^2,\qquad
             2u q_1\le5\eta+4\eta^2\le6\eta .
$$
Since $\eta\le1/10$ and the larger weight is at least $(1-\eta)/2$, the smaller is at most $7\eta$.

If $u\le7\eta$, (14) gives $U(l)\le\delta+3(7\eta)+3(8\eta)+9\eta\le64\eta$. If $q_1\le7\eta$, (13)–(14) give $q_2\le q_1+3\eta$ and $q_3\le q_2+2\eta$ since $b'\ge c$. Hence $U^*(l)\le\delta+3(7\eta)+3(10\eta)+12\eta\le64\eta$. This proves (11).

### 5.4 A fixed choice and preservation of the exponent

The alternatives $U\le0.1$ and $U^*\le0.1$ on the four-cube are disjoint. In fact if $z\le1.1$, each single twist in Perron units is at least $2z^0-z\ge0.9$ by reading it as temporal. Keeping the neutral term and just the three single spatial twists in $z^*$ gives $z^*\ge1+3(0.9)/8$. Use (5) to bound $z^D(\lceil l/2\rceil;l,l,l)\le128$ for either $D=Z,Z^*$. For the successful choice at $l$, log convexity of the excited sum and (11) give
$$
            U^D(\lceil3l/4\rceil;l,l,l)\le6500 e^{-gl/2}.
$$
Indeed the indicated time is at least the midpoint of $\lceil l/2\rceil,l$. Enlarge each spatial length to $l+1$ at that time. By [the spatial estimate](WILSON_NEUTRAL_PURITY.md#4-amplification-and-continuity-from-zero-coupling), each enlargement costs a factor at most $5$ in the log trace, since $l\ge32$. Thus
$$
            \log z^D(l+1;l+1,l+1,l+1)
                         \le 125\cdot6500 e^{-gl/2}<0.01 .
$$
Disjointness forces the same successful choice at $l+1$. For continuity in the coupling at fixed $s,g$, both tests on the four-cube are continuous in $b$, and at zero only the ordinary one succeeds.

For completeness, to obtain the exponent for all $t\ge l/2$ choose $0<\epsilon<1$ with $(1-\epsilon)g>\alpha$. Start at spatial side $l'=\lfloor(1+\epsilon)l/2\rfloor$ at the two clocks $\lceil l'/2\rceil,l'$. Interpolate to $t_0=\lceil l/2\rceil$ using the $128$ bound and (11) at $l'$. This gives
$$
                 U^D(t_0;l',l',l')
                        \le \exp\big(-(1-\epsilon)g l/2+O_g(1)\big).
$$
The three spatial enlargement factors for the log trace at this clock are bounded by a constant depending only on $\epsilon$. Hence $U^D(t_0;l,l,l)\le e^{-\alpha t_0}$ for all sufficiently large $l$. Power comparison gives the rest of the clocks. The lower limit on the gap follows directly from (11).

This quantitative alternative uses the matching-sector input (10). The [older compactness argument](WILSON_NEUTRAL_PURITY.md#3-a-dichotomy-on-the-same-four-cube) instead starts with only the neutral purity and an unspecified smallness threshold.

## 6. Finite verification and sharpness of the comparison

The [integer and rational verifier](scripts/wilson_matching_twists.py) checks all 64 classes in four clocks, all vertex permutations, the two successive Fourier toggles for each edge whose opposite is present, and the alternating sum formula including its zero coefficients. It checks the constants using rational bounds. The [record](data/wilson_matching_twists.json) includes a strictly positive set of 64 graph weights invariant under spatial permutations, Fourier nonnegative in each clock, for which all three $D_i=1$ and **each** of the seven additional matching sectors equals $1/2$. Thus $7/2$ in (1) cannot be improved by spatial symmetry and single-rectangle Fourier positivity alone. These graph weights are a comparison example, with no claim of realization by Wilson integrals.

    python3 -B scripts/wilson_matching_twists.py --check

The [Lean file](UnifiedTheory/Audit/WilsonMatchingTwists.lean) and [axiom list](scripts/CheckWilsonMatchingTwists.lean) check twelve finite deductions, including the Fourier toggle bound, the purity comparison, the two-time alternative and the resulting constants. Lean 4.28.0 reports only the usual three axioms. The graph computation and analytic arguments are separate.
