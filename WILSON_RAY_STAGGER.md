# A sharper mass bound from the odd heat trace

31 December 2026 · Conditional proof for review · [Single odd trace](WILSON_RAY_ODD.md) · [Separated products](WILSON_SHIFT_INFRARED.md) · [Finite checks](scripts/check_wilson_ray_stagger.py) · [Record](data/wilson_ray_stagger.json)

Later comparisons use [one congruence class](WILSON_WINDOW_SECTOR.md), [exact zero momentum](WILSON_WINDOW_QUANTILE.md) or [one prescribed fine label](WILSON_WINDOW_FINE.md) with the respective assumptions there.

## 1. Statement

Use the [odd-trace setting](WILSON_RAY_ODD.md#1-a-single-trace-and-no-earlier-pressure-assumption), including the accepted four-dimensional $SU(2)$ hierarchy, separated primary words, ordinary and selected reconstructions and the full-mesh limits there. Use the compatible quarter turns and transverse invariance on the ordinary fixed space as in [the one-shift argument §4](WILSON_ONE_SHIFT.md#4-a-distant-correlation-from-fixed-measurements). Continuous rotation covariance there suffices. We use the grid and repeated-letter bounds of [the momentum argument §2](WILSON_RAY_VOLUME.md#2-which-signed-insertions-can-be-bounded). No upper bound on an earlier partition function is assumed.

Recall that $P$ is the physical side and $D$ the number of ticks per unit. Here $Q^s$ denotes the Perron-normalized transfer raised to **$sD$ ticks**, with spectrum $e^{-sE_j}$ on the positive transfer space. All measurements at a given pair use precisely its Wilson coefficient. In a joint energy and momentum basis let $V$ translate by half the spatial period along axis one, $V_{jj}=\epsilon_j=\pm1$. Write
$$
 Z=\operatorname{Tr}Q^P,\quad p_j=e^{-PE_j}/Z,\quad
 \Pi_-=(1-V)/2,\quad Y(s)=\operatorname{Tr}(\Pi_- Q^s).
$$
Use positive trace-class clocks, for example positive integral tick counts. The odd trace includes all odd first momentum labels. Let $m$ be the selected physical mass.

**Two clocks.** Fix a power of two $k\ge2$ and $b,B>0$ with
$$
                  m\left(\frac{k}{b}+\frac1B\right)<1 .
$$
For any fixed $C>0$, uniformly for $0<s,u\le C\log P$, on all sufficiently large retained periods and then all sufficiently late full meshes,
$$
  \boxed{\displaystyle
              Y(s)Y(u)\ \ge\ c\,P^{3k} e^{-sb-uB}.}                   \tag{1}
$$
Constants and ordered thresholds may depend on these fixed parameters and the hierarchy. For $s=u$, take any $m'>m$ and put $b=(k+\sqrt k)m'$, $B=(1+\sqrt k)m'$. Then
$$
              Y(s)\ \ge\ c'\,P^{3k/2}
                         e^{-s(\sqrt k+1)^2m'/2}.                   \tag{2}
$$
Consequently, for $s\sim\alpha\log P$ with $\alpha>0$,
$$
   \boxed{\displaystyle
     Y(s)\le P^A\ \text{cofinally for some fixed } A
                      \quad\Longrightarrow\quad m\ge3/\alpha .}      \tag{3}
$$
Indeed if $m<m'<3/\alpha$, the exponent $(3k-\alpha(\sqrt k+1)^2m')/2$ is arbitrarily large as one increases the **fixed** power of two. Cofinal means arbitrarily large retained periods with arbitrarily fine meshes there. The raw partition test $Z_-(s)^2/Z_-(2s)$ in the earlier note also suffices. The upper estimate for Wilson in (3) remains open.

The point is to evaluate one outer insertion earlier than the others. Only that insertion has to rule out a large supply of starting states. Its energy allowance $B$ can be chosen independently of $k$ if $b/k$ stays above $m$ by a fixed amount. Charging the energy of the whole product twice in [the first argument](WILSON_RAY_ODD.md#4-the-energy-and-dimension-balance) would give only $3/(2\alpha)$.

## 2. Two norm estimates

Use the fixed template convention of [the pair argument §2](WILSON_PAIR_MULTIPLICITY.md#2-the-actual-mesh-order-and-the-local-operator-bound). The copies and shifts below use a common embedded fine physical grid, with the centers snapped to this grid and the individual smoothings small enough for the repeated-letter bound. This is compatible with nonzero signal by strict separated approximation. Pad all time slabs freely and keep strict end margins.

**Short time slabs.** For a fixed integer width $w$ take a single word or the simultaneous product $R$ of a fixed number of words separated along spatial axis one by order $P$. Include fixed sums, differences and signed reflections. Take the padding large enough that $R=R_0 Q^1$ with strict margins still present in the width $w_0=w-1$ slab. Then
$$
              \|R\|_{P/w}\le C_R Z^{w/P} .                          \tag{4}
$$
Norm subscripts denote Schatten exponents. Choose the even integer $q=2\lceil P/(2w)\rceil$. Eventually $w_0\le P/q\le w$. The [one-sided trace inequality](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups) gives
$$
 \|R_0 Q^{P/q-w_0}\|_q^q
     \le\operatorname{Tr}[(R_0^*R_0)^{q/2} Q^{P-qw_0}]
     \le C_R^q Z .
$$
For the last step, the $q$ alternating copies have strict temporal margins, including across the seam. The spatial slots remain separated. Expand fixed linear combinations and apply the [repeated-letter bound](WILSON_RAY_VOLUME.md#2-which-signed-insertions-can-be-bounded) with $O_k(q)$ letters, using only its ordinary axial cube argument. At each fixed $P$ this is a finite list of separated patterns. Hölder with $Q^{w-P/q}$ proves (4), since $\|Q^a\|_{P/a}=Z^{a/P}$. No divisibility of $P$ by $w$ is required.

**Moving one compact group transversely.** On the ordinary cube consider a fixed number of compact groups of separated insertions, with mutual projections along axis one separated by at least $\rho P$ for fixed $\rho>0$. All shapes are from a fixed finite list. Moving any one whole group through a fixed integer physical time displacement changes the normalized expectation by $o(1)$ uniformly over the centers. The little-oh here and throughout refers to the ordered limits.

To prove this, use axis one as the transfer direction. Let $A$ be the matrix of the translated group minus the original group in width $a$, with strict free margins. In this clock the translation is transverse. Choose a fixed even $q$ with $1/q<\rho/4$. Spend length $P/q$ on the group, with an integer $h$ units of free evolution on the left. For $p=2,q,2q$ set
$$
       T_p=Z^{-1/p}\|Q^h A Q^{P/p-a-h}\|_p .
$$
Keep $h$ fixed as the sizes grow. By three lines,
$$
                T_q\le T_2^{1/(q-1)}T_{2q}^{(q-2)/(q-1)} .           \tag{5}
$$
Interpolate linearly in $1/p$ in the exponent of the right free power. Imaginary powers are isometries on the positive spectrum. The Schatten interpolation follows by the dual singular-value test of [the trace inequality](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups), or finite-rank approximation. For $2q$, the norm is log convex in the split of its two free paddings by the same strip argument. Either endpoint is bounded after normalization by the one-sided trace inequality for $A$ or $A^*$ and fixed compact pattern convergence. This bound is independent of $h$.


On the other hand
$$
       T_2^2=Z^{-1}\operatorname{Tr}(A^* Q^{2h} A Q^{P-2a-2h}).
$$
For fixed $h$ this converges to the ordinary reflected pairing of the transverse difference at delay $2h$. Its limit tends to zero as $h\to\infty$ since the transverse difference has zero projection on the stationary space. This is exactly the [stationary-space argument](WILSON_ONE_SHIFT.md#4-a-distant-correlation-from-fixed-measurements) and allows a multiple ground space. The other groups cost bounded normalized $q$-norms after extension to length $P/q$ on their right. All unused free gaps have normalized cost one. Schatten Hölder around the circle and (5) prove the claim, first taking the ordered limits and then increasing $h$. Iteration permits different fixed displacements of the different groups. No decay rate with $P$ is needed.

## 3. Staggering the times without losing the lower bound

Choose $a_0>m$ sufficiently close to $m$ and a number $r>0$ so that
$$
                 (k+r)a_0<\min(b,rB).                               \tag{6}
$$
Indeed one needs $ka_0/(B-a_0)<r<b/a_0-k$, equivalent to the strict hypothesis of §1 for $a_0$. Fix $a$ strictly between $(k+r)a_0$ and $b$.

Use the differenced template $G$, reflected orientations, dyadic spatial doubling and tuples $\mathbf x$ of [the many-insertion proof §3](WILSON_SHIFT_INFRARED.md#3-a-large-trace-at-a-fixed-delay), with $d=4k$ spatial differences in each axis. Its continuum signal is bounded below by $c_0 e^{-a_0 t}$. For a tuple define $L_{\mathbf x}(\boldsymbol\tau)$ as the expectation of the time-reflected product with the positive mark in slot $i$ moved by $\tau_i/2$ away from the reflection plane, and its conjugate reflection on the other side. Delays are nonnegative even physical integers. This expectation is nonnegative. Let $M=P^{3k}$. At a common fixed even delay $T$ the sum over tuples is at least $c_1 M e^{-ka_0 T}$ on the ordered tails, with $c_1>0$ independent of $T$.

If two such vectors $\boldsymbol\tau,\boldsymbol\nu$ agree modulo four slotwise, then
$$
 L_{\mathbf x}((\boldsymbol\tau+\boldsymbol\nu)/2)
      \le \tfrac12\big(L_{\mathbf x}(\boldsymbol\tau)+
                       L_{\mathbf x}(\boldsymbol\nu)\big)+o(1).
                                                                    \tag{7}
$$
Indeed take the cross pairing with the positive times of the first vector and reflected times of the second. It is bounded in modulus by the geometric mean by time reflection positivity. In each slot the midpoint of the two time origins is at $(\tau_i-\nu_i)/4$. Move the whole pair by the opposite displacement. The compact-group result of §2 applies uniformly since the different slots have macroscopic separation along axis one. This gives the left side up to $o(1)$, proving (7).

Take an even integer $t$ and a positive integer $l_0$ divisible by $k$. Use $k$ experiments, each with delay $t+2l_0$ on one slot and $t$ on all others. Successive pairwise midpoints in a binary tree average these vectors to the constant delay $T=t+2l_0/k$. At every step where (7) is used the differences are multiples of four, including at the last step. All translations are available even on odd-$D$ meshes. It follows that the average over the $k$ experiments, summed over all tuples, is at least
$$
                  c_1 M e^{-(k t+2l_0)a_0}-o(M).                      \tag{8}
$$
At fixed $t,l_0$ remove the tuples too close in either other spatial coordinate as in the cited proof. The constant in (8) can be halved. In fact (4) and Hölder bound each pairing uniformly in the delays, and the exclusion width as a fraction of $P$ can be chosen after the delays. All subsequent sums use these retained tuples and the average over distinguished slots.

Write $l_0=w+g$ with $g>0$. In a given experiment, write $G$ for that outermost translated, oriented word of width $w$, and $R$ for the product of the remaining marks, also in width $w$. In order from source to terminal the operator is
$$
             F=R Q^g G,\qquad W=2w+g,\qquad
             v(i,j)=\sqrt{p_j}\,e^{WE_j} F_{ij}.
$$
The **extra** displacement of the outer slot is exactly $w+g$. Take $g+w$ divisible by $k$ and $2(g+w)/t\to r$ as $t$ increases through even integers. The pairing then equals
$$
             \mathcal L(F)=\sum_{ij}|v(i,j)|^2 e^{-t(E_i-E_j)}
               =Z^{-1}\|Q^{t/2}F Q^{P/2-W-t/2}\|_2^2.              \tag{9}
$$
Thus the retained lower bound is $c_2 M e^{-(k t+2g)a_0}-o(M)$ for a fixed $c_2>0$ absorbing the fixed width. We choose large but **fixed** $t,g$ before taking any size limits. The zero-delay sum for (9), keeping $g$ fixed, is at most $C_k M$ independently of $t,g$ by (4) and Hölder.

For each distinguished slot the ordinary zero-delay Gram bound is unchanged:
$$
                   \sum_{\mathbf x}\|\mathcal P v_{\mathbf x}\|^2
                          \le C_{k,t,g}\operatorname{rank}\mathcal P    \tag{10}
$$
for every finite-rank projection on the pairs of indices. Indeed use [the class partition and spatial-clock proof](WILSON_SHIFT_INFRARED.md#4-the-gram-matrix-at-zero-delay). Each slot still consists of one positive-time mark and one negative-time mark in the Gram pairing. The fixed extra time shift preserves strict time margins and the axial differences. It changes only the compact patterns and constants. The sum over experiments uses their average.


## 4. Two uses of odd parity

First require the **terminal** momentum to be odd. With $F^H=VFV$ the mixed diagonal satisfies
$$
 \sum_j p_j\eta_j e^{(2W+t)E_j}(F^* Q^t F^H)_{jj}=o(1)
                    \qquad (|\eta_j|\le1) .                         \tag{11}
$$
This is [the common-translation argument](WILSON_RAY_ODD.md#3-terminal-parity-by-common-translations) without change, since the extra shifts in time are fixed. Taking $\eta_j=\epsilon_j$ means the restriction in (9) to odd terminal rows retains half the pairing up to $o(1)$.

Next force odd momentum **immediately after the first word** in an upper bound. Put $G^H=VGV$ and $F'=R Q^g G^H$. Then
$$
 \sum_j p_j\eta_j e^{(2W+t)E_j}(F^* Q^t F')_{jj}=o(1)
                    \qquad (|\eta_j|\le1) .                         \tag{12}
$$
Here only one slot is shifted. We give details because the $R$ slots in the two products now have coincident spatial projections.

Let $A=F^* Q^t F'$, $\ell=2W+t$, and average $A$ over $m_0$ consecutive common translations in the first spatial coordinate to obtain $\bar A$. Work in a joint momentum basis. The diagonal is unchanged and Cauchy–Schwarz bounds the squared modulus in (12) by
$$
              Z^{-1}\operatorname{Tr}(\bar A^* Q^1 \bar A Q^{P-2\ell-1}).
$$
In a mixed term with offset $v$ in the average there are $k+1$ spatial groups. In each copy the two outer positions, original and half-shifted, are single marks. The other $k-1$ positions are pairs of marks separated in time. Distinct groups have gaps at least $\rho P$ in the first spatial coordinate before translation, for some fixed $\rho>0$. Take $q$ fixed even with $1/q<\rho/8$, and $m_0=\lfloor P/(100q)\rfloor$.

Use axis one as clock. Enclose each group including both translated copies in a slab of width $P/(2q)$ up to tick rounding, with all centers in its central half. Extend each on the right to $P/q$ in Schatten norm $q$. The one-sided trace inequality reduces the normalized $q$-th powers to ordinary products of $q$ alternately reflected copies of that group.

* At a paired position, separate the two copies of $A$ by time reflection Cauchy–Schwarz through the intervening unit gap. The two time lists fit in opposite halves for large $P$ and the other reflection seam is free. One may use a plane at the edge of the gap thanks to strict margins. Each resulting square is $q$ compact groups separated by order $P/q$ in the first spatial coordinate. Their contents are fixed up to translation and reflection. The compact-group bound of [the many-insertion proof §2](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups) applies. This also treats bounded $v$ at single positions.
* At an outer single position and large $v$, the $2q$ copies have projected separations at least $c v$. Keep the $d$-th axial difference on each and expand other differences. The [complex free-gap estimate](WILSON_PAIR_MULTIPLICITY.md#2-the-actual-mesh-order-and-the-local-operator-bound) on independent discs of radius $c'v$ and Cauchy's estimate as in [the Gram proof](WILSON_SHIFT_INFRARED.md#4-the-gram-matrix-at-zero-delay) give $O(v^{-2qd})$ before the $q$-th root.

The mixed trace is thus bounded by $C_{k,g,t}(1+v)^{-2d}$ after normalization and Hölder in the unused gaps. Summing over pairs of translations gives $O(1/m_0)$ for the square, uniformly over tuples. This proves (12).

Let $\Pi_h$ project on source energies $PE_j\ge h$, with $h\ge0$. Denote their contribution to (9) by $\mathcal L_h(F)$. Since $R Q^g\Pi_- G=(F-F' V)/2$, expanding the square and using (12) with $\eta_j=\epsilon_j{\bf1}_{PE_j\ge h}$ gives
$$
             \mathcal L_h(F)\le 4\mathcal L_h(R Q^g\Pi_- G)+o(1).      \tag{13}
$$
In this upper bound we dropped a nonnegative square. No assertion of joint independence of the two parity tests is needed.

## 5. The cost of excluding high starting energies

Define $U=Y(u)e^{uB}$. First consider $U\le P^{3k}$. For a large fixed $K>1$ to be chosen, take
$$
               h=\max(0,\log(K U/Z)).
$$
Then $0\le h\le\log K+3k\log P$ and $Ze^h\ge K U$. If the low part $PE_j<h$ is nonempty, its rank is at most $Ze^h=KU$. We will bound the right side of (13) irrespective of $Z$.

For $2\le l\le4$ put
$$
             T_l= Z^{-1/l}\|Q^g\Pi_- G Q^{P/l-w-g}\Pi_h\|_l .
$$
At $l=2$ the square sums the single-word contributions with delay $2g$, odd terminal state and high source. The terms with $E_i-E_j\ge B$ cost at most $C_k e^{-2g B}$ by (4) at zero delay. For the others, set $\theta=1-2w/P$. Their weights multiplying $|G_{ij}|^2/Z$ satisfy
$$
 \begin{aligned}
 e^{-(\theta P-2g)E_j-2g E_i}
    &\le e^{u B} e^{-uE_i}\,e^{-(\theta-(u+2g)/P)h} .
 \end{aligned}
$$
The row sum of $|G_{ij}|^2$ is at most $\|G\|_{\rm op}^2\le C_k Z^{2w/P}$. Hence
$$
       T_2^2 \le C_k e^{-2g B}
               + C_k U (Z e^h)^{-\theta} e^{(u+2g)h/P}
            \le C_k e^{-2g B}+2C_k/K                               \tag{14}
$$
eventually for fixed $K,g$. In the last inequality, $U (Ze^h)^{-\theta}\le K^{-1}(KU)^{1-\theta}$ and $KU\le K P^{3k}$. This covers $h=0$ and arbitrarily large negative energy changes.

By (4) and Hölder, $T_4\le C_k$. For $1/l=1/2-(w+t/2)/P$ interpolate as in (5) to get $T_l\le T_2^{1-\lambda}T_4^\lambda$ with $\lambda=4(w+t/2)/P\to0$. Indeed both projections commute with the corresponding free powers. Also $Z^{-(w+t/2)/P}\|Q^{t/2}R\|_{P/(w+t/2)}\le C_k$ by (4). Multiplying the factors in the Hilbert–Schmidt expression and using (13) gives
$$
                   \mathcal L_h(F)
                 \le C'_k(e^{-2g B}+1/K)+o(1).                     \tag{15}
$$
The constants preceding these exponentials do not depend on the chosen delays. The vanishing error can depend on them. Only the **one** word $G$ was charged the odd trace in this part of the proof.


## 6. Count the remaining terminal states

Keep $U\le P^{3k}$. After requiring odd terminal rows via (11), discard $E_i-E_j\ge a$ at total cost at most $C_k M e^{-a t}$ by the zero-delay bound. Discard high sources by (15). In view of (6), choose large fixed $t,g$ as in §3 so both $e^{-a t}$ and $e^{-2gB}$, with their constants, cost less than one eighth each of $c_2 e^{-(kt+2g)a_0}$. Choose $K$ sufficiently large after that, then take the ordered tails. The retained delayed sum over tuples and averaged experiments is at least $c_3 M$ with $c_3>0$ fixed.

The low part is therefore nonempty. It has at most $KU$ starting states. Its terminal states are odd with $E_i<a+h/P<b$ for large $P$. There are at most $e^{sb}Y(s)$ of them. The delay multiplier on these pairs is at most $e^{th/P}\le2$ eventually. Apply (10) to the projection onto this set of pairs. This yields
$$
               c_3 P^{3k}\le 2 C_{k,t,g}\,K U\, e^{sb}Y(s).
$$
In fact one can use the count of odd terminal states below $b$ in place of $e^{sb}Y(s)$ in this case.

If $U>P^{3k}$ it suffices that $e^{sb}Y(s)$ be bounded below. This follows from [the first odd-trace bound (1)](WILSON_RAY_ODD.md#1-a-single-trace-and-no-earlier-pressure-assumption) with two slots and any $b_0$ strictly between $2m$ and $b$. This proves (1) in both cases.

## 7. Why the coefficient three is sharp for a free field

Consider a separate control with three spatial dimensions, the same physical periods and spacings, and independent bosonic occupations of the momentum modes. Use the free lattice dispersion
$$
 \omega_D(p)=2D\,\operatorname{arsinh}
     \left(\frac{\sqrt{\mu^2+4D^2\sum_{i=1}^3\sin^2(p_i/(2D))}}{2D}\right),
 \qquad p=2\pi n/P,\quad -PD/2\le n_i<PD/2 .
$$
Take even $PD$ and $\mu\ge0$. For $\mu=0$ omit the constant oscillator to have a finite trace. Energies add, the vacuum has energy zero, and half-translation multiplies a state with occupations $a_n$ by $(-1)^{\sum_n n_1a_n}$. The ordered limiting excitation gap is $\mu$ by this dispersion. Set $s=\lceil D\alpha\log P\rceil/D$. Let $Y_{\rm free}$ count odd states with their Boltzmann weights.

* If $\alpha\mu<3$, choose $\mu<\mu'<3/\alpha$. A fixed small ball of physical momenta has $\omega_D(p)\le\mu'$ by $\operatorname{arsinh} x\le x$ and $|\sin x|\le |x|$. It contains at least $cP^3$ modes for sufficiently fine meshes. Reserve one with odd first label. Occupy each other mode in the ball zero or one time, using the reserved mode exactly when needed for odd parity. Distinct choices give distinct states, so
$$
          Y_{\rm free}(s)\ge e^{-s\mu'}(1+e^{-s\mu'})^{cP^3-1}.
$$
Its logarithm exceeds every fixed multiple of $\log P$ eventually, since $3-\alpha\mu'>0$.
* If $\alpha\mu\ge3$, necessarily $\mu>0$. Put $\mu_D=\omega_D(0)=\mu+O_\mu(D^{-2})$. Throughout the momentum cube, $\omega_D(p)\ge\mu_D$ and $\omega_D(p)\ge c_\mu|p|$ for $D\ge1$. The second inequality uses $\sin x\ge2x/\pi$ for $0\le x\le\pi/2$ and a positive minimum of $\operatorname{arsinh}(x)/x$ on the bounded argument range. Thus $\omega_D(p)-\mu_D\ge c_\mu|p|/2$ outside a fixed ball. For $s\ge1$, summing the exponential tail in unit shells and counting the modes inside the ball gives
$$
        \sum_n e^{-s\omega_D(p_n)}
                 \le C_\mu P^3 e^{-s\mu_D}
                 \le 2C_\mu P^{3-\alpha\mu}
$$
on sufficiently late meshes at each fixed large $P$. The largest individual weight is then below $1/2$. The logarithm of the full Fock trace equals $\sum_n-\log(1-e^{-s\omega_D(p_n)})$, bounded by twice the preceding sum. In particular the odd trace stays bounded, including at equality.

Thus the logarithmic-clock test separates these free examples at exactly $3/\alpha$. A larger general coefficient would fail already for this spectrum. The massless example also illustrates why counting just the low one-particle labels gives no polynomial upper bound on the many-body odd trace. This control gives no comparison between the free and Wilson spectra.

## 8. What remains

No extrapolation in $k$ on a fixed lattice is used. Every word, difference order, slab and delay is chosen before the limits. At fixed $k$ a positive signal only forces a lower count. To apply (3) one still needs an upper bound for the odd Wilson heat trace at a physical time of order $\log P$ on the prescribed family. A bound for a fixed period with a constant allowed to depend arbitrarily on that period would not suffice. No such estimate or extension to all simple compact groups is supplied here.

### Scope of the Lean check

The theorem [ordered_mass_bound](UnifiedTheory/Audit/WilsonRayStagger.lean) verifies the deduction of (3) **from** logarithmic estimates. The array $L(p)$ is $\log P$ at retained period index $p$, $s(p,d)$ is the physical clock, and $y(p,d)=\log Y(s(p,d))$. A clock specified only on successful pairs can be assigned a positive tick-rounded clock comparable to $\alpha\log P$ elsewhere. The lower premise is the logarithm of (2) multiplied by two for $k=4^n$, $n>0$. Its additive constant may depend on $n$ and $m'$. The upper premise allows every slope strictly above $\alpha$ and a fixed nonnegative polynomial degree. An upper bound with a constant prefactor can be absorbed by increasing that degree.

The proof chooses the slope and the number of slots before the period, then chooses the mesh after the period. The Lean statement neither postulates a Wilson construction inside the formal theory nor derives either trace estimate from the measure. Its hypotheses are ordinary inequalities on real arrays. The analytic lower estimate is a separate paper argument in this note. The upper estimate is an open problem.

~~~sh
python3 -B -W error scripts/check_wilson_ray_stagger.py | diff -u data/wilson_ray_stagger.json -
~~~

The checks exercise finite norm interpolation, the parity expansion, energy truncation, grid alignment and the optimizing constants. The free-field comparison is a separate analytic calculation. They do not verify the continuum hypotheses, the analytic proof or the Wilson trace upper bound.
