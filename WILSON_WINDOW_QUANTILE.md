# An exact momentum and the energy of typical starting states

31 December 2026 · Conditional proof for review · [Absolute classes](WILSON_WINDOW_SECTOR.md) · [Odd trace](WILSON_RAY_STAGGER.md) · [Matrix tests](scripts/check_wilson_window_quantile.py) · [Record](data/wilson_window_quantile.json)

A [second argument with growing even moments](WILSON_WINDOW_FINE.md#7-only-a-share-of-the-detected-signal-is-needed) weakens the label condition for nonzero momentum in §8.

## 1. Result

On the ordinary periodic four-dimensional $SU(2)$ Wilson cube let $P$ be the physical period, $D$ the ticks per unit and $L=PD$. Keep every electric sector and the actual coefficient throughout. Write $Q_r$ for $rD$ ticks of the Perron-normalized transfer, $E_i$ for its physical energies on the positive spectrum and $\ell_i\in(\mathbb Z/L)^3$ for the simultaneous spatial momentum labels. Put
$$
 Z=\operatorname{Tr}Q_P,\qquad p_j=e^{-PE_j}/Z,\qquad
 z_0(s)=\sum_{i:\ell_i=0}e^{-sE_i},\qquad
 \epsilon(H)=\sum_{j:E_j>H}p_j .
$$
The zero label is exact on the fine lattice. This trace counts only states invariant under **every** spatial translation. It includes the Perron state. Restricting it further to electric neutrality and the trivial cubic representation costs a factor of at most $384$ in the upper test at integer $sD$, by averaging nonnegative twisted partitions as in [the counting argument §5](WILSON_SHIFT_INFRARED.md#5-low-energy-counting).

Use the bounded local detector hypothesis in §2 on the accepted ordered hierarchy. Let $m$ denote the selected physical mass. Fix $\alpha>0$, $0<\delta\le1$ and $s\sim\alpha\log P$, with $sD$ positive and even. Suppose on arbitrarily large retained periods with arbitrarily late meshes there, at the same indices,
$$
 \boxed{\displaystyle
 \log z_0(s)\le P^{1-\delta+o(1)},\qquad
 \epsilon(H)=o(1),\qquad 0\le H\le P^{1-\delta+o(1)} .
 }\tag{1}
$$
Then
$$
                   \boxed{m\ \ge\ 3\delta/\alpha .}                 \tag{2}
$$

All limits are mesh first, then period. One can use success sets on which the displayed tolerances decrease with period. An odd tick count may be rounded up one by monotonicity. One can replace $z_0(s)$ in the test by the raw ratio $Z_0(s)^2/Z_0(2s)$ since the Perron factors cancel and $z_0(2s)\le z_0(s)$.

For example, a subpower upper bound on the **log** of this single-sector trace and a subpower energy threshold carrying thermal probability $1-o(1)$ imply $m\ge3/\alpha$. No bound is required on the number of starting states, their momentum, their mean energy, or the growth of the thermal trace on a shorter ring.

The [absolute class test](WILSON_WINDOW_SECTOR.md) avoids the energy quantile but counts multiple fine momenta. Here the **relative** momentum is first projected to zero. The absolute zero-sector trace then enters through kernel domination. Identifying the two projections would be incorrect. The two upper estimates in (1) remain open on the Wilson trajectory.

## 2. Detector and independent windows

For every $a_0>m$ and any fixed positive integer $d$ needed below suppose there are real gauge-invariant readings $G$ in a window of fixed integer physical width $w$, with free end margins and uniformly bounded spatial support. Take $|G|\le1$, with $d$ normalized unit physical differences $(1-U_i)/2$ in each spatial axis applied to a reading of modulus at most one. Require a one-tick translation modulus $C/D$ in space. With $B$ its insertion matrix, assume that on the ordered tails
$$
 \sum_{\substack{i,j\\0<E_i-E_j<a_0}}
        p_j e^{2wE_j}|B_{ij}|^2\ge c>0.                             \tag{3}
$$
The [bounded detector draft §3](wilson_swarm/results/continuum-20261231T201517861137Z.md) and [subsequent audit §3](wilson_swarm/results/continuum-20261231T204955432517Z.md) describe the approximation, spectral and reconstruction inputs. We keep (3) explicit. Separated field convergence alone would be insufficient justification for a uniform sup bound.

Fix even $k\ge8$, $d>3k$, and a spatial grid $\Omega$ with $J\asymp P$ points per axis at a fixed large integer spacing inside a middle quarter of the cube. Choose the spacing much larger than all supports and difference steps. For two windows $A,A'$ with the second in reflected coordinates define
$$
 X(A,A')=|\Omega|^{-1}\sum_{x\in\Omega}G_x(A)G_x(A').
$$
Let $\mu$ be the ordinary single-window marginal. In the independent law,
$$
      (\mu\otimes\mu)(|X|\ge x)\le C\exp(-cP x^{2/3}),
                   \qquad 0\le x\le1.                               \tag{4}
$$
Here and below constants may depend on the fixed $k,a_0,d,G$. We give the relevant estimates from [the two-window draft §§4–6](wilson_swarm/results/continuum-20261231T201517861137Z.md).

In an ordinary axial clock with $N$ ticks write $K$ for the transfer of one tick. For an insertion $J_0$ of $l$ ticks with $|J_0|\le K^l$ pointwise on kernels, even $q$ and $N/q\ge l$, [trace interpolation](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups) gives
$$
 \|J_0K^{N/q-l}\|_q^q
       \le\operatorname{Tr}[(J_0^*J_0)^{q/2}K^{N-ql}]
       \le\operatorname{Tr}K^N .
$$
Absolute kernel integration gives the second inequality. A remaining gap of complex length $u$ with positive real part costs $(\operatorname{Tr}K^N)^{\Re u/N}$ in Schatten norm $N/\Re u$. Thus isolated rows can be moved in independent complex discs consuming a small fraction of both adjacent gaps, with normalized bound one. At real grid displacements the continuation gives the required translated readings. For (4), enclose each occupied projected grid row in a strip of width less than a quarter of a grid spacing and extend its right side to $N/q$ between one third and one half the grid spacing in ticks. Use a common even $q$ of order $P$. Multiple marks at one row still give a bounded reading. The gaps telescope to the correct length and the reciprocal exponents add to one.

For an ordered $2n$-tuple, in one axis let $r_i$ be the distance in grid units to the nearest other projected position. Coincidences have distance zero. A row with $r_i\ge8$ is isolated. Applying the preceding argument on discs of radii a small constant times $r_i$ grid spacings and retaining two axial differences at every such row bounds the ordinary moment in modulus by $C^{2n}\prod_i(1+r_i)^{-2}$ by mixed Cauchy estimates and integration over the difference steps. Bound other rows by one before increasing $C$. Square for the independent copies and take the geometric mean over three axes. The exponent in each axis is $4/3$.

In a single axis draw an arrow from each index to a nearest other index. Delete one edge of each directed cycle, increasing the product of weights. The forest has $c\le n$ roots as every original component has at least two vertices. There are at most $\binom{2n}c(2n)^{2n-c}$ choices. Summing from leaves to roots costs at most $J^c C^{2n-c}$ by summability. For $n\le J$ the total is at most $(CnJ)^n$. Multiply the three sums and divide by $J^{6n}$ to get $\mathbb E X^{2n}\le(Cn/J)^{3n}$. Markov's inequality with $n$ a sufficiently small constant times $Jx^{2/3}$ rounded down, and the trivial bound at small $x$, give (4). No diagonal partition estimate enters.


## 3. Keeping the relative zero signal after dropping rare sources

For an ordered $k$-tuple $\mathbf x\in\Omega^k$ let $F_{\mathbf x}$ be the insertion of $\prod_{l=1}^kG_{x_l}$ in the common window, with repetitions allowed. Write $\mathbb A$ for uniform tuple average. For a set $S$ of source indices, define
$$
 C_S(h,t)=\mathbb A\sum_{i,j:\,j\in S}
     e^{2\pi i(\ell_i-\ell_j)\cdot h/P}
     p_j e^{2wE_j}|(F_{\mathbf x})_{ij}|^2 e^{-t(E_i-E_j)},\qquad
 A_S(t)=L^{-3}\sum_h C_S(h,t).
$$
Here $h$ runs over all spatial fine translations in **physical units**, including subunit shifts. The average keeps precisely $\ell_i=\ell_j$. The resulting spectral weights in $A_S$ are nonnegative. With $\pi(S)=\sum_{j\in S}p_j$, the estimate we need is
$$
     |C_S(h,t)|\le C_k\sqrt{\pi(S)}
          \left[(1+|h|_\infty)^{-d/2}+P^{-k/2}\right],
     \qquad 2(2w+t)+1\le P.                                          \tag{5}
$$
Here distances are periodic. The factor $\sqrt{\pi(S)}$ is important. An absolute $o(1)$ error on the correlation would not suffice after a projection of weight $P^{-3}$.

To see (5), let $V_h$ be translation, $l=2w+t$ and $B_h=\mathbb A F_{\mathbf x}^*Q_t V_h F_{\mathbf x}V_h^*$. Cauchy–Schwarz in the source index restricted to $S$, then retaining the diagonal in a Hilbert–Schmidt square, gives
$$
 |C_S(h,t)|^2\le \frac{\pi(S)}{Z}
       \operatorname{Tr}(B_h^*Q_1 B_h Q_{P-2l-1}).
$$
The trace is ordinary after translating the insertions. For clarity, the [fixed tuple Fourier bound §4](wilson_swarm/results/continuum-20261231T204955432517Z.md) applies as follows. The expanded product has $2k$ independent base positions and their translates by $h$. Use a maximizing axis for $H_1=|h|_\infty$. Let $R$ be the maximum, over the base positions, of the projected distance to the nearest other entry of the full list, thus $R\le H_1$. For $r\le H_1$, if $R<r$ each base index is within $r$ of a different base index or its translate. The preceding forest count with at most $k$ roots gives probability at most $C_k((1+r)/P)^k$.

For a large $R$ the isolated mark gives an ordinary normalized bound $C_k(1+R)^{-d}$. To apply the strip estimate despite possible coincidences elsewhere, take more than $\binom{4k}2$ consecutive scales $[U,1000k U)$ starting above the support size. One contains no pair distance. Join projected entries closer than $U$. The clusters have width at most $(4k+2)U$ and mutual gaps of order $1000k U$ before bounded margins. This $U$ is bounded in terms of the fixed data. Use an even $q$ with extended strip widths between $10kU$ and $20kU$ and a disc of radius $cR$ at the isolated mark. Keep its $d$ axial differences, bounding the other groups in sup norm. Cauchy's estimate gives the claim. Bounded $R$ costs a constant. Summing dyadic scales up to $H_1/2$ costs $O_k(P^{-k})$ since $d>k$. Larger distances cost $O_k((1+H_1)^{-d})$. Taking the square root proves (5).

The normalized fine sum of the bracket in (5) is $O(P^{-3})$, since $d/2>3$ and $k/2>3$. Consequently
$$
           0\le A_S(t)\le C_k P^{-3}\sqrt{\pi(S)}.                   \tag{6}
$$
For all sources together there is a matching lower bound at every large **fixed** admissible delay,
$$
           A_{\rm all}(t)\ge c_k P^{-3} e^{-ka_0t} .                 \tag{7}
$$
Indeed $C_{\rm all}(h,t)$ is the expectation of the even power $X^k$ with the second window translated by $h$ in the ordinary field, so is nonnegative for every $h$. The one-reading spectral weight in (3) retains a fixed positive part at bounded principal physical momentum difference. This follows from the one-tick sup modulus, which bounds the reflected squared norm of the rescaled difference in any one axis. The multiplier $D|1-\exp(ip_i/D)|$ is at least $2|p_i|/\pi$ in the principal zone. Average $h$ as the difference of two independent uniform fine shifts inside a sufficiently small fixed physical cube. Its Fourier multiplier is nonnegative and at least $1/2$ on the retained band. The average first moment of $X$ is therefore at least $c'e^{-a_0t}$. Jensen gives the corresponding $k$-th power. The shift probabilities are $O(D^{-3})$ so the uniform average over all $L^3$ shifts dominates this average times $c''P^{-3}$. Constants are independent of the chosen fixed delay.

Now take $a>a_0$ and $S$ of thermal probability $1-o(1)$. By (6) on the complement, (7) retains half its value in $A_S(t_0)$ at any sufficiently large fixed $t_0$. Discard $E_i-E_j\ge ka$ at cost $\le C_kP^{-3}e^{-kat_0}$ by (6) at zero. Choose $t_0$ first to make this less than a quarter of (7). The retained terms have decay exponent at most $ka$, including negative energy differences. Hence at every later delay $t$ with room for the windows,
$$
                   A_S(t)\ge c'_kP^{-3}e^{-kat}.                      \tag{8}
$$
A fixed sufficiently small exceptional probability depending on $k,a,G$ would suffice here. No shrinking rate of $\epsilon(H)$ is required.


## 4. A finite estimate for the signed window measure

Set $t=s/2$, $e=P-2w-t\ge P/2$. Write $M(dx,dy,dA)$ for the positive unnormalized path measure in the window from exterior endpoint $x$ to facing endpoint $y$, in Perron units. Its endpoint kernel is $Q_w$. Use primes for the reflected window with the same convention. All endpoint integrals use probability slice Haar. The law $\mu$ of one window includes its endpoints. Write $K_{t,l}$ for the kernel of $Q_t$ in the **absolute** sector $l$, and $K_{e,l,S}$ for the exterior kernel restricted also to $S$. Define the measure
$$
 d\nu_S=\frac{MM'}{Z}\sum_l K_{t,l}(y,y')\overline{K_{e,l,S}(x,x')}.
$$
Choose orientations so the spectral sum gives $\int X^k\,d\nu_S=A_S(t)$, conjugating the whole expression if necessary. This is the average over relative displacements, translating the two endpoints of the second window together. The restriction on the exterior makes it a signed or complex measure. Three bounds follow.

**Marginals.** For any event $B$ of one window,
$$
            |\nu_S|(B)\le \sqrt{\pi(S)\mu(B)},\qquad
            \|\nu_S\|_{\rm TV}\le\sqrt{\pi(S)}.                      \tag{9}
$$
Here TV means the mass of the variation measure. To prove this, fix a relative shift. By changing variables on the second window, put the shift in the readings instead of the kernels. Write the exterior kernel as $Q_{e-P/2}Q_{P/2,S}$. Take absolute value only on $Q_{P/2,S}$, keeping the earlier free portion positive. Integrate the rest of the ring with the indicated event. The resulting nonnegative half-ring kernel $J_B$ obeys $0\le J_B\le Q_{P/2}$ pointwise. Therefore
$$
  \|J_B\|_2^2\le\langle J_B,Q_{P/2}\rangle_{\rm HS}=Z\mu(B),
  \qquad \|Q_{P/2,S}\|_2^2=Z\pi(S).
$$
Cauchy–Schwarz and averaging over shifts prove (9). For a second-window event its translate has the same marginal probability. No positivity of a spectrally truncated kernel is used.

**Pointwise bound.** Take $S=\{j:E_j\le H\}$ and $a(x)=\sqrt{Q_P(x,x)/Z}$. Fourier averaging the nonnegative translated kernels gives $|K_{t,l}|\le K_{t,0}$ for every $l$. Consequently
$$
 \begin{aligned}
 \frac1Z\left|\sum_l K_{t,l}(y,y')\overline{K_{e,l,S}(x,x')}\right|
 &\le \frac{K_{t,0}(y,y')}{Z}
        \sum_{j\in S} e^{-e E_j}|\phi_j(x)\phi_j(x')|\\
 &\le e^{(2w+t)H}K_{t,0}(y,y') a(x)a(x').
 \end{aligned}                                                       \tag{10}
$$
The $\phi_j$ are orthonormal transfer eigenfunctions. The last step uses the diagonal sum at time $P$. There is no factor for the number of distinct sectors or for the number of states in $S$.

**Small events.** Put $g=Q_w a$ and $d\sigma=M a(x) g(y)$. Its mass is $\|g\|_2^2\le1$. The ordinary marginal $\mu$ has strictly positive closing kernel at the finite cutoff, so $\sigma\ll\mu$. Equation (10) gives
$$
        \left\|\frac{d\nu_S}{d(\sigma\otimes\sigma)}\right\|_2
                   \le e^{(2w+t)H}\sqrt{z_0(2t)}.                    \tag{11}
$$
Indeed each integration of $M a(x)/g(y)$ over $x$ and the internal reading leaves one at the fixed $y$, and the remaining integral is $\|K_{t,0}\|_2^2=z_0(2t)$. As in [the original two-window argument §5](wilson_swarm/results/continuum-20261231T201517861137Z.md), restrict the two windows to $d\sigma/d\mu\le K$ and use (9) on the complement. For an arbitrary joint event $E$ of independent probability $p=(\mu\otimes\mu)(E)$,
$$
 |\nu_S|(E)\le\min\big\{1,\ 2K^{-1/2}
                   +K e^{(2w+t)H}\sqrt{z_0(2t)p}\big\}.              \tag{12}
$$
In particular $K=p^{-1/4}$ works for $p>0$. The zero case follows by absolute continuity. Taking the absolute value of the separate momentum contributions **before** the marginal estimate could destroy (9).


## 5. The mass implication and the remaining physical estimate

Let $R=1+(2w+t)H+\frac12\log z_0(2t)$. Apply (12) with $K=p^{-1/4}$ to $|X|\ge x$ and then use (4). The variation of this event is bounded by $\min(1,C\exp(R-cP x^{2/3}))$, with changed positive constants. Integration against $kx^{k-1}$ gives
$$
             A_S(t)\le C_k (R/P)^{3k/2}.                             \tag{13}
$$
For instance split at $P x^{2/3}=C'R$ with $C'$ large. Above the split the integrand is bounded by $Ck x^{k-1}\exp(-cP x^{2/3}/2)$. Its integral is $O_k(P^{-3k/2})$. A split beyond one is harmless by (9).

Together with (8) this proves, for every fixed even $k\ge8$ and $a>m$,
$$
 \boxed{\displaystyle
  1+(2w+s/2)H+\tfrac12\log z_0(s)
       \ \ge\ c_{k,a} P^{1-2/k}\exp(-as/3) .}                       \tag{14}
$$
Use an intermediate $m<a_0<a$. All detector constants, including the width, are fixed before taking limits. If $m<3\delta/\alpha$, choose $a$ strictly between and then $k$ so large that $2/k<\delta-\alpha a/3$. The right side of (14) has strictly larger power of $P$ than the left side allowed by (1). This proves (2). Neither the detector nor the number of insertions is varied along a given ordered limit.

The energy quantile in (1) admits a test using a **later** clock. For any $r>0$ with $rH\ge1$,
$$
          \epsilon(H)\le
           \frac{1-z(P+r)/z(P)}{1-e^{-rH}},
        \qquad z(v)=\operatorname{Tr} Q_v .                          \tag{15}
$$
This follows by integrating $1-e^{-rE_j}$ against $p_j$. In particular $z(P+1/H)/Z\to1$ suffices, using spectral powers or rounding the added length upward in ticks with the corresponding premise. There is no claim that this ratio has been controlled on the actual Wilson family.

## 6. A version that permits rare momentum sectors and energy offsets

One can take arbitrary sets $S$ with $\pi(S)=1-o(1)$ in (5)–(9). For each label $l$ occurring in $S$, choose $H_l$ bounding its retained energies. In place of (10) use
$$
   \mathcal K(y,y')=\max_{l\ {\rm retained}}
                e^{(2w+t)H_l}|K_{t,l}(y,y')|.
$$
Indeed pull this common majorant out of the sum before using Cauchy–Schwarz in the source diagonal at time $P$. Equations (11)–(14) hold with the single cost $\log^+\|\mathcal K\|_2$ in place of $(2w+t)H+\frac12\log z_0(2t)$. Here $\log^+x=\max(0,\log x)$ for $x>0$, with value zero at zero. The maximum is taken **inside** the integral for the norm. A maximum of individual norms would require a different proof.

Thus a bound on this one kernel and a high-probability set of sources would also suffice. With a common threshold the pointwise domination by $K_{t,0}$ gives (1) immediately. The remaining inequalities are dynamical requirements on the four-dimensional trajectory. None of the finite calculations establishes them.

## 7. An alternative that counts occupied momentum labels

Let $z_l(s)=\operatorname{Tr}K_{s,l}$ and $w_l=\sum_{j:\ell_j=l}p_j$. For any set $\mathcal M$ of $N$ exact labels,
$$
 \Pr_p(E_j>H)\le 1-\sum_{l\in\mathcal M} w_l+
       e^{-(P-s)H}\frac{N z_0(s)}{Z}.                                \tag{16}
$$
Indeed $z_l(s)\le z_0(s)$ by the nonnegative twisted traces, and every term of the indicated tail pays $e^{-(P-s)H}$. In (1) one may therefore replace its two energy conditions by
$$
    \sum_{l\in\mathcal M} w_l=1-o(1),\qquad
              \log N\le P^{2-\delta+o(1)}.
$$
Take $H=(\log N+\log z_0(s)+\log P)/(P-s)$. Neither a common choice of labels along the meshes nor a bound on the number of eigenstates per label is required. A sufficient input for this label condition is Shannon entropy $-\sum_l w_l\log w_l\le P^{2-\delta+o(1)}$ by Markov's inequality for $-\log w_{\ell_j}$ at $(1+\text{entropy})\log P$.

One can also use a high-probability upper bound of $P^{2-\delta+o(1)}$ on $-\log p_j$ directly, since $P E_j\le-\log p_j$. The distributional hypotheses matter. In a finite cyclic reset model with $n$ states and uniform stationary distribution, let the nonconstant modes have the same energy $B$. The zero momentum has trace one. At clock $P$ the excited weight is $(n-1)e^{-PB}/(1+(n-1)e^{-PB})$. Taking $n-1$ close to $e^{PB}$ and $B$ arbitrarily large leaves an order-one tail even with bounded $Z$. This is a positive transfer example, without a claim of Wilson locality.

## 8. One prescribed exact fine label, including a nonzero label

There is a sharper consequence if the number of occupied labels is only polynomial. No condition on their energies or signs is needed in this version. Fix a prescribed fine label $v$ with a small principal representative, $\rho=P/(1+|v|_\infty)\to\infty$. On the same ordered witnesses as before, suppose for some fixed $C,\gamma$ that
$$
   \sum_{l\in\mathcal M} w_l=1-o(1),\qquad
   N=|\mathcal M|\le C\rho^\gamma,\qquad
   \log(1+z_v(s))\le P^{1-\delta+o(1)} .                             \tag{17}
$$
Then $m\ge3\delta/\alpha$. In particular one can use exactly $v=(1,0,0)$, with no aliases and no assumption on the zero-sector trace. Even $\mathcal M$ need not include the tested label. This proof combines the relative estimate (8) with positivity of the **absolute** Fourier transform and a delay argument from [the finer class proof](WILSON_WINDOW_SECTOR.md).

For all sources together replace the phase in $C_S$ by $e^{2\pi i\ell_i\cdot h/P}$. Write $C^*(h,t)$ for the resulting correlation and $A^*_v(t)$ for its Fourier coefficient with phase $e^{-2\pi i v\cdot h/P}$. Thus $A^*_v$ selects the terminal state $i$ alone. Estimate (5) holds with $\pi(S)=1$ because the extra phase depends only on $j$ and has modulus one. Moreover $C^*(h,t)\ge0$. Its integral uses the original exterior kernel and the nonnegative facing kernel with one shifted endpoint. The tuple average inserts the even power $X^k$. Hence
$$
           0\le A_l^*(t)\le A_0^*(t)\quad\text{for all }l .
$$
Apply (8) to sources with labels in $\mathcal M$. Every term it counts has terminal label in $\mathcal M$, so
$$
        N A_0^*(t)\ge\sum_{l\in\mathcal M}A_l^*(t)
               \ge c P^{-3} e^{-kat}.                              \tag{18}
$$
Only the lower bound on this **sum** uses equal momenta. We do not presume equality of the two Fourier projections.

In the Fourier sum for $v$ the cosine is at least $1/2$ for $|h|_\infty\le\rho/24$. Using positivity there, and (5) on the outer shells with mesh volume $D^{-3}$, gives
$$
 P^3 A_v^*(t)\ \ge\ \frac{c}{2N}e^{-kat}
           -C_k\big(\rho^{3-d/2}+P^{3-k/2}\big),\qquad
 P^3 A_v^*(0)\le C_k.                                               \tag{19}
$$
The first inequality holds at every sufficiently late delay in the range of (5). For $v=0$, (18) already suffices.


For a contradiction suppose $m<a_0<a<b<3\delta/\alpha$. Set $p_*=b/(b-a)$. Choose the **fixed** even $k$ large enough and $d>3k$ so that
$$
   k/2-3>\gamma p_*,\qquad d/2-3>\gamma p_*,
   \qquad (2+2\gamma p_*/3)/k<\delta-\alpha b/3 .
$$
At the regulator take $t_1=\lceil(\log N+B)/(k(b-a))\rceil$ for a sufficiently large fixed $B$. Choose $B$ so $t_1\ge t_0$ of (8). It is $O(1+\log P)$. The leading term in (19) is at least a constant times $N^{-p_*}$. Both errors are $o(N^{-p_*})$. Discarding $E_i-E_j\ge kb$ costs at most $C_k e^{-kbt_1}$ after multiplying by $P^3$, less than a quarter of that leading term by taking $B$ sufficiently large. On the other side $E_i-E_j<-P^{-1/2}$ costs at most $P^3 e^{-(P-2w-t_1)/\sqrt P}$ since $A_v^*(P-2w)\le1$ by the unprojected reversed-window pairing. On the remaining band the multiplier at $t_1$ is at most $e^{t_1/\sqrt P}\le2$ eventually. Thus for $t=s/2$,
$$
        A_v^*(t)\ge c' P^{-3} N^{-p_*} e^{-kbt}.                     \tag{20}
$$
This step goes through the zero-delay spectral measure. It works even if $t_1>t$.

For completeness the upper bound on the absolute projection follows from a variant of §4. Keep $K_{t,v}$ in the facing gap, the whole exterior kernel in the other. The variation has mass at most one and charges at most $\sqrt{\mu(B)}$ on a single-window event, by Fourier averaging shifted closings and splitting off an exterior half-ring as in (9). At each shift the other unmarked half kernel is a translate of $Q_{P/2}$ on one endpoint. Its pairing with the nonnegative marked half kernel is at most $\mu(B)^{1/2} Z$ **after** Cauchy–Schwarz using the ordinary square of the marked half. More explicitly, place the event in the first window and combine the facing gap with the second window and the free exterior remainder. Their unmarked product is a free kernel with the shift at the external endpoint by commutation. This leaves an ordinary half-ring event kernel $J_B$ with $\|J_B\|_2^2\le Z\mu(B)$. Reverse the orientation for the other event.

For a joint event of independent probability $p>0$ split the exterior at energy $H_0=\log(1/p)/P$. The high contribution in total variation is bounded by
$$
       Z^{-1}\|K_{t,v}\|_2\,\|Q_e^{>H_0}\|_2
             \le \sqrt{z_v(2t)/Z}\,e^{-(e-P/2)H_0}.
$$
Indeed integration of absolute values over both ordinary window paths applies the contraction $Q_w\otimes Q_w$ between the two absolute kernels. Discard the windows of $d\sigma/d\mu>p^{-1/8}$ on the **unsplit** measure at cost at most $2p^{1/16}$. On the remainder the low part costs at most $p^{-1/8}e^{(P-e)H_0}\sqrt{z_v(2t)p}$ by the diagonal argument in (10)–(11), retaining $|K_{t,v}|$ itself. Since $e\ge3P/4$ eventually, the total is at most $2p^{1/16}+2\sqrt{z_v(2t)}p^{1/8}$. Apply (4) and integrate as in §5. This yields
$$
             A_v^*(t)\le C_k
               \left[\frac{1+\log(1+z_v(2t))}{P}\right]^{3k/2}.
$$
Comparison with (20) implies
$$
        1+\log(1+z_v(s))
              \ge c''P^{1-2/k}N^{-2p_*/(3k)}e^{-bs/3},               \tag{21}
$$
contradicting (17) by the chosen exponents. All clocks and measures in these arguments use one and the same box and coefficient.

The additional label condition in (17) remains a serious physical requirement. The example in §7 explains why fine-momentum occupancy cannot be silently bounded in terms of the number of macroscopic cells. One can guarantee it from a polynomial physical momentum quantile on the actual thermal law, since physical momenta are spaced by $2\pi/P$. The proof does not establish such a quantile.

~~~sh
python3 -B -W error scripts/check_wilson_window_quantile.py | diff -u data/wilson_window_quantile.json -
~~~

The replay uses transfers on finite translation orbits, including rare high-energy states. It checks the distinction between the two projections, the marginal truncation and the weighted kernel bounds. It supplies no evidence that the required asymptotic upper bounds hold.
