# A three-clock directional test for pressure at the fourth power

[Ordinary pressure comparison](WILSON_PRESSURE_DYNAMICS.md) · [Two-dimensional shift test](WILSON_RESIDUAL_TEST.md) · [Diagonal return comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md) · [Marked faces](WILSON_RG_EXIT_AUDIT.md)

Consider the ordinary periodic four-dimensional isotropic $SU(2)$ Wilson integral, at the same actual bare coupling on all auxiliary boxes for a given cutoff. Assume the one-reference bound, common physical extraction and directional comparison [A6, A69–76](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures). Write $p_i$ for excess pressure above the same bulk with $i$ finite periods and the others infinite. Put
$$
                    B_1(T)=T^4 p_1(T),\qquad B_2(T)=T^4p_2(T,T).
$$

**Result.** A uniform lower bound on one averaged, time-centered difference of shifted log partition functions would imply $p_1(T)=O(T^{-4})$. The test detects even an arbitrarily slow unbounded factor multiplying $T^{-4}$. It makes no power-law hypothesis. A second version would give $p_2(T,T)=O(T^{-4})$ as well. When $p_1(T)=o(T^{-4})$, an asymptotic sign in the second version suffices to give $p_2(T,T)=o(T^{-4})$, without assuming integrability of $T^3p_1(T)$.

The lower bounds themselves remain open. Positive spectral multiplicities give a related inequality before taking logarithms, which is insufficient. Even the two fourth-power bounds permit massless thermal scaling.

## 1. The two tests

Take $t_0>2R$ above the physical thresholds, $T=m t_0$ with $m$ a positive integer tending to infinity, and $K=2^{17}$. Use $d=3$ or $2$ wide spatial sides $X_i=C_i M T$, with $M\to\infty$ through integers. In the second case the remaining spatial side equals $T$. The positive integers $C_i$ are chosen at each fixed $m$ by §2 to make a finite number of changes of basis exact. Let $V$ be the product of the three spatial lengths. Use the following time spacings and grid sizes.

| Wide directions $d$ | First time $a$ | Grid $N$ |
|---|---:|---:|
| 3 | $t_0$ | $\lfloor m/K\rfloor$ |
| 2 | $T/(K N)$ | $2^{30}$ |

Only use large enough $m$ that $a>R$ and $N\ge2$. In each wide axis choose $x_i=a(I_i-I'_i)$ independently, with the two indices uniform on $\{0,\ldots,N-1\}$. Thus $|x_i|\le T/K$. Close the temporal generator by this spatial displacement, keeping the other periods ordinary. Let $Z_v(x)$ be the original Wilson integral at time $v$ with this closing. At each finite mesh all these numbers are strictly positive.

Use the quantity
$$
 C_d(T)=\limsup_{M\to\infty}\limsup_{\rm mesh}
 \frac{T^3}{V}\mathbb E_x\left[
       \log Z_a(x)-2\log Z_T(x)+\log Z_{2T-a}(x)\right].            \tag{1}
$$
Round $t_0$ in mesh ticks to sufficiently divisible integers approaching its physical value. The required divisibilities are finite at each $m,M$, and the mesh limit is taken first on the same ordinary extraction. Include even heights whenever the diagonal transfer or the return inequality needs them. All terms linear in the time cancel. In particular (1) needs neither an infinite-volume subtraction nor the leading transfer eigenvalue for its evaluation.

We prove the following implications.
$$
\begin{aligned}
 \limsup_{T\to\infty} B_1(T)=\infty
       &\quad\Longrightarrow\quad \liminf_{m\to\infty} C_3(m t_0)=-\infty,\\
 B_1=O(1),\quad\limsup_{T\to\infty} B_2(T)=\infty
       &\quad\Longrightarrow\quad \liminf_{m\to\infty} C_2(m t_0)=-\infty,\\
 B_1\longrightarrow0
       &\quad\Longrightarrow\quad
 \liminf_{m\to\infty} C_2(m t_0)\le-\limsup_{T\to\infty} B_2(T).
                                                                    \tag{2}
\end{aligned}
$$
In particular a positive area coefficient $D_\infty=\lim T^2 p_1(T)$ forces an unbounded negative signal in the first test. Section 4 gives a quantitative bound on the selected sequence.

## 2. Removing one displacement while keeping the others

In the proof only, write $F_v(x)$ for the log partition after subtracting the common bulk, divided by the original spatial volume $V$. When the geometry changes continue to divide by that same $V$. Use upper or lower limits in the order in (1). Write $p(v)=p_1(v)$ for $d=3$ and $p(v)=p_2(v,T)$ for $d=2$. For the original unshifted boxes $F_v(0)$ tends to $v p(v)$, by the commuting monotone limits of ordinary rectangular pressures. The same statement holds with a spatial volume ratio if a wide side has been multiplied by a fixed factor.

**Upper bounds.** For all shifts one can drop the closing translation using the positive transfer and a unitary. If $z=\max_i|x_i|>0$ one can also exchange the clock and that axis as in [the two-shift argument](WILSON_RESIDUAL_TEST.md#2-ordinary-and-shifted-upper-bounds). With $q=X_i/z$ integral, choose the original time generator $(v,z,y)$ and $q$ times that generator minus $(0,X_i,0)$ as new generators. Here $y$ lists the remaining displacements. Read the $z$ axis as clock and drop its closing translation on the skew spatial torus. Read the old temporal direction with period $qv$ and drop its remaining shift $qy$. The product of periods is unchanged, and $qv$ tends to infinity with the wide sides. Hence
$$
            \overline F_v(x)\le v p(v),\qquad
            \overline F_v(x)\le v p(z)\quad(z>0).                 \tag{3}
$$

**Lower bound at the middle clock.** Use reflections to take all $x_i\ge0$. Start at $t=T$, and at each step remove the next positive displacement $z=x_i$ while keeping the others $y$. At that step the current time is $T-\sum_{j<i}x_j$. In the time and $i$ plane put
$$
 U=(t+z)/2,\quad W=(t-z)/2,\quad
 h=X_i/(t+z),\quad l=ht.
$$
Use the first generator $p=(t,z,y)$ and replace the $i$ period by $hp-(0,X_i,0)=(l,-l,hy)$. Choose $h$ integral and $hy_j/X_j$ integral on every later axis. Subtract those later periods so that the second generator is now $(l,-l,0)$. Under the [diagonal transfer A4–5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights), the first generator is a clock $U$ in direction $(1,1)$ with a fixed closing $W$ along $(1,-1)$ and the later shifts $y$. A clock $W$ with the same closing gives first generator $(t-z,0,y)$. Subtract $l/(t-z)$ copies of it from the second generator. Provided $l/(t-z)$ and $l y_j/((t-z)X_j)$ are integers, this leaves the ordinary $i$ period $l$ up to sign. Only the shifts $y$ remain.

These divisibilities and the upper-bound ones hold simultaneously. Work backwards from the last wide direction. For each of the finitely many shifts at fixed $m$, $t/T,z/T,y_j/T$ are rational. After $C_j$ for $j>i$ are set, take $C_i$ a common multiple clearing all the displayed denominators and $X_i/z$ for every positive grid difference. All later spatial sides remain unchanged until their own step. No bound on the sizes of the $C_i$ is claimed.

Let $Q$ denote the trace at this fixed diagonal closing and $Z_+$ the corresponding unshifted diagonal trace. Use [the return comparison A3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift) with earlier clock $r=W/2$. It gives
$$
       \log Q(U)\ge(1+\epsilon)\log Q(W)-\epsilon\log Z_+(r),
       \qquad \epsilon=4z/(t-z).                                  \tag{4}
$$
The bulk cancels since $U=(1+\epsilon)W-\epsilon r$. The closing is a translation preserving the wall variables' measure and commuting with the positive diagonal transfer. At $r$, subtract $l/r$ copies of $(r,r,0)$ from $(l,-l,0)$, then drop the axial closing. Thus $Z_+(r)$ costs at most the ordinary log partition at lengths $r,2l$ in this plane with all other sides unchanged. Since $l/X_i=t/(t+z)\le1$ and previously modified sides have also shortened, the upper bound after bulk subtraction and division by $V$ is $2r p(r)$.

## 3. Large values of the pressure

Write $B=B_{4-d}$, so $B(T)=T^4 p(T)$. First suppose $B$ is unbounded. Select integer $m\to\infty$ with $B(T)>0$ tending to infinity and maximal so far on the grid $t_0,2t_0,\ldots,T$. This is possible by pressure monotonicity. If instead $d=2$ and $B$ has positive finite upper limit, choose a sequence approaching that limit on the grid. For any fixed $0<\alpha<1$, on either sequence, uniformly over $\alpha T\le u\le T$,
$$
                       B(u)\le (1+o(1))B(T).                       \tag{5}
$$
For the unbounded case round $u$ down to the preceding grid point and use the fourth power of the length ratio. The same rounding shows that the grid and continuous upper limits agree.

All earlier clocks $r$ in (4) lie between $T/5$ and $T/4$. In particular $p(r)\le 2\cdot 5^4 p(T)$ for large $T$ by (5), using $p_2(r,T)\le p_2(r,r)$ when needed. Thus $2r p(r)\le625 T p(T)$. After at most three removals the time is at least $(1-3/K)T$, each wide side is at least $1-2/K$ times its original length and the remaining pressure is at least $p(T)$. With $\epsilon\le4/(K-3)$, iteration of (4) yields
$$
 \frac{\underline F_T(x)}{T p(T)}
 \ge(1-3/K)(1-2/K)^3-625[(1+4/(K-3))^3-1]>\frac9{10}.             \tag{6}
$$
All mesh and width limits here are taken at each fixed $T$. This estimate includes simultaneous displacements, without a sign assumption on their Fourier coefficients.

For the late time $v=2T-a$, [the one-direction pressure inequality](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) and (3) give
$$
 \frac{\overline F_v(x)}{T p(T)}
 \le T/v+\frac{v}{T}\frac{p_{\rm rest}}{p(T)},                    \tag{7}
$$
where $p_{\rm rest}=0$ for $d=3$ and $p_{\rm rest}=p_1(T)$ for $d=2$. In the second case we are using either $B_1=O(1)$ and $B_2(T)\to\infty$, or $B_1\to0$ and $B_2(T)$ bounded away from zero. Thus (7) is below $0.51$ eventually.

## 4. Suppression of the first clock

Each grid point has probability at most $N^{-d}$. The shell with $z=ka$ has $24k^2+2$ points in three dimensions and $8k$ in two dimensions. At zero use the unshifted bound in (3).

For three shifts, $a=t_0$ stays fixed. By (3),
$$
 \frac{\mathbb E\overline F_a(x)}{T p_1(T)}
 \le \frac{m^3}{N^3}
       \frac{B_1(t_0)+\sum_{k=1}^{N-1}(24k^2+2)B_1(k t_0)/k^4}
            {B_1(T)}
 \longrightarrow 0.                                               \tag{8}
$$
Indeed $m/N$ is bounded and each fixed normalized term tends to zero. The record choice bounds the summands by $26/k^2$. This step allows very slow growth of the pressure coefficient.

For two shifts $a/T=1/(KN)$ is fixed. For $a\le u\le T$, the one-direction bound gives
$$
 p_2(u,T)\le (u/T)^2 p_2(u,u)+p_1(u).
$$
In units of $p_2(T,T)$ the first term is at most $2(T/u)^2$ by (5), and the second is $o(1)$ uniformly by the assumptions just after (7), since $KN$ is fixed. Therefore
$$
 \frac{\mathbb E\overline F_a(x)}{T p_2(T,T)}
 \le\frac{2K}{N}\left(1+8\sum_{k=1}^{N-1}\frac1k\right)+o(1)
 \le \frac{2K}{N}(1+8\cdot30)+o(1)<0.06                         \tag{9}
$$
eventually. Each dyadic shell of the harmonic sum costs at most one. Combining (6)–(9) gives $C_d(T)\le -B_{4-d}(T)$ for all sufficiently large times on the chosen sequence. This proves (2) for positive upper limits. If $B_2(T)\to0$, the two positive log terms in (1) are bounded above on the normalized scale by $o(1)$ using (3) and $a/T$ fixed. The lower proof (4) bounds the middle one below by $-o(1)$ using the same fixed ratios. This proves the remaining case.

## 5. A logarithmic weight and a conditional gap test

Take $w(T)=1$ or $w(T)=1+\log(T/t_0)$. The two-shift test satisfies
$$
 w B_1\to0\quad\Longrightarrow\quad
 \liminf_{m\to\infty}w(T)C_2(T)\le-\limsup_{T\to\infty}w(T)B_2(T),
 \qquad T=m t_0\ \text{on the left}.                               \tag{10}
$$
Indeed choose records or near upper limits of $wB_2$ instead of $B_2$. Uniformly on each fixed ratio interval $[\alpha T,T]$, $w(u)/w(T)\to1$, so (5) still holds when the upper limit is positive. In (7) and (9) one only needs $\sup_{\alpha T\le u\le T}B_1(u)/B_2(T)\to0$ with fixed $\alpha>0$. This follows from the weighted hypotheses since $w(T)B_2(T)$ is bounded below on the selected sequence. The zero case also follows by keeping the weight in the final argument of §4.

There is a converse at zero. If $wB_2\to0$ then $wC_2\to0$ on the grid, provided the integers $C_i$ of §2 include the following finitely many additional divisibilities. For the late time simply apply the lower comparison (4) starting at $t=2T-a$. For the first time use axial A3 with the same shifts to give
$$
              \log Z_a(x)\ge 5\log Z_{a/3}(x)-4\log Z_{a/6}(0).
$$
Start the removal of displacements at $t=a/3$. Allow $z>t$ by using $|W|$ for the earlier clock in (4), keeping the signed closing $W$ and using $r=|W|/2$. Now $\epsilon=4\min(t,z)/|t-z|$. For $z>t$ the earlier generator is $(0,z-t,y)$. Adding $l/(z-t)$ copies to $(l,-l,0)$ and clearing later shifts leaves the ordinary side $(l,0,0)$. Read the old $i$ direction as time with the same remaining shifts. Thus in both cases the new clock is $|t-z|$. It stays an integer plus or minus a third in units of $a$ and never vanishes. These finitely many rational clocks and side ratios can be included in the same backward choice of the $C_i$ as before. All earlier and auxiliary clocks exceed $R$ eventually.

All unshifted pressures in these comparisons are nonnegative after the bulk subtraction and the stated limits. At any of the finitely many fixed clock ratios $v/T>0$ their contributions in units of $V/(T^3 w(T))$ tend to zero, since $p_2(v,T)\le p_2(\min(v,T),\min(v,T))$. The same is true for each shifted term by the lower comparisons and (3). This proves the converse. This argument uses the fixed grid of the two-shift test.

In particular assume
$$
  (\log T)B_1(T)\to0,\qquad
  \liminf_{m\to\infty}(\log T) C_2(T)\ge-1/4,\qquad T=m t_0
     \ \text{in the second limit}.
$$
Then $\limsup(\log T)B_2(T)\le1/4$. For $c(L)=L^4p_3(L,L,L)$ the [triangular pressure inequality](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) gives $(L^2 c(L))'\le6 L B_2(L)$ almost everywhere. Integration using $\int^L s\,ds/\log s\sim L^2/(2\log L)$ yields $\limsup(\log L)c(L)\le3/4$. Under the additional common extraction and field hypotheses specified in [the scale margin criterion, §§1 and 4](WILSON_SCALE_MARGIN.md), this implies $E_H((0,\mu))=0$ for some $\mu>0$. The first hypothesis alone allows a divergent integral of $T^3p_1(T)$. Neither hypothesis has been proved here for the actual large-period Wilson family.

## 6. The sign problem

For fixed periods, the quantity
$$
                    Z_a(x)Z_{2T-a}(x)-Z_T(x)^2
$$
has nonnegative Fourier coefficients on the finite group of spatial translations. In fact a spectral pair with transfer eigenvalues $\lambda_i,\lambda_j$ contributes to its product character with symmetrized coefficient
$$
       \tfrac12(\lambda_i\lambda_j)^a
                    (\lambda_i^{T-a}-\lambda_j^{T-a})^2 ,
$$
with times now in ticks. The average over the grid difference in (1) preserves this sign because it weights each character by an absolute square. But (1) averages the **logarithm of the ratio**. A positive average of the unlogged difference is inadequate.

For example take a symmetric two-state stochastic transfer with eigenvalues $1,e^{-E}$, $E>0$, with the first grid translation acting by exchange and the other grid generators trivial. Use even $N$ and even translation order in the first axis. Then the shifted trace at time $v$ is $1+(-1)^{I_1-I'_1}e^{-vE}$ and its mean log is $\tfrac12\log(1-e^{-2vE})$, strictly concave in $v$. Products retain the negative sign at any multiplicity. This control only addresses the sign inference for an abstract grid group. It makes no assertion about unit-mesh translations or a four-axis Wilson model.

Conversely if the shifted log, up to terms affine in time, is an absolutely convergent sum of characters with coefficients $c\,e^{-vE}$, $c\ge0$, the same average of its second difference is nonnegative. This includes independent bosonic occupation factors by the logarithm series. No such representation is assumed for Wilson theory. The [marked-face comparison](WILSON_RG_EXIT_AUDIT.md) has an extensive one-sided cost and does not remove the bulk between the three different closing periods. The remaining estimate is a lower bound on (1) for the actual Wilson dynamics.
