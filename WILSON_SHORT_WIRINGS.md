# Short Wilson wirings can be read with stretched exponential accuracy

24 December 2026 AST · Proof for review · [Logarithmic depth](WILSON_LOG_DEPTH.md) · [Earlier one-tick calculation](WILSON_TWO_WIRINGS.md)

## 1. Uniform result

Use the two-replica model of [the two wirings](WILSON_TWO_WIRINGS.md#2-positive-marginal-and-exact-covariance). Fix $b_*>0$, take any $b\ge b_*$, let $N=4L$, and take two opposite passages of equal width $w$ in time $2L$ with spatial periods $N$. Each passage either preserves or swaps the copies, with signs $\sigma,\tau\in\{1,-1\}$. The four unnormalized laws have the same prior weight. The observing variables are the spatial links on the two remaining intervals in both copies, including the endpoint slices, in temporal gauge. The posterior means $F,G$ are the kernel ratios given there, and the signs are conditionally independent.

There exists $c_*>0$ such that for all sufficiently large $N$,
$$
   1\le w\le c_*\log N
   \quad\Longrightarrow\quad
   \mathbb E(1-F^2)+\mathbb E(1-G^2)
                             \ \le\ C e^{-c N^{1/16}}.               \tag{1}
$$
Constants may depend on $b_*$, uniformly with **no upper bound on $b$**. The same error bound holds for a binary decision using only the spatial links on two cuts in the two copies. The cuts may be set back up to $c_*\log N$ ordinary ticks from the passage on each side. The decision compares two products of transfer kernels between those cuts. No ratio of partition functions is needed.

For one-link heat bath or heat bath updating an entire spatial slice, the sum of the Dirichlet energies of $F,G$ is at most $C N^4 e^{-c N^{1/16}}$. The result holds also for the two simultaneous conditional updates of the two time parities on the fused cycle when the length between opposite fused sites is even. For diffusion the corresponding bound is $C b^2 N^3 e^{-c N^{1/16}}$. Thus the unsigned low-mode test for the sum of the signs fails on these short passages for cutoffs of inverse polynomial order, in the diffusion case for polynomially bounded $b$. This holds regardless of the value of the physical mass gap or the purity. The signed test retains cancellations and is unaffected by this obstruction.

The proof below also sharpens the affinity in [the depth result](WILSON_LOG_DEPTH.md#1-what-is-ruled-out) to $C e^{-c N^{1/16}}$ for a possibly smaller constant multiplying $\log N$.

## 2. A moment estimate for spatial averages

Use (3) of [the depth proof](WILSON_LOG_DEPTH.md#2-a-bounded-reading-that-works-also-at-large-b). Thus $A_j$ is the two-component angular reading on a $yz$ plaquette and $D_j=A_{j+1}-A_j$ along the $x$ axis. The spatial average $B_d(t)$ pairs $D_j(t)$ with $D_j(t+d)$ at each of the $N$ positions on one line. Use the homogeneous cube **subprobability** $\nu$ of [§3 there](WILSON_LOG_DEPTH.md#3-a-time-shift-estimate-with-the-normalization-kept), of mass $\mathcal P=Z(N)/Z(N/2)^2$. All partition integrals keep the three spatial periods $N$.

For any even integer $q\ge2$, $1\le d\le\sqrt N/100$ and sufficiently large $N$,
$$
 \begin{split}
  \|B_d(t+2)-B_d(t)\|_{L^q(\nu)}&\le C q N^{-1/4},\\
  \|B\|_{L^q(p^\circ)}&\le C q N^{-1/4}.                           \tag{2}
 \end{split}
$$
Here $B$ pairs the two lines on independent intervals, each with the original single-interval marginal at $s=0$ or $s=1$ of [§5 there](WILSON_LOG_DEPTH.md#5-independent-sides). The line times in the two independent copies are arbitrary. We use $q$ of order $N^{1/16}$. No regularity constants for local marks enter (2).

### Mixed differences of separated groups

First consider the two diagonal clocks of the cube. In either clock the positive transfer $K$ has nonnegative kernel and advances two heights. Set $n=N/2$, an **even** integer. Each scalar component of $A_j(t)$ reads transverse links on a single wall. In the trace of $n$ steps, a factor on an even wall is a multiplication operator of norm at most one. Factors on an intervening odd wall can be combined into the kernel $J$ of that one step with $|J|\le K$ pointwise. Thus every decorated step obeys
$$
              \|J\|_{\mathcal S_n}\le (\operatorname{Tr}K^n)^{1/n}
$$
by expanding $\operatorname{Tr}((J^*J)^{n/2})$ and dominating its kernel factors. Here $\mathcal S_n$ is the Schatten norm of order $n$. The empty step has the same bound. Products of marks at a single height do not increase this cost. We expand all differences and dot products into scalar components as needed.

Suppose $s$ marked groups can each be translated independently by one step of the **same** clock. Suppose also that for every such group its enclosing block has free gaps of at least $R/4$ steps to every other block on both sides, with $R$ large. Only these groups need isolation. Other marks remain fixed. The integral of the product of the $s$ step differences, times the other scalar marks, is bounded by
$$
                            (C/R)^s .                               \tag{3}
$$
Indeed use a complex displacement $z_i$ for each isolated group in its two adjacent free gaps. This changes each free power to $K^{g+z_i-z_j}$, with the sign convention chosen by the ordering and zero displacement for fixed groups. The transverse position is fixed in the coordinates of the clock. Choose the closing point away from the translated blocks, with the transverse shift kept. Use $|z_i|<R/32$ so all changed real gaps stay positive. Groups of fixed marks without free gaps between them can be one block. The trace is holomorphic on this polydisc, first by finite spectral approximation in the free positive powers, then by local uniform convergence. More explicitly a longest free positive power has locally a strictly positive minimum real part. For traces, approximate that power and the other variable powers using a smaller positive exponent in their spectral tails, using the trace class of $K$ and fixed finite volume. In the application all varying gaps can be kept larger than two.

For a complex free power of real part $h>0$ use its Schatten norm of order $n/h$, equal to $(\operatorname{Tr} K^n)^{h/n}$. Real lengths sum to $n$, counting every decorated step as one. Schatten Hölder and (8) of [the depth proof](WILSON_LOG_DEPTH.md#3-a-time-shift-estimate-with-the-normalization-kept) bound the modulus by one after normalization. This is why the single-step decomposition matters for a group of large width. A bound on its operator norm alone would have lost some of the clock. Cauchy's estimate on polydiscs centered at the points of $[0,1]^s$, followed by integration of the mixed first derivative, proves (3). The estimate works with shifts in either orientation, after fixing one orientation for the clock.

In the ordinary spatial clock $x$ for an independent interval marginal, keep the entire original model producing that marginal. The same proof applies with $n=N$ and the actual partition function as denominator. All marks are now multiplication operators on spatial-clock cuts. There is no closing shift.

### Counting the tuples

Expand the even moment with $q$ indices $j_1,\ldots,j_q$. Let $R=\lfloor\sqrt N\rfloor$. Connect indices at cyclic distance at most $R$ and let $s$ be the number of isolated indices. The normalized count at given $s$ is bounded by
$$
                (q+1)^q\big((2R+1)/N\big)^{(q-s)/2}.               \tag{4}
$$
Choose an oriented spanning forest by giving each index a parent or a root mark. Each root has $N$ choices, each child at most $2R+1$ choices, and every nonsingleton component has at least half its size in edges.

For the first line of (2), each isolated factor is a time difference of step two of a product supported within heights $d+2$ of its index in either diagonal clock. Use
$$
         \tau_{2e_t}-1=(\tau_{v_+}-1)\tau_{v_-}+(\tau_{v_-}-1),
                        \qquad v_\pm=e_t\pm e_x .
$$
In each term at least $s/2$ isolated differences use the same clock. Expand the other differences. In the selected clock the displacement of the argument by $v_\mp$ in the first term is only a transverse translation. The height distance modulo $N$ between origins was greater than $R$, leaving free gaps at least $R/4$ steps after rounding to even walls and allowing the indicated supports. Apply (3) to all selected groups. The scalar expansions and choices cost at most $C^q$, giving $C^q R^{-s/2}$. For the second line of (2), after expanding the component pairings, apply (3) to the differences at all isolated sites in just one of the independent intervals. The remaining expectations are bounded by $C^q$. This gives the same estimate or better. Multiply by (4) and sum over $s$, obtaining (2).

### Recovering one time tick

Write $B_i=B_d(i)$ in this paragraph. The [Route E audit, §2.3](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE76_55D_AND_OPENAI_107_110.md) caught an error in the original mirror placement. The pair $B_1$ reads time $1+d$, beyond the old mirror $(d+3)/2$ when $d\ge2$. We use its corrected placement. Choose the smallest even integer $2m\ge d+1$ and reflect about time $a=(d+1+2m)/2$, with the opposite mirror at $a-N/2$. Then $a\ge d+1$ and $a-N/2<0$, so the support of $u=((B_0-B_1)_+)^q$ lies in the closed reflection half. A slice on the mirror is allowed by conditioning on the two fixed slices. Time reversal interchanges the two ends of a pairing. Thus $\Theta u=((B_{2m+1}-B_{2m})_+)^q$. Reflection positivity against the constant gives
$$
        \left(\int u\,d\nu\right)^2
                    \le\mathcal P\int u\,\Theta u\,d\nu .
$$
Where both differences are positive, their product is at most the square of their arithmetic mean. Their sum is $(B_0-B_{2m})+(B_{2m+1}-B_1)$. Hence the right side is bounded by $\|B_0-B_{2m}\|_{2q}^{2q}$ by the triangle inequality and $\mathcal P\le1$. Reverse both signs and telescope the even shift in $m$ steps to obtain
$$
 \|B_d(t+1)-B_d(t)\|_q
 \le 2^{1/q}m\|B_d(2)-B_d(0)\|_{2q}
 \le C d q N^{-1/4}.                                                 \tag{5}
$$
For any $|j|\le20d$ telescope in steps of two and use (5) at most once. This costs $C d q N^{-1/4}$ for the whole displacement, so the probability estimate below survives unchanged. An estimate restricted to even shifts by itself permits persistent alternation.

## 3. A weighted lower tail

Keep $\rho$ from [the one-step proof](WILSON_LOG_DEPTH.md#2-a-bounded-reading-that-works-also-at-large-b), uniform for $b\ge b_*$. Take
$$
       d\le\frac{\log N}{32\log(1/\rho)},\qquad
       h=\rho^d\ge N^{-1/32},\quad Q=2\lceil N^{1/16}\rceil .
$$
For $|j|\le20d$, (2) and (5) with $q=Q$ and Markov's inequality give
$$
 \nu\{|B_d(j)-B_d(0)|>\delta\}
               \le (C d Q N^{-1/4}/\delta)^Q .
$$
Put $\Delta=h/(2Q)$ and $\delta=c_0 h\Delta$ with a sufficiently small fixed numerical $c_0$. This last probability is at most $e^{-4Q}$ for sufficiently large $N$, since $d Q^2 N^{-1/4}/h^2=O(N^{-1/16}\log N)$. Under independent intervals the second bound of (2) gives $p^\circ\{B>h\}\le e^{-4Q}$.

For $h\le y\le2h-2\Delta$ write $P_y=\nu\{B_d(0)\le y\}$. Let $\phi$ be one below $y$, zero above $y+\Delta$ and linear between, $W=\phi(B_d(0))^2$. Repeat [the reflection inequalities](WILSON_LOG_DEPTH.md#4-a-lower-tail-estimate-by-reflection). Every replacement of $W$ by the product of the two displaced copies of $\phi$, or by a unit translate of $W$, now has $L^1$ error at most
$$
           \eta_y=2(\delta/\Delta)P_{y+2\Delta}+2e^{-4Q}.          \tag{6}
$$
Indeed on the simultaneous good event both changes of argument are at most $\delta$ and all factors vanish if $B_d(0)>y+2\Delta$. On its complement use the error bound one. The same recurrence gives
$$
      4h\int W\,d\nu-C\eta_y
       \le\int W B_d(0)\,d\nu\le2h\int W\,d\nu .
$$
The constant is numerical because the two geometric error sums have ratio $\rho\le1/2$. In particular $P_y\le C\eta_y/h$. Choosing $c_0$ small gives $P_y\le P_{y+2\Delta}/2+e^{-3Q}$. Iterate $Q$ times, using $P_{2h}\le1$. We have proved
$$
       \nu\{B_d(0)\le h\}+p^\circ\{B>h\}
                                \le C e^{-c N^{1/16}} .             \tag{7}
$$
In the four-interval argument (11)–(12) of [the depth proof](WILSON_LOG_DEPTH.md#6-joining-four-intervals), these are the only two probabilities needed. The same stretched exponential form survives taking fixed roots. This proves the stronger affinity statement, including comparison with every product. In particular the mutual information of the two retained intervals in the homogeneous ring is at least $c N^{1/16}$ for large enough $N$, by Jensen on the logarithm of the square root of the likelihood ratio.

## 4. An explicit decision

Use the first passage. Take two cuts outside it, at distances $r_1,r_2$ into the neighboring intervals, and put $d=w+r_1+r_2$. It suffices that $d$ lies in the range of §3. Thus $c_*=1/(128\log(1/\rho))$ works in §1. Define events $A,B$ by testing if the pairing of the incoming line of copy one with the outgoing line of copy one or two respectively exceeds $h=\rho^d$. These are two scalar comparisons. Write $q_{ij}$ for the four corner measures divided by $Z(N/2)^2$, with $i$ the sign on this passage. The two equal corners have mass one. Each unequal corner has mass $\mathcal P$. The mixture used for posterior inference is their sum divided by $2+2\mathcal P$.

With $\epsilon=C e^{-cN^{1/16}}$, the independent estimate and the cube estimate give
$$
 q_{++}(B),\ q_{--}(A),\ q_{+-}(A^c),\ q_{-+}(B^c)\ \le\ \epsilon .  \tag{8}
$$
In an equal corner the indicated wrong pair belongs to different independent copies after a possible relabeling. In an unequal corner the indicated true pair lies $d$ consecutive ticks apart on the unfolded homogeneous cube. Neither fact requires a bound on $\mathcal P$ from below.

Use the two **whole spatial cuts** $X=(X_1,X_2),Y=(Y_1,Y_2)$ at the selected distances. Their four marginal densities still obey
$$
                        q_{++}q_{--}=q_{+-}q_{-+}.                  \tag{9}
$$
In fact writing $K$ for the ordinary single-copy transfer, let $M^d_+(X,Y)=K^d(X_1,Y_1)K^d(X_2,Y_2)$ and $M^d_-$ the product with the outgoing labels exchanged. After integrating both intervening arcs the density is proportional to $M_i^d(X,Y) M_j^{N/2-d}(Y,X)$ with the same proportionality constant for all corners. This follows from kernel composition and the commuting copy interchange. The temporal gauge on the ordinary intervals leaves no extra projection to impose, since both arcs contain an integrated passage with its gauge projections. Thus (9) holds on these cuts. There is no need to assume it survives further marginalization down to the lines.


Choose the sign with larger $M_i^d$, breaking ties arbitrarily. At the two cuts this minimizes the total probability of error for the first sign. Before normalization the integrated minimum of the two row sums is at most the sum of the four integrated pairwise minima, one entry from each row. The following estimates use (9) on the cuts and the events of (8), which are readable there.

* For $++,-+$ use $B$ and its complement to get $2\epsilon$. For $+-,--$ use $A$ and its complement.
* For $++,--$ pay at most $2\epsilon$ on $A\cup B$. On $A^c\cap B^c$ dominate the minimum by $\sqrt{q_{+-}q_{-+}}$ and apply Cauchy, costing at most $\epsilon$.
* For $+-,-+$ pay at most $2\epsilon$ on $A^c\cup B^c$. On $A\cap B$ use $\sqrt{q_{++}q_{--}}$, again costing at most $\epsilon$.

This bounds the error by $5\epsilon$ after normalization. The other passage is identical. The mean square loss of the full posterior mean is no larger than four times the error of any binary decision. This proves (1). The line statistics furnish the comparison bounds and the actual decision can use the full pair of cuts.

## 5. Dynamics of the signs

If an update omits the variables needed by a sign decision $\widehat\sigma$, its conditional residual $Q$ satisfies
$$
     \|QF\|^2\le\|F-\widehat\sigma\|^2
                 \le\mathbb E|\sigma-\widehat\sigma|^2 .
$$
Choose the two observing cuts set back zero or one tick on each side to avoid an updated link or slice. The same choice avoids an entire time parity in the cycle in which both ends of each passage are fused as a single site. In either case the decision is measurable from the unupdated data. The conclusion follows by summing over the prescribed updates, and the same proof works for any collection of updates for which two such cuts survive.

For diffusion, $dF=(1-F^2)d\log(M_+^w/M_-^w)/2$. Static weights cancel in the logarithmic difference. Each endpoint link derivative of one log kernel is bounded by $b$ after the static term is removed, by conditioning on its single adjacent temporal face. There are $12N^3$ endpoint slots in the two copies. Sum the squares and use $(1-F^2)^2\le 1-F^2$. This proves the energy statements.

By the [corner identity](WILSON_TWO_WIRINGS.md#2-positive-marginal-and-exact-covariance),
$$
        \|F\pm G\|^2
         =2\pm 2\frac{1-\mathcal P}{1+\mathcal P}
                         +O(e^{-c N^{1/16}}) .
$$
The means vanish. For a sum of the stated nonnegative heat-bath generators, the squared spectral mass of either centered combination at rates $\ge\lambda$ is bounded by its Dirichlet energy divided by $\lambda$. Thus at every inverse-polynomial $\lambda$ the low part of $F+G$ has mass at least $2-o(1)$. For diffusion the same holds when $b$ grows at most polynomially in $N$. This is an intrinsic slow binary decision in the augmented experiment. It gives no evidence one way or the other for a small physical transfer gap.

The [length comparison](WILSON_WIRING_LENGTH.md) gives the matching logarithmic upper order for $b\le0.835$ and an exact signed test on the whole-slice dynamics. See its [finite checks](WILSON_WIRING_LENGTH.md#6-checks-and-scope) for the numerical and Lean coverage. The multi-insertion interpolation and the probabilistic estimates here are written proofs for review.

