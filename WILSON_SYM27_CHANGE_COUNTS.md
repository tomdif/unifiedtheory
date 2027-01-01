# Counting the changes seen by the spatial winding probes

23 December 2026 AST · Conditional research proof for review · [Electric splittings](WILSON_SYM27_ELECTRIC_RATES.md) · [Probabilities on a ring](WILSON_SYM27_CENTER_PAIRS.md) · [Diagonal charges](WILSON_SYM27_DIAGONAL_RUNS.md)

## 1. Counting convention and statement

Take all hypotheses and estimates of the three linked notes. In particular $m$ is fixed sufficiently large, $n=2^k m$, $b=b_k\to\infty$, $N=\sqrt b$. Use a fixed choice of $a,\tau,\delta,\xi$ as in the pair estimate. In **terminal** time units let $R,r_1,r_2,T_*$ be its block size, two separations and large calibration period (there denoted $T$). Work with the actual output of the auxiliary transitions over the fine periodic Wilson measure. The spatial winding probe on a seed has value $s\in G=(\mathbb Z/2)^3$. On a ring partitioned into consecutive $R$-blocks, erase the nonseeds. Whenever two successive seeds in this cyclic order have different signs, record a point at the **start of the earlier seed** with mark $g$ equal to their difference. A ring without seeds has no recorded points. All periods below are multiples of $R$. Put $J_d=J_g$ for $|g|=d$, from the original transfer.

The proposed limits are as follows. They hold uniformly under the same run assumptions as the spectral theorem.

* In the infinite-time vacuum at each fixed spatial size and coupling, the probability per $R$-block for a given nonzero mark is $(1+o(1))R J_g$ in the weak-box limit. The ratio tends to one even for the least frequent mark $111$.
* For $T J_1\to u$, $0<u<\infty$, scale the time ring to circumference $u$. The point processes converge to three independent rate-one Poisson processes, one per coordinate, each conditioned to have even total count. The initial sign is uniform and independent of the marks. The other marks disappear. In particular the mean number of changes tends to $3u\tanh u$.
* For $d=2,3$ and $T J_d\to u\in(0,\infty)$, keep just marks with $|g|=d$. The counts for the $\binom3d$ choices of mark converge to **unconditioned** independent Poisson processes of rate one in scaled time. Other changes can carry the closing charge.

We use convergence in law of finite point measures on a compact circle with the finite mark set. The observations are on the output links, with the erasure convention fixed above. In particular a rapid return inside one erased stretch leaves no recorded change.

## 2. A local count and estimates on the calibration ring

First count only pairs of successive seeds whose starting times differ by at most $H=R\lceil C N/R\rceil$, where $C$ is a sufficiently large fixed number. Write $I_g(l)$ for this event with mark $g$ at block start $l$. It uses at most $H+R$ steps. Its lift to the fine transfer, as in §2 of the electric-rate note, is an insertion $B_g$ of norm at most one, commuting with every center operation. Denote the vacuum expectation by $t_g=\langle\Omega,B_g\Omega\rangle$. This expectation agrees with the infinite-time cylinder limit for this finite event, by the simple Perron vacuum. Translations here and below are by whole terminal steps.

We give some details on lengths and multiplicities. On **any** ring with $\log T\le K_1 N$ in the exponential time range needed here, the probability of a changing run of length greater than $H-R$ is at most $e^{-K_2N}$ for any prescribed $K_2$ after choosing $C$ sufficiently large. Use (6) of the diagonal-charge estimate on that run and at most three others needed to close its charge. Sum lengths keeping half the length cost on the long run, at most four start factors $O(T)$, and boundedly many charge choices. Transfer from the truncated regular measure as in §1 of the probability note with a sufficiently large truncation constant. One can fix that truncation first, independently of $H$. On the infinite-time cylinder the same local cutoff can be used to the required **relative** accuracy. To see this, the event of a seed followed by no seed up to $H$ is local. On the calibration ring it requires a nonseed run of length at least $H-O(R)$ or only that initial seed on the whole ring. If the end sign matches, the same no-tilt nonseed price used in §1 of [center stability](WILSON_SYM27_CENTER_RUNS.md) and its interval lower bound (2) give a probability at most
$$
                C' T^2 \exp[-cH+C_m N+o(N)] .                       \tag{1}
$$
Indeed fix the maximal run, include the adjacent thirds, use the loss $-cD+o(D)+o(N)$ for length $D$ in the numerator and $-C_m N-o(D)-o(N)$ in the matched denominator, then sum at most $T^2$ choices. This applies with the same adjacent seed at both ends. For different signs use the changing-run bound. Thus the local event has arbitrarily small exponential probability after increasing $C$. Replacing the calibration circle complement by the vacuum costs less than $e^{-K_2N}$ by the transfer tail in §3 of the electric-rate proof, also for this local test. This justifies the infinite-time claim about lengths. We take $K_1$ larger than the largest needed action plus one and $K_2>10K_1$. Henceforth errors from these choices can be absorbed even after multiplying by $T^2$.

On the calibration circle, the joint probability of $j=1,2$ prescribed starts with respective nonzero charges $g_i$ is bounded by
$$
            C' \exp[-(\textstyle\sum_i D_n(g_i)-6\tau)N].            \tag{2}
$$
In fact, choose zero to three **other** changing runs to close the sum, sum their lengths and positions, and use (6) of the diagonal argument as in the proof of (4) of the pair estimate. Each additional start costs at most $C'T_* e^{-(S_n-\delta)N}$ after the length sum. The specified charges have no position cost. This proves (2) for distinct starts, also for pairs sharing a seed. The proof applies to untruncated counts on this ring. In particular $t_g\le C'e^{-(D_n(g)-6\tau)N}$ by the same vacuum replacement.


## 3. Relative precision from a neutral insertion

If two bounded center-invariant local tests of norm at most one have supports of total span $O(r_2)$ separated by at least $r_1/2$ on the calibration ring, their joint mean equals the product of their vacuum means up to $O(e^{-K_2 N})$. In the long arc use the vacuum projection. In the short separating arc the tests preserve the neutral sector, in which **only** the vacuum is below the eighth excitation. Apply the trace tail in §3 of the electric argument, which beats every fixed exponential. All statements use actual forward sampling and disjoint lifted slabs as in §2 there.

Put probes at $0,r_2$. Except for $O(r_1/R+1)$ boundary positions, the event $I_g(l)$ for $0\le l<r_2$ is separated from both by at least $r_1/2$ in terminal units after lifting. Jointly with a failed seed at either end it has probability $o(1)t_g+O(e^{-K_2 N})$ by the preceding observation, since failure is invariant and has probability $o(1)$. At the boundary positions use (2). For interior positions count the expected number of occurrences with a second change of any type on the arc. By (2) this is at most
$$
                C' r_2^2 e^{-(D_n(g)+S_n-6\tau)N}
                       =o(r_2 J_g).                                 \tag{3}
$$
The boundary contribution is at most $C'r_1e^{-(D_n(g)-6\tau)N}=o(r_2J_g)$. Here we used the fixed positive margins in the choice of $a,\tau$ and the spectral rate asymptotics.

With both endpoints seeds, if the net change is $g$ and no individual change is $g$, select two or three inside charges summing to $g$, then at most three complementary charges as in §2 of the pair proof. The resulting bound from (4) there is
$$
     C'\sum_{j=2}^3 r_2^j
              e^{-(D_n(g)+(j-1)\Delta_0-6\tau)N}=o(r_2J_g).
$$
If a change of type $g$ is present with other changes, (3) suffices. If just one change is present its sign is fixed by the endpoints. Thus by summing the interior probabilities and using §2 for missing long runs we obtain
$$
               p_g(r_2)=(1+o(1))(r_2/R)t_g+o(r_2 J_g).
$$
But (10) and the argument after it in the electric-rate proof give $p_g(r_2)=(1+o(1))r_2J_g$. Consequently
$$
                           t_g=(1+o(1))R J_g .                       \tag{4}
$$
This normalization uses a **count of changes**. It is stronger than a statement about their exponential costs.

## 4. The counting operator in each electric sector

Let $A_p$ be the character insertion of that proof. Choose the signs of real unit vectors $v_p$ so that $\langle v_p,A_p\Omega\rangle\ge0$. Both this matrix entry and $\langle\Omega,A_p v_p\rangle$ tend to one by (5)–(7) there. In the vacuum sector $A_0$ has nonnegative kernel. On the calibration circle three probes $F_p,F_{p+q},F_q$ separated successively by $r_1$ have product mean tending to one. Indeed they are seeds of the same sign with probability tending to one by the pair estimate and a union bound. Replacing the long complement by the vacuum and the short powers by the eight-state restrictions gives
$$
                     \langle v_p,A_{p+q}v_q\rangle=1+o(1).           \tag{5}
$$
All other matrix entries of the compression of $A_{p+q}$ vanish unless their sector indices differ by $p+q$.

Insert $I_g(l)$ between two $F_p$ tests with $l$ at distance $r_1$ from both, on the same calibration circle. The mean of the product is $(\chi_p(g)+o(1))t_g$. Indeed failures at the probes cost $o(t_g)$ by §3, and a second change on the arc costs $O(r_1 e^{-(D_n(g)+S_n-6\tau)N})=o(t_g)$ by (2), (4). With neither defect, the product of the two character readings is $\chi_p(g)$ on the event. Evaluate the same mean by projections as in (5), keeping errors $O(e^{-K_2N})$ on the discarded spectrum. The two propagations in sector $p$ have scalar factors tending to one. Since $B_g$ preserves sectors, this yields
$$
                  \langle v_p,B_g v_p\rangle
                            =(\chi_p(g)+o(1)) R J_g.                \tag{6}
$$
All these operators are slab integrals. No assumption of pointwise control of the normalized eigenfunctions is needed.


## 5. The first time scale

Let $TJ_1\to u$. By (6) and the ordinary fine trace, at each block start
$$
  \mathbb E I_g(l)
    = R J_g\left(\frac{\sum_p\chi_p(g)e^{-2u|p|}}
                       {\sum_p e^{-2u|p|}}+o(1)\right)
    = R J_g\big((\tanh u)^{|g|}+o(1)\big).                           \tag{7}
$$
The bounded lost width in the exponential factors here is $O(2^k(H+R+1))$ ticks and hence negligible on this scale. The discarded trace is smaller than any fixed exponential in $N$, as before. Summation over the $T/R$ positions and the long-run estimate give the stated mean $3u\tanh u$, and the probability of any other mark tends to zero.

At any fixed finite set of distinct time fractions use the nearest block starts. For a product of probes the separated arcs give a cyclic trace on the eight states, with the $A_p$ compressed as in (5). With $v_q\leftrightarrow\chi_q$, multiplication by $\chi_p$ sends $\chi_q$ to $\chi_{p+q}$. Thus the limiting trace is a product of multiplication operators and transition semigroups of the three independent rate-one signs, divided by the trace of the semigroup of time $u$. In particular the one-probe expectation of $F_0$ tends to one. The finite-dimensional laws of the observed signs, including the vanishing failure probabilities, follow by finite Fourier inversion. The cyclic trace has the following probability description. Start with a uniform sign, run independent Poisson flips, and condition on returning to the starting sign at time $u$. The latter event just imposes even parity on the three Poisson counts separately. The mean of each conditional count is $u\tanh u$, by differentiating the even power series for $\cosh u$.

To pass to point measures, split the ring into $M$ equal arcs up to block rounding. When all partition readings are seeds, the Hamming distances of successive readings sum to at most the total number of one-bit changes if there are no other marks. More generally the sum is bounded by the total number of changed **bits**, counting a mark $g$ with multiplicity $|g|$. Set the sum to zero if any partition reading fails. For fixed $M$ its expectation tends to that for the conditioned Poisson law. As $M\to\infty$ the latter tends to $3u\tanh u$, since the limiting process is simple with finite mean. The expected total bit count also tends to $3u\tanh u$ by (7). Hence the probability of a strict deficit tends to zero in this iterated limit. The probability that any partition difference has weight two or more vanishes in the same iterated limit by the finite-dimensional law and simplicity. Thus, up to vanishing probability, each arc contains no change or one change given by the observed difference. Replacing its time by the nearer partition endpoint has vanishing error for continuous test functions by tightness of the total count. This proves the claimed convergence including the initial sign.

## 6. The longer time scales

Fix $d=2$ or $3$ and $T J_d\to u$. There is a complementary arc of length $o(T)$ and much longer than $1/J_1$, for example of length near $\exp[(S_n+\tau)N]$. Omit this arc. By (4) and vacuum projection on the long complement of a single local test, the expected number of omitted weight-$d$ marks is $o(1)$. The whole-ring long-run estimate of §2 still applies. On the rest use disjoint cells of length $r_2$ separated by buffers of length $3r_1$ rounded to blocks, omitting the remaining partial cell. Omission of starts in the buffers or remainder also costs $o(1)$ in expected count. Events for retained starts may read up to $H+R$ into a buffer, which leaves ample separation.

Assign to each cell a bounded test equal to the product of $z_g^{N_g}$, with $0\le z_g\le1$ and $N_g$ its count of mark $g$ for $|g|=d$. Use $0^0=1$. The lifted slab is a center-invariant contraction, including all overlapping readings inside that cell in a single forward expectation. The trace for the product can be cut to the vacuum on the long omitted arc with error smaller than every fixed exponential in $N$. The denominator tends to one. Between cells the vector stays neutral, so every remaining buffer power can be replaced by the vacuum projection with the same quality of error by the gap to the eighth excitation. A telescoping norm estimate suffices since the number of cells is at most exponential in $N$. Thus the mean of the product differs by $o(1)$ from the product of the cell vacuum means.

For a single cell, the mean of the count of each charge under the vacuum is $(1+o(1))r_2J_d$ by (4). The expectation of the number of ordered pairs of distinct retained starts is $O(r_2^2 e^{-(2S_{n,d}-6\tau)N})+O(e^{-K_2N})=o(r_2 J_d)$ by (2) on the calibration ring and vacuum projection for the entire cell. Thus its generating function is
$$
            1+r_2J_d\sum_{|g|=d}(z_g-1)+o(r_2J_d)
$$
uniformly for the indicated $z_g$. This follows by using the affine formula on zero or one mark and bounding the absolute error by twice the number of ordered pairs otherwise. Choosing different $z_g$ on any fixed list of macroscopic arcs and omitting boundary cells proves the independent Poisson limits there by multiplication. These count laws and the bounded total means give convergence of the point measures, for instance by approximation of nonnegative continuous test functions by step functions.

The return constraint survives at the first time scale alone. The conclusion uses the separation of neutral excitations on the weak spatial box. It gives no size-uniform estimate on that separation in physical units in the infrared.

