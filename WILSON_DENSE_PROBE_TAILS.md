# A shorter stopping time and a covariance tail for Wilson probes

30 December 2026 (New York) · Proof for review · [Original experiment](WILSON_BINARY_POSTERIOR.md) · [Sparse probes](WILSON_RARE_PROBES.md) · [Band test](WILSON_NOISY_BANDS.md) · [Lean](UnifiedTheory/Audit/WilsonProbeTails.lean) · [Checks](scripts/check_wilson_probe_tails.py)

**Further reduction of the terminal density.** The [paired midpoint proof](WILSON_PAIRED_PROBE_DECAY.md) gives conditional spatial decay already from $K\sqrt{b\log b}$ at large $b$. Its spatial decay length grows with $b$ at that endpoint, so the application widens the cut spacing. The estimates below retain their original constants.

## 1. Two bounds at high density

Use the periodic four-dimensional isotropic $SU(2)$ Wilson integral with $r\ge 4$ sites on each side, $\exp(b\operatorname{Re}U_f)$ on each positive face, $b>0$. Use the same field $Y$ throughout $j$ trials. Each independently chooses a uniform one of $d=16r^4$ real quaternion coordinates and reports a sign of conditional mean $Y_a/2$ for that coordinate. Let $L$ include all indices and answers, $t=j/d>0$, and $\Sigma=\operatorname{Cov}(Y,Y\mid L)$. One may include any fixed list of revealed true links in $L$ and average over their values as well. Write $U_\theta$ for the average over the largest probability mass $\theta$, splitting ties.

For sets of links $A,C$ with minimum periodic maximum distance $D\ge1$ between starting sites, let $\Delta(A,C)$ be the expected total variation between their joint conditional law given $L$ and the product of their conditional marginals. I obtain
$$
 \boxed{\displaystyle
   t\ge 2^{16}b\quad\Longrightarrow\quad
    \Delta(A,C)\le 2|A|\left(\frac{128000 b}{3t}\right)^D
                         \le 2|A|(125/192)^D .}                     \tag{1}
$$
For the operators themselves I obtain
$$
 \boxed{\displaystyle
    t\ge 2^{19}b\quad\Longrightarrow\quad
    U_\theta(\|\Sigma\|_{\rm op})\le
             \frac{2048}{t}\log\!\frac{128r^4}{\theta},
                      \qquad 0<\theta\le1 .}                        \tag{2}
$$
The smaller orbit matrix in the [variance proof](WILSON_NOISY_BANDS.md#2-an-exact-variance-calculation-for-one-trial) satisfies (2) too. Neither bound requires a chart estimate or a continuum assumption. The key point in (2) is that a direction chosen **after** seeing the data can be charged to the sum of squared link differences in a single connected component. A bound on the diameter alone would lose powers of the logarithm.

## 2. A joint exponential moment

Draw $Y,Y'$ independently given $L$. For a fixed set $E$ of $n$ links put $D_e=|Y_e-Y'_e|$ in the Euclidean chord norm and $W_E=\sum_{e\in E}D_e^2$. Then
$$
 \boxed{\displaystyle
    \mathbb E\exp(u t W_E)\le(1-128u/3)^{-8n},
                           \qquad 0\le u<3/128 .}                   \tag{3}
$$
For a coordinate $a$ take twice its average reported sign clipped to $[-1,1]$, with zero for an empty record, and call the result $\widehat Y_a$. Put $R_a=(Y_a-\widehat Y_a)^2$. At any distinct prescribed coordinates and thresholds $0\le x_a\le4$, conditional independence given the field and the index list and the [bounded sign estimate](WILSON_BINARY_POSTERIOR.md#2-joint-control-of-large-errors) give
$$
 \Pr(R_a>x_a\text{ for all }a)
      \le 2^k\left(1-\frac1d\sum_a(1-e^{-x_a/8})\right)^j
      \le 2^k\exp\left(-\frac{3t}{32}\sum_a x_a\right)
$$
for $k$ prescribed coordinates. Indeed the conditional bound with $n_a$ visits is $2e^{-n_ax_a/8}$, including zero visits. Average the product over the multinomial counts. Use $1-e^{-x/8}\ge x/8-(x/8)^2/2\ge3x/32$. A single copy with the data has the original law even when true links are also revealed.

Expand the product of $e^{h t R_a}=1+\int_0^4 ht e^{ht x}\mathbf1_{R_a>x}\,dx$ over the $4n$ coordinates, apply the joint bound to each subset and extend each upper integral to infinity. For $0\le h<3/32$ this gives
$$
        \mathbb E e^{ht\sum R_a}
          \le (1+2h/(3/32-h))^{4n}
          \le (1-32h/3)^{-8n}.
$$
The scalar inequality is $(1+x)/(1-x)\le(1-x)^{-2}$ at $x=32h/3$. Now $W_E\le2\sum(R_a+R'_a)$ using the common estimates. Cauchy–Schwarz and $h=4u$ prove (3). No independence across the two errors was used.

## 3. Present faces and paths

Use the [two-copy indicator construction](WILSON_BINARY_POSTERIOR.md#3-the-two-copy-cancellation) on **every** face. Given both copies, the indicators are independent. For the face log sum $H_f$ and its minimum $h_f$ under all link exchanges, join the four links with probability
$$
        p_f=1-\exp(h_f-H_f)
                \le H_f-h_f\le b\sum_{e\in f}D_e^2 .                 \tag{4}
$$
To see the last bound, compare the pair to an exchange on a subset $I$ of this face. Write $J$ for the other slots and $F$ for the real part of the ordered product. The difference divided by $b$ is a mixed difference of $F$ in the two groups of arguments. Telescope one group and then the other. Each term has two link differences in its original order and the other slots are unit quaternions. Inversion on the group is conjugation, a real linear isometry. This bounds the absolute value by
$$
  \Big(\sum_{e\in I}D_e\Big)\Big(\sum_{e\in J}D_e\Big)
       \le \frac{\sqrt{|I||J|}}2\sum_{e\in f}D_e^2
       \le \sum_{e\in f}D_e^2 .
$$
For any fixed family of $m\ge1$ distinct faces with union $E$ in which each link is used at most $s$ times, their conditional joint presence probability is at most $(s b W_E/m)^m$ by (4) and the arithmetic-geometric mean inequality. For $u\ge0$, $v>0$, $u+v<3/128$ it follows that
$$
   \mathbb E\!\left[e^{ut W_E}\mathbf1_{\rm all\ present}\right]
     \le \left(\frac{s b}{e v t}\right)^m
                          (1-128(u+v)/3)^{-8|E|} .                \tag{5}
$$
Use $x^m\le(m/(e v))^m e^{vx}$ at $x=tW_E$ before applying (3).

A shortest chain of present faces from one link to a link at distance at least $D$ has $m\ge D$ faces. Each step changes the starting site by at most one in maximum distance. Nonconsecutive faces in a shortest chain share no link. Thus $s\le2$ and $|E|\le3m+1$. There are at most $6\cdot20^{m-1}$ such lists from a given link, since each of four links has five other faces. Take $u=0$, $v=3/3200$ in (5). Since $(25/24)^{24}\le e$ and $(25/24)^8<2$, the sum for length $m$ is at most
$$
             \frac{6}{20}\,2\left(\frac{128000 b}{3t}\right)^m .
$$
At $t\ge65536 b$ the ratio is at most $125/192$ and the geometric prefactor is at most two. Swapping every component meeting $A$ when none of them meets $C$ gives (1), by the [density-preserving coupling](WILSON_BINARY_POSTERIOR.md#4-from-the-graph-to-the-conditional-law). This argument uses a shortest chain only for a necessary event. It sums the unconditional probabilities of all the candidate lists.

## 4. Components with a large sum of squared differences

For a root link $e$ let $K(e)$ be its component, including $e$ if isolated. Count the connected sets of $m$ faces attached to this root, with adjacency by shared link. There are at most
$$
          \binom{20m+6}{m}\le e^{3/10}(20e)^m
$$
for $m\ge1$. Explore in fixed order from the six choices at the root. For every accepted face append at most twenty neighboring slots. Record zeros at rejected or repeated slots and pad with zeros to $20m+6$. The accepted list reconstructs the set. The binomial bound follows from $(e(20m+6)/m)^m$. This overcount works with periodic identifications.

For a nonempty component take all its present faces, now with $s\le6$ and still $|E|\le3m+1$. Drop any absence requirements after fixing that set. Take $u=1/4096$, $v=1/1024$ in (5). The sum at length $m$ is bounded by
$$
       e^{3/10}(96/91)^8
         \left[122880(96/91)^{24} b/t\right]^m .
$$
The prefactor is less than four. For $t\ge524288 b$ the ratio is less than $17/20$. The isolated term costs less than two by (3) at $n=1$. Consequently
$$
        \mathbb E e^{tW_{K(e)}/4096}\le 32,\qquad
        \mathbb E e^{t\max_K W_K/4096}\le128r^4 ,                  \tag{6}
$$
where the maximum is over components in the augmented pair. The last inequality sums over $4r^4$ roots.

For any real unit vector $a$ measurable in $L$, write $a_e$ for its four entries at a link and $Z_K=\sum_{e\in K}a_e\cdot(Y_e-Y'_e)$. The indicator law is invariant under exchanging the two copies on each whole component separately. Indeed the absent weight is invariant under all exchanges, each present face is either exchanged whole or untouched, and all one-link weights have invariant products. Components can be indexed by their least link. Every cross term between different components vanishes given $L$ after integration, since swapping one negates just one factor. Thus
$$
 \begin{aligned}
       2a^t\Sigma a
          &=\mathbb E\!\left[\sum_K Z_K^2\mid L\right]\\
          &\le\mathbb E\!\left[\sum_K W_K\sum_{e\in K}|a_e|^2\mid L\right]
           \le\mathbb E[\max_K W_K\mid L].
 \end{aligned}
$$
One may take the supremum by a countable dense set of deterministic directions. Jensen and (6) give $\mathbb E\exp(t\|\Sigma\|_{\rm op}/2048)\le128r^4$. Apply Jensen again with any probability weight bounded by $1/\theta$. Taking the largest such average proves (2).

## 5. Use in the variance argument

For $m\ge\lceil 2^{19}b d\rceil$ and $n>m$, (2) gives
$$
 \frac1d\sum_{j=m}^{n-1} U_\theta(\|\Sigma_j\|_{\rm op})
      \le 2048\log(128r^4/\theta)
                      \left(\frac1m+\log(n/m)\right).
$$
This is a logarithmic upper bound on any fixed ratio of these endpoints at $\theta=r^{-a}$. Its constant is too large for the target coefficient over the full interval. In the [bare mass test](WILSON_NOISY_BANDS.md#5-two-routes-back-to-the-physical-test) one can instead **stop the experiment** at
$$
                   M_*=\lceil 2^{16}b d\rceil .
$$
With $k$ spatial cuts as there, the total number of observed spatial links is $3kr^3$. Successively splitting off a cut by (1) gives terminal product TV at most $6kr^3(125/192)^{\lfloor r/k\rfloor}$. For $k\le r/(512\log r)$ this is at most $r^{-200}$ eventually, since $512\log(192/125)>219$. This suffices for the same fixed-$P$ application of the variance bound. At $b=0$ the original law already has independent links, and the empty record suffices for this product comparison.

This change shortens the bare test. It gives no shorter stopping time for an unspecified sampled action and establishes no upper bound below the stated densities. The [sparse proof](WILSON_RARE_PROBES.md#6-the-remaining-interval) gives the resulting interval still to be controlled.
