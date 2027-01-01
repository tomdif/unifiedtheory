# A fully numerical one-box implication using only neutral purity

25 December 2026 AST · Proof for review · [Neutral projection](WILSON_NEUTRAL_PURITY.md) · [Matching twists](WILSON_MATCHING_TWISTS.md) · [Sparse amplification](WILSON_SPARSE_PURITY.md) · [Two-clock exterior powers](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md)

## 1. What is effective

Use the isotropic four-dimensional $SU(2)$ Wilson measure on periodic integer boxes at any one $b\ge0$. Put $L=2s$. On the spatial cube of side $L$ let $N(t)$ be the trace through $t$ time steps restricted to invariance under all three electric center flips. Use the **one** input
$$
          F=1-N(2s)/N(s)^2 .
$$
For any integer $n\ge12$ set
$$
                 m=2^n,\qquad K=512 n m .
$$
Then the following implication holds in lattice ticks:
$$
 \boxed{\quad
      L\ge 2^K,\quad F\le 2^{-K}
     \quad\Longrightarrow\quad
       \gamma^0(M)\ge\frac{m}{640s},\quad
       z_M^0(t)-1\le e^{-mt/(640s)}
       \quad\big(M\ge2\lceil 3s/2\rceil,\ t\ge M/2\big).
       \quad}                                                     \tag{1}
$$
Superscript zero denotes the neutral space. The normalization is by the largest ordinary transfer eigenvalue to the length of the clock. A missing second level has infinite gap. In fact either the ordinary trace $Z$ or the all-magnetic neutral trace $Z^*$ has the same conclusions. If the hypothesis holds on an interval of coefficients starting at zero with $s,n$ fixed, the ordinary trace succeeds throughout.

The first exponent $K=25\,165\,824$ is enormous. This makes the [earlier qualitative threshold](WILSON_NEUTRAL_PURITY.md#3-a-dichotomy-on-the-same-four-cube) explicit, with a rate as the threshold varies. The [matching-twist test](WILSON_MATCHING_TWISTS.md#1-finite-test-without-an-electric-vacuum-assumption) has much better numbers when an additional twist difference is available. No estimates of the required input at increasing Wilson coupling are assumed to have been proved.

Here is the stronger intermediate result on the **original** cube. Denote the normalized traces at time $L$ by $z,z^*$:
$$
              \min(z-1,z^*-1)\ \le\ 2^{11-5m/256}.                \tag{2}
$$
For instance $n=12$ gives $2^{-69}$. The proof of (2) has two ingredients. A grid estimate transfers a tiny second exterior trace to a rectangle of aspect 32. An inequality for four ordered weights and their tail then forces almost integral electric weights. We never use simultaneous holomorphic extension in the two lengths.

## 2. The two readings

Keep the last two periods equal to $L$. For $qL,rL$ integral define
$$
 A(q,r)=Z^x(qL,rL,L,L)\Lambda^{-qrL},\qquad
 H(q,r)=\tfrac12\big(A(q,r)^2-A(2q,r)\big).
$$
Here $x$ is the direction of $qL$, $Z^x$ the neutral projection in that direction and $\Lambda$ the ordinary top on the spatial cube of side $L$. We use [the twist identities and quarter weights](WILSON_NEUTRAL_PURITY.md#2-the-two-symmetric-traces). The temporal twists are three signs averaged to project to the neutral sector. Read across the $rL$ axis, one of those signs projects to invariance under one flip, and the other two give four spatial backgrounds with equal weight.

Write $\xi=N(s)/\Lambda^s-1$. Since every Perron-normalized term at time $s$ belongs to $[0,1]$, the purity is at most $1/(1+\xi)$, so $\xi\le2^{1-K}$. For $r\ge1$ on the grid, the $q$ reading is
$$
     A(q,r)=\sum_i c_i(r)^q,\qquad
     H(q,r)=\sum_{i<j}(c_i(r)c_j(r))^q,\qquad 0<c_i(r)\le1 .       \tag{3}
$$
For $q\ge1$ on the grid the $r$ reading is
$$
                   A(q,r)=\tfrac14\sum_i b_i(q)^r,\qquad
                   0<b_i(q)\le1 .                                \tag{4}
$$
The lists count multiplicities and omit zeros. The bound on each ordinary top follows by raising the ordinary spatial power sum from $L$ to the enlarged period, then sending its other clock to infinity. A magnetic top is at most the corresponding ordinary one by erasing twists before taking that limit. The same spatial power estimate gives
$$
      A(q,1/2)\le 9^q\quad(q\ge1),\qquad
      A(1/2,r)\le 9^r\quad(r\ge1),                                \tag{5}
$$
since $Z(s,L,L,L)\le 8 N(s)$. Twice reading (3) at $r=1$ gives
$$
     A(1,1)\le 1+\xi^2,\qquad H(1,1)\le \xi^2+\xi^4/2.
$$

For fixed $r\ge1$ on the grid, (3) defines a holomorphic function of $q$ on $\Re q>1/2$ with $|H(q,r)|\le 9^{2r}$. For fixed $q\ge1$ on the grid, the formula using (4) defines $H(q,r)$ on $\Re r>1/2$ bounded in modulus by $9^{2q}$. Both statements follow by (5). For the second one use the two summands **before** subtraction. Introduce
$$
          u=(r-1)/r,\quad h_q(u)=H(q,1/(1-u)).
$$
This is holomorphic for $|u|<1$, bounded by $9^{2q}$, and for real grid points $0\le u\le 1/4$ it satisfies
$$
         0\le h_q(u)\le h_1(u)^q\qquad(q\ge1\text{ on the grid})     \tag{6}
$$
by powering just the pair list in (3). In particular for $w=2^{-7K/8}$ and grid $0\le u\le w$,
$$
                    h_q(u)\le (2^8 w)^q .                          \tag{7}
$$
Indeed $h_1(0)\le 2^{3-2K}$ and Cauchy's coefficient bound gives $|h_1(u)-h_1(0)|\le81u/(1-u)$.

## 3. Extracting low coefficients on the actual grid

Set
$$
          T=4m,\qquad D=KT,\qquad J=D/16 .
$$
All are integers. We will estimate each coefficient through degree $m$ of $h_1$.

For $a=w$ or $1/4$ use the finite set $\mathcal G_a$ of $u=(r-1)/r\in[0,a]$ with $rL$ an integer. The grid begins at zero and is within $1/L$ of every point since $du/dr\le1$. For any polynomial $P$ of degree at most $D$,
$$
     \|P\|_{[0,a]}\le 2\max_{\mathcal G_a}|P|,\qquad
     |[u^j]P|\le 2(2D^2/a)^j\max_{\mathcal G_a}|P|.                 \tag{8}
$$
Indeed Markov's polynomial inequality on $[0,a]$ gives derivative norm at most $2D^2/a$ times the norm. For complex polynomials project onto the direction of the derivative at the point in question. We have $4D^2\le w L$ since $\log_2(8D^2)\le8n$ and $K/8\ge8n$. This proves the first estimate by a move to the grid. Iterate Markov and drop the factorial for the second.

For each $0\le j\le m$ choose a linear functional $B_j$ on the **large** grid $\mathcal G_{1/4}$ reproducing the coefficient on such polynomials, with norm at most
$$
                      2(8D^2)^m\le 2^{1+K/64}.
$$
This is just norm-preserving linear extension from the subspace of sampled polynomials in a finite-dimensional supremum norm. It is needed only for an estimate. For every real grid $1\le q\le2T$, truncate $h_q$ to degree $D$. Its remainder on $[0,1/4]$ is bounded by
$$
             9^{4T}\sum_{i>D}4^{-i}\le 2^{-3D/2}.                 \tag{9}
$$
Consequently
$$
             |B_j h_q-[u^j]h_q|\le 2^{-D}.                       \tag{10}
$$
Now for $T\le q\le 2T$ use the **small** grid $\mathcal G_w$ on this same polynomial. By (7)–(9) we have
$$
     |[u^j]h_q|\le 2(2D^2/w)^m
                          \big[(2^8 w)^T+2^{-3D/2}\big]
                       \le 2^{-9D/16}.                            \tag{11}
$$
For the last bound, the positive exponents cost at most $2+8nm+7D/32+8T$, against $7D/8$ from $w^T$. In particular $|B_j h_q|\le 2^{-D/2}$ throughout this part of the grid.

The use of two different grids is important. Extracting coefficients only on the short interval would leave a norm of order $w^{-m}$ in the other clock.

## 4. Returning to clock one

For a fixed $j$ apply $B_j$ to the grid data $H(q,r)$ using (3). This defines one function $f(q)$ on $\Re q>1/2$, holomorphic and bounded there by $2^{11+K/64}$ since $r\le4/3$. On the actual clock grid it equals $B_j h_q$.

Choose $J$ points $q_i$ by rounding $T+iT/J$ down to the clock grid, $0\le i<J$. They belong to $[T,2T]$ with separation at least $|i-k|T/(2J)$, since $L\ge2J/T$. Use the half-plane factors and interpolant
$$
     b_i(q)=\frac{q-q_i}{q+q_i-1},\qquad
     I(q)=\sum_i f(q_i)\prod_{k\ne i}\frac{b_k(q)}{b_k(q_i)} .
$$
These factors have modulus at most one, and $|b_k(q_i)|\ge|i-k|/(8J)$ for $k\ne i$. Hence by (11) and (10),
$$
  \|I\|_\infty
      \le 2^{-D/2}\frac{(16J)^{J-1}}{(J-1)!}
      \le 2^{-D/2+6J}=2^{-D/8}.                                  \tag{12}
$$
For instance $(J-1)!\ge((J-1)/e)^{J-1}$ and $J\ge4$ suffice. The bounded function $f-I$ vanishes at every $q_i$. Repeated Schwarz division by the factors preserves the supremum bound, by the disc Schwarz lemma after a half-plane automorphism. Thus
$$
 \begin{split}
 |f(1)|&\le 2^{-D/8}+2^{12+K/64}\prod_i(1-1/q_i)\\
       &\le 2^{-D/8}+2^{12+K/64}e^{-J/(2T)}
         \le 2^{-D/8}+2^{12-K/64}.
 \end{split}
$$
In the last line $J/(2T)=K/32$. Combining with (10) gives
$$
                 |[u^j]h_1|\le 2^{-K/128}\quad(0\le j\le m).
$$
The remaining coefficients are bounded by 81. At $u=31/32$ we conclude
$$
        \boxed{\displaystyle
        H(1,32)\le (m+1)2^{-K/128}+2592(31/32)^{m+1}
                        \le 2^{-5m/128}.}                          \tag{13}
$$
For example $(31/32)^{4096}<2^{-184}$, $m\ge4096$ is a multiple of 4096, and $K/128\ge48m$. Only the initial short trace on the original cube entered this estimate. In particular no small trace was assumed at an independently enlarged spatial length.

## 5. An inequality with four leading terms

Let $p(r)=A(1,r)$ and $c(r)=\max_i c_i(r)$. Use the lists on the two integer rectangles $r=16,32$. The leading exponent in (3) is the ordinary one, because the ordinary positive Perron vector is neutral. The ordinary spatial power estimate, followed by the long-clock limit, gives $c(32)\le c(16)^2$. The list $b_i=b_i(1)$ in (4) contains the ordinary vacuum with value one. Thus $p(32)\ge1/4$. By (3),
$$
   p(32)-c(32)\le\frac{2H(1,32)}{p(32)},\qquad
                p(32)-p(16)^2\le8H(1,32).                         \tag{14}
$$
Indeed $A(2,32)\le c(32)p(32)$ and $c(16)\le p(16)$.

Order the $b_i$ decreasingly and append zeros if necessary. Set
$$
   e=4\xi^2,\qquad y_i=b_i^{16},\qquad
   d=\sum_{i=1}^4(1-y_i),\qquad R=\sum_{i>4}y_i.
$$
Here $b_1=1$, $\sum b_i\le4+e$, $e<1/250$, and $b_5\le (3+e)/4\le751/1000$. The whole tail satisfies
$$
 \sum_{i>4}b_i\le d+e,\qquad
 R\le (751/1000)^{14}(d+e)^2\le (d+e)^2/50.                        \tag{15}
$$
The first estimate uses $b_i\ge y_i$. The second sums squares on the tail after removing fourteen powers. On the first four terms Cauchy on the three nonzero possible defects gives
$$
   \sum_{i\le4} y_i^2-\tfrac14\left(\sum_{i\le4}y_i\right)^2
              =\sum_{i\le4}(1-y_i)^2-d^2/4\ \ge\ d^2/12 .
$$
Adding the tail costs at most $2R+R^2/4\le3R$, since $R\le 3+e<4$. Consequently
$$
  \frac{d^2}{64}-e^2
      \le\frac{d^2}{12}-\frac{3}{50}(d+e)^2
      \le 4[p(32)-p(16)^2]\le32H(1,32).                           \tag{16}
$$
Use $(d+e)^2\le 9d^2/8+9e^2$ in the first inequality. This step prevents a large number of small levels from spoiling the conclusion even in the absence of a gap between the first four terms. It yields
$$
                    d+e\le 64\cdot 2^{-5m/256} .                   \tag{17}
$$
Indeed $d\le 46\sqrt{H(1,32)}+8e$ and $e\le 2^{4-2K}$.

## 6. Returning to the original Wilson cube

Write $p_a$ for the ordinary electric-sector weights on the four-cube in Perron units, using the $r$ axis as time. Thus $1\le p_0\le1+\xi^2$. For any nonzero character $a$ with a zero bit, symmetry puts $a$ in the list (4) at $q=1$ with that bit the $x$ bit. These are entries in the **unweighted** list before multiplication by $1/4$. If one of its terms occurs among the first four then $p_a\ge1-d$. Otherwise $p_a\le d+e$. Ties can be resolved arbitrarily with the labels retained.

* If some such $p_a\ge1-d$, Fourier inversion gives $\sum_{\alpha:\alpha\cdot a=1}Z_{0,\alpha}/\Lambda^L=4(p_0-p_a)\le4(d+e)$. Every term is positive and at least one is a single twist. Symmetry on this four-cube and erasure at the other two axes bound **every** nonempty twist by $4(d+e)$ in these units. In $Z^*=\tfrac18\sum_F Z_F$ keep the eight temporal twists as the neutral partition and bound the other 56. Thus $z^*-1\le29(d+e)$.
* Otherwise all single and double electric weights are at most $d+e$. With $u,v,w'$ the per-sector weights of characters with one, two and three bits, the single and double temporal twists have weights $p_0+u-v-w'$ and $p_0-u-v+w'$. The double cannot exceed the single by erasing a leaf of the twist graph. Therefore $w'\le u$ and $z-1\le8(d+e)$.

By (17) this proves (2). For a connected interval of coefficients the two alternatives in (2) are closed and disjoint by the [single-twist lower bound](WILSON_NEUTRAL_PURITY.md#4-amplification-and-continuity-from-zero-coupling), and only the ordinary trace succeeds at zero.

Finally use the successful symmetric choice on the spatial cube of side $L$. Its normalized trace at time $s$ is at most $64(1+\xi)\le128$. Interpolate its excited sum to $t_*=\lceil 3s/2\rceil$ and enlarge each spatial side from $2s$ to $2t_*$. As in [the neutral amplification](WILSON_NEUTRAL_PURITY.md#4-amplification-and-continuity-from-zero-coupling) the log trace costs a factor at most seven for each enlargement. On this new cube the log inverse purity obeys
$$
       R_{t_*,2t_*}\le 2\cdot7^3\sqrt{128\cdot 2^{11-5m/256}}
                 \le e^{-m/300}.
$$
The last comparison follows at $m=4096$ and the left side decreases faster. Use $x=m/300\ge11$ in [the integer sparse estimate](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides). Then $(x-3.01)/t_*\ge m/(640s)$ since $t_*/s\le1.501$. The neutral space is retained in either trace. This proves (1).

## 7. Checks and scope

The [arithmetic verifier](scripts/wilson_effective_neutral.py) checks the exponent budgets, rounded cardinal factors, a toy pair trace and all 112,540 partitions of three residual units in sixteenths with summands at most one. The latter check tests (15)–(16) including degenerate leading weights at $e=0$. Only exponents are needed for the largest grids. The [stored record](data/wilson_effective_neutral.json) can be checked with

    python3 -B scripts/wilson_effective_neutral.py --check

The [Lean module](UnifiedTheory/Audit/WilsonEffectiveNeutral.lean) checks 19 deductions, including a finite tail-sum inequality, the four-term variance and the two electric alternatives. Its [axiom audit](scripts/CheckWilsonEffectiveNeutral.lean) gives only propext, Classical.choice and Quot.sound under Lean 4.28.0. The analytic interpolation, Wilson transfer representations and infinite-size iteration are separate arguments.

As a scale-dependent version of (1), put $Y=\min(\log_2 L,-\log_2 F)$ with $-\log_2 0=+\infty$. Take the largest admissible $n$ if $Y\ge 25\,165\,824$. Since $Y<1024(n+1)m$, the rate is at least $Y/[655360\,s(1+\log_2 Y)]$. Like the fixed choice, this gives no unconditional lower bound at a refining sequence of couplings.
