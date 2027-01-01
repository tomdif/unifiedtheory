# A sublinear log partition ratio at logarithmic time suffices

26 December 2026 · Proof for review · [Two-clock estimate](WILSON_TWO_CLOCK_LOCAL.md) · [Spatial isolation](WILSON_MOMENTUM_PARALLELOGRAM.md#3-an-isolated-mark) · [Product matrices](WILSON_PRODUCT_RANK.md#3-a-positive-matrix-in-each-thermal-column)

## 1. Result

Use the ordinary periodic $SU(2)$ Wilson law of the first link. Write
$$
      B(u)=\log\frac{Z(u;P^3)^2}{Z(2u;P^3)},\qquad T=MP,\qquad
      1\le M\le P^a .
$$
The local readings are on time length $T$, which includes ordinary four-cubes at $M=1$. Times are physical, $P,M,D$ integers, $s=PD\in4\mathbb N$ and $uD$ even. Take the mesh limit before $P\to\infty$. As in the first link, the only transfer input beyond the axial argument below is the diagonal proof of the first cone for recovering all positive energies.

Fix $\alpha>0$, $u\sim\alpha\log P$ and $0<\delta\le1$. A sufficient condition for a local gap is
$$
         \limsup_{\rm ordered}
           \frac{\log(1+B(u))}{\log P}\le1-\delta.                  \tag{1}
$$
Then every positive energy seen by a bounded local reflected reading in such a limit satisfies
$$
 \boxed{\displaystyle                       E\ge 3\delta/\alpha.}   \tag{2}
$$
For example $\log[Z(u)^2/Z(2u)]=O(P^{1/2})$ would suffice for $3/(2\alpha)$. This weakens the polynomial bound on the ratio in the first link. No fixed-size reference pressure estimate is needed. The Wilson estimate (1) remains open in the physical scaling regime.

The key to (1) is to let the number of factors in a product increase with the box while keeping just **two differences per coordinate on each factor**. The locations of all the factors will lie on the same sparse grid. Simultaneous imaginary motions in a given axis cost a single Hölder estimate for the entire grid.

## 2. The finite estimate

Fix a real $|F|\le1$ in a positive-time box of physical support radius at most $w$, and put
$$
                G=\prod_{a=1}^3 ((1-U_a^2)/2)^2 F .
$$
Let $c_G(t)$ be its reflected pairing at delay $t=u/2$, normalized on the box of time $T$. For $0<u\le P/4$, all sufficiently large $P$, all $D\ge1$ as above and every even integer $2\le n\le c_w P$, we claim
$$
     c_G(t)\le C_w
       (n/P)^{3/2-3u/(T-u)}
          \exp\!\left(\frac{(1+C_w M/D) B(u)}{n}\right).            \tag{3}
$$
The constants are independent of $n,P,D,M$ and the coupling.

Choose a fixed integer $H>100(w+10)$, the largest even $m\le P/H$, and $\ell=\lfloor s/m\rfloor$ ticks. Then $HD\le\ell\le 2HD$ for large $P$ and $0\le j=s-m\ell<m$. Use the same grid in each spatial coordinate, taking centers at the middle tick (rounded down) of a set of $Q=\lfloor m/4\rfloor$ consecutive cells of length $\ell$ in the middle of the grid. The remaining cells and the final $j$ ticks lie outside this set. In particular $Q\asymp_w P$. All supports of the translated marks fit strictly inside their cells. We take $n\le Q$, guaranteed by reducing $c_w$.

Use all $N=Q^{3n}$ ordered tuples of $n$ centers in this grid, including repetitions. Denote by $K(r)$ the positive mean matrix of [the two-clock estimate §2](WILSON_TWO_CLOCK_LOCAL.md#2-an-ordinary-finite-inequality) for the products of $n$ copies of $G$ at delay $r$. The Jensen estimate there still gives
$$
                         N c_G(t)^n\le\operatorname{tr}K(t).
$$
We prove
$$
       \operatorname{tr}\big(K(0)^2\big)
                  \le N(C n)^{3n}\exp(C_w M B(u)/D).                \tag{4}
$$

## 3. Simultaneous isolation

Consider an entry of $K(0)$, represented by $2n$ marks in the original Wilson integral. In **one** spatial coordinate let $q_i\in\{1,\ldots,Q\}$ be their cell labels and
$$
                    r_i=\min_{h\ne i}|q_i-q_h|.
$$
There is no wrap in this range. Select all indices $I$ with $r_i\ge8$. Remove the two differences in that coordinate from each selected mark, retaining all other differences. Translate the resulting selected marks independently by complex numbers $z_i$ of ticks, initially on the grid, then by spectral powers in the gaps. Use the product of strips
$$
           |\Re z_i|\le b_i,\qquad b_i=\ell\lfloor r_i/4\rfloor.
$$
All selected marks have real trajectories disjoint from the other marked cells after allowing all other selected motions. For a pair with center separation $r\ell$ the sum of the two radii is at most $r\ell/2$, and the supports fit with room. The marks stay inside the grid even at the endpoints of their motions. Thus the cyclic order of the selected insertions and the intervening groups is fixed. The free gaps adjacent to moving marks stay strictly positive. The normalized trace is bounded holomorphic in the interior, continuous on the closed product of strips at each regulator. To see boundedness for applying the strip principle, the imaginary powers are contractions and there is free positive trace-class time on each such gap. At fixed grid this gives a finite bound independent of the imaginary parts. With $I$ empty use the ordinary bound one.

At a distinguished boundary where **every** $\Re z_i$ is $+b_i$ or $-b_i$, each real motion ends at another exact grid center. All other centers are unchanged. The selected cells remain separate. Put the imaginary powers at the two edges of each selected cell by commutation through free gaps. At a common edge the two powers combine to a contraction. The imaginary factors do not cross any marked insertion. Every remaining cell operator $J$ has kernel dominated in modulus by the ordinary transfer to the power $\ell$, irrespective of how many marks share that cell. As $m$ is even, taking the alternating cycle gives $\|J\|_m^m\le z_x(P-j/D)$ in the Perron units of this spatial transfer. The remainder is unmarked. Trace Hölder gives just
$$
 \frac{z_x(P-j/D)}{z_x(P)}
     \le\exp\left(\frac{2j}{s}[\log z_x(P/2)-\log z_x(P)]\right)
     \le\exp(C_w M B(u)/D) .                                       \tag{5}
$$
Here the bracket is at most $M B(u)$ by the axis comparison in the first link. By iterating the ordinary strip maximum principle, the same bound holds throughout the product. Notice that (5) is paid **once**, even for $2n$ moving marks.

Now apply the two differences of step $2D$ ticks in every selected variable. At each point of $[0,4D]$ take a Cauchy circle of radius $b_i/2$. The integral formula for the mixed difference, with the normalization $1/4$ in each variable, gives a factor at most $8D^2/b_i^2$ for each. Thus for one coordinate,
$$
         |K(0)_{\mathbf x\mathbf y}|
            \le C^{2n} \exp(C_w M B(u)/D)
                         \prod_{i=1}^{2n}(1+r_i)^{-2}.              \tag{6}
$$
The constant covers the unselected $r_i<8$. Repeat the bound separately in all three coordinates, multiply and take the power $2/3$. This bounds the squared modulus with exponent $4/3$ per distance, now for **all three** sets of cell labels. No simultaneous analyticity in different spatial directions is used.

## 4. Summing the entries

In one coordinate,
$$
 \sum_{q_1,\ldots,q_{2n}=1}^Q
               \prod_i (1+r_i)^{-4/3}\le (C n Q)^n\qquad(n\le Q).
                                                                    \tag{7}
$$
In fact draw an arrow from each index to one closest other index with a fixed tie rule. In every component delete one arrow of the unique directed cycle. This gives a forest directed towards $c\le n$ roots, since no component can be a singleton. Dropping the deleted factors only increases the summand. For $c$ roots there are at most $\binom{2n}{c}(2n)^{2n-c}$ choices of roots and parents, an overcount allowed here. For each actual rooted forest sum out the leaves, at cost at most $A=\sum_{k\in\mathbb Z}(1+|k|)^{-4/3}$ per edge. The roots cost $Q^c$. Since $n^{2n-c}Q^c\le n^n Q^n$ for $c\le n\le Q$, summation over $c$ gives (7). The bound allows any number of coincidences.

Using (7) three times on the squared bound following (6) gives (4). For the final Cauchy estimate use
$$
             e=\frac{3n\log(P/n)}{T-u}.
$$
The thermal probability of $E_j>e$ is at most $\exp(B(u))(n/P)^{3n}$. The second moment bound on each diagonal is one as before. Both copies fit because all factors of the product occupy the **same** bounded slab, with no dependence on $n$ in its temporal width. For the remaining $j$, use the weighted Cauchy estimate of the first link to get
$$
 \begin{aligned}
 c_G(t)^n
  &\le e^{B(u)/2}(n/P)^{3n/2}
       +N^{-1}\sqrt{\operatorname{tr}\big(K(0)^2\big)}
                         \exp(B(u)+ue)\\
  &\le C_w^n (n/P)^{3n/2}
                        \exp((1+C_w M/D)B(u)+ue).
 \end{aligned}
$$
This is (3).

## 5. Optimization and recovery of the local measure

When $(1+M/D)(1+B(u))=o(P)$ choose the least even $n\ge2$ above or equal to $(1+M/D)(1+B(u))$. The exponential in (3) is bounded uniformly. For $u=O(\log P)$ the exponent correction to $3/2$ costs at most $\exp(O((\log P)^2/P))$. In particular
$$
       c_G(u/2)\le C_w
                 \left(\frac{(1+M/D)(1+B(u))}{P}\right)^{3/2}      \tag{8}
$$
for large $P$. For larger values of the right hand side use $c_G\le1$, so with an enlarged constant this holds on the full range. The estimate is at the original cutoff. It yields, for example, the necessary lower bound
$$
             1+B(u)\ \ge\
               c_w P(1+M/D)^{-1}\, c_G(u/2)^{2/3}.                 \tag{9}
$$

For every $v<3\delta/\alpha$, the finite zero-delay measure of $G$ at signed differences $E\le v$ is at most $e^{uv/2}c_G(u/2)$. The ordered upper limit of its log divided by $\log P$ is at most $(\alpha v-3\delta)/2<0$ under (1). In the first link's [diagonal estimate (8)](WILSON_TWO_CLOCK_LOCAL.md#3-why-the-two-clock-hypothesis-supplies-the-needed-diagonal-bounds) only a polynomial estimate on the **log** of the continuation bound was used. This still holds since the cost is at most $4M B(u)$. Thus the first cone, the common invariant projection and the absence of positive-energy measure on each $p_a\in\pi\mathbb Z$ follow as there. Remove the multiplier $\prod_a|\sin p_a|^4$ to prove (2). The spectral boundary argument again upgrades (2) to the corresponding mass bound on positive support. This implication concerns the ordered periodic local limits. It does not assert that the full finite-box transfer avoids small energies.

In contraposition, if these limits see arbitrarily small positive energies then for each $\alpha>0$ the log ratio $B(\alpha\log P)$ must be at least $P^{1-o(1)}$ along the extraction, with the indicated tick rounding. In fact a fixed positive signal below $m$ gives the lower exponent $1-\alpha m/3$ whenever positive. This follows on every further subsequence by applying the sufficient condition there.

## 6. Scope of finite checks

The [integer and rational checks](scripts/wilson_product_rank.py) and [saved record](data/wilson_product_rank.json) cover 17,682 multisets of coordinate labels with their exact ordered multiplicities, 31,401 simultaneous endpoint arrangements, 400 late-time placements for the earlier diagonal variant and 15 stationary sign models. In the models they include Walsh-basis Gram matrices, even-power Jensen, 1,917 two-copy splittings, 72 energy cuts and the cyclic-character heat comparison. The [Lean deductions](UnifiedTheory/Audit/WilsonProductRank.lean) and [axiom list commands](scripts/CheckWilsonProductRank.lean) cover finite scalar portions of the product and trace arguments. The models test the algebra and combinatorics. Neither the analytic estimates nor any asymptotic upper bound on the Wilson ratio is verified by those checks.
