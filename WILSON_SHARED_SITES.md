# Shared sites in the Wilson path expansion

24 December 2026 AST · Proof for review · [Verifier](scripts/wilson_shared_sites.py) · [Integer recurrence](scripts/wilson_visit_bound.cpp) · [Enclosures](data/wilson_shared_sites.json) · [Transfer application](WILSON_SHARED_TRANSFER.md)

## 1. The quantity to bound

On the spatial $5^3$ torus of the isotropic four-dimensional $SU(2)$ Wilson model, a collection of closed paths supplies a positive bound for the integrated mass of the transfer features. The previous [visit estimate](WILSON_VISIT_BOUND.md#2-positive-loop-weights) charged repetitions within each path. Here we keep the cost of a vertex shared by different paths, even when none of the incident edges are shared. Knowing just the number of previously occupied vertices is enough to propagate a bound.

Take $B=0.835$, $c_j(t)=I_{j+1}(t)/I_1(t)$ with continuous extension at zero, $u=c_1(B)$. Use
$$
 \rho=17/25,\qquad c=0.278199\ge c_2(4B),\qquad Q=1.1359,\qquad
 0.202938131<u<0.202938132 .
$$
Use the [Haar projection, strand pairing and orientation factors](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#2-vertex-integrals-and-a-positive-bound) and the repeated-edge accounting in the visit estimate. In particular $q=1.009$ still passes the 256 interval checks for a double edge, $2q^2/3<\rho$, and $B/(4u)<1.02q$. Edges of degree at least three use the same extra vertex allowance as before. The [plaquette tilt calculation](WILSON_ENTROPY_EXTENSION.md#2-a-smaller-bound-for-the-plaquette-second-moment) checks $Q$. All these inequalities are recomputed. The raw series in $5u$ would diverge here. We use only a finite initial segment and the geometric tail in $5u\rho<1$.

A word is a cyclically nonreversing closed walk on the spatial graph. Sum rooted directed words of length $n$ with divisor $2n$, and ordered lists of $k$ words with divisor $k!$. The winding bit vector is the sum modulo two of the directions of all traversals, since the period is five. Winding adds by XOR. Write $m$ for the excess of the length over the number $d$ of distinct vertices, so $d=n-m$. Write $H$ for the number of distinct vertices in this word also visited by **later** words in the chosen order. The charge available at this word is
$$
                         u^n\rho^{m+H}.
$$
To see the sharing count, at a vertex appearing $j$ times in the word the exponent of $2/3$ available is $j$ if there is a later word there and $j-1$ otherwise. The strand factors $q$ fit these same exponents after replacing $2/3$ by $\rho$, as in the visit proof. This part of the charge is independent of which order was selected after multiplication over all words.

## 2. A single weight valid for all choices of marks

Let $F_p=1+3c^p$, $0\le p\le3$. An edge is private at this step if it occurs once in this word and in no later word. With $p$ pairwise noncofacial private edges, conditioning on all other links gives a squared trace integral at most $F_p$. This uses independence of their conditional measures, the adjoint character in $\chi_1^2=1+\chi_2$, and absence of those edges from the remaining words. If $p=0$ the value is four. For an elementary square with all its edges private use $Q$.

For $n\le12$ classify all edges occurring exactly once **within** the word. Let $k$ be the largest number of them in a pairwise noncofacial set, capped at three. Write $-2$ for class two with exactly two single-use edges. For $13\le n\le180$ use the lower classification obtained by applying the following table to $n-2m$.

| Lower bound on number of edges | Guaranteed independent size |
|---|---:|
| $\ge9$ | 3 |
| $5$ to $8$ | 2 |
| $1$ to $4$ | 1 |
| $\le0$ | 0 |

These are the [five- and nine-edge lemmas](WILSON_VISIT_BOUND.md#2-positive-loop-weights). The code checks the finite common-face graph. Each traversal of a multiply used edge starts at a vertex with at least two visits, by nonreversal. The total number of visits based at such vertices is at most $2m$.

Use the following rule when $H=h$. It gives a lower bound $p(h)$ on the number of available independent private edges.

1. Among the chosen independent edges we can lose at most $(h-1)_+$, up to the cap of three. An edge needs two shared endpoints, and three vertices cannot span a triangle. For $k=-2$ start with two.
2. At least $n-2m-h$ private edges survive. In fact discard every visit at a multiply visited vertex. Each of the remaining outgoing edges occurs once, and no more than $h$ of their starting vertices are shared. For the short class two there were at least three single-use edges, or two for $-2$. At $h=0,1,2,3$ increase the surviving count if necessary to that lower bound less $0,0,1,2$, respectively.
3. Take the larger of the first bound and the independent size given by applying the table to the second bound.

Put $g(h)=\rho^h F_{p(h)}$ with $Q$ in place of $F_{p(h)}$ on squares at $h=0,1$. Use $T(h)=\max_{h\le j\le d}g(j)$ for $h>0$. Set $T(0)$ to $Q$ for squares and otherwise to the following upper bounds.

| $k$ | 0 | 1 | $-2$ | 2 | 3 |
|---|---:|---:|---:|---:|---:|
| $T(0)$ | 4 | $\max(F_1,4\rho^2)$ | $\max(F_2,4\rho^3)$ | $F_2$ | $F_3$ |

The verifier checks $T(0)\ge \max_j g(j)$ for every case used. A word through length 180 now has weight $u^n\rho^m T(H)$. Use the **minimum of the products over orders** on every collection of such words. Every order bounds the same nonnegative integrated term in the strand estimate, so one may minimize before summing. On pairwise vertex-disjoint words all orders give the displayed product at $H=0$. The weight is invariant under spatial isometries of the torus.

For $n>180$ use $4u^n\rho^{n-125}$, placing these words first for purposes of the integration. The other weights ignore their sites. Finally delete the empty collection and deduct $4u^6$ from the mass of each **lone** elementary square when forming the centered bound. This is the same fixed positive comparison for every support indicator. The centering and normalization on $0\le b\le B$ use the [monotonicity test](WILSON_MARKED_PAIRS.md#2-a-fixed-positive-comparison-at-the-endpoint).

## 3. The average cost of one more word

Expose the ordered list from last to first. If the exposed set has $v$ vertices, the mean of $H$ over translations of the next word equals $dv/125$. Indeed every pair of sites, one from each set, coincides for exactly one translation. No randomness of the geometry is assumed.

For each word find a lower bound $\beta$ on
$$
 \min_{1\le j\le\min(d,v)} \frac{T(0)-T(j)}{jT(0)} .
$$
For $v=0$ take the discount factor to be one. Uniform translations give
$$
  \mathbb E_{\rm tr}\,T(H)/T(0)\le 1-\beta dv/125 .
$$
Round $\beta$ down and the right side up on a $10^{-9}$ grid. Take the maximum of the right sides over all larger $v$ including the current one. Denote the resulting nonincreasing upper bound by $p(v)$. After insertion the occupied set has at least $\max(v,d)$ vertices. A nonnegative, nonincreasing bound for the rest of the list evaluated there may be pulled outside the translation average. This argument works conditionally on every previously exposed set.

### Recovering a distribution from two counts

For a long word the count with a specified $m$ is unavailable. For one fixed class of marks and winding, let $R_0$ denote the plain count and $R_\rho$ an upper bound on the count weighted by $\rho^m$. Both include $u^n$ and the appropriate divisor. Let $M_m$ be the true one-word mass using $T(0)$. The [affine visit majorant](WILSON_VISIT_BOUND.md#2-positive-loop-weights) supplies $a,b'\ge0$ such that
$$
    \rho^m T(0)\le a\rho^m+b',\qquad
    \sum_m M_m\le a R_\rho+b' R_0.
$$
The code verifies this for each admissible $m$. It also uses the upper tails
$$
 Q_j=\min\left(a R_\rho+b' R_0,\quad R_0\max_{m\ge j}\rho^m T(0)\right).
$$
Here $\max(0,n-125)\le m\le n-4$, and the maximum of the empty tail is zero. After rounding upper bounds up in units of $10^{-18}$, use masses $Q_j-Q_{j+1}$. For any nonnegative nondecreasing function of $m$ this gives an upper sum, by summation by parts on tails. In particular it applies to the product of a continuation at $\max(v,n-m)$ and the maximum of $p(v)$ over repeat counts up to $m$. The continuation decreases in its argument. One may move the last $10^{-15}$ or less of mass to $m=n-4$. For marked words no translation average is taken. Only the dependence on the size of their exposed set is used.

### The recursion

Let $L_{d,v,f}$ sum the one-word upper weights of exposed size $d$ and winding $f$, including the factor $p(v)$ or its upper envelope in $m$. Unmarked entries are equal for all $f$ with the same number of odd axes. Set $Z_0(v,f)=1_{f=0}$ and compute
$$
 Z_j(v,f)=\frac1j\sum_{d,g} L_{d,v,g}\, Z_{j-1}(\max(d,v), f\oplus g).
$$
Induction using the translation bound proves that this dominates every continuation by $j$ unmarked words with divisor $j!$, given an exposed set of size at least $v$. The verifier rounds every step up and checks monotonicity. Sum through $j=20$. For $\ell=\sum_{d,g}L_{d,0,g}$ the remaining short-word series is bounded in each sector by $\ell^{21}/(21!(1-\ell/22))$. Write $Z(v,f)$ for this sum including the remainder.

For collections containing a word above length 180, discard winding and the support indicators and use the total upper mass
$$
 10\,t,\qquad t=\frac{1500(5u\rho)^{181}}{181(1-5u\rho)\rho^{125}} .
$$
The factor ten follows from $\ell+t<9/4$ and $\exp(9/4)<10$. This is applied once to each final unweighted mass or support probability bound. The degree sum used later omits these tail collections and covers their residual separately.

## 4. The return counts and two marks

Use the [integer affine recursion](WILSON_VISIT_BOUND.md#3-counting-with-a-set-of-visited-vertices) on the $10^3$ lift with seen sites on $5^3$. A closed word with a specified incoming arc starts at its translate by five times the winding. Both projected endpoints of this arc are counted initially. Return in $n$ transitions, charging the first $n-2$ arrivals. A second family of upper bounds **keeps the terminal endpoints mandatory** but charges only the first $n-j$ arrivals. At time $j$ remaining start the recursion at the ordinary return probability instead of a penalized plane. The pigeonhole exponent at remaining time $t'$ and seen size $r$ becomes $(r+t'-j-125)_+$. Every omitted payment only increases the bound since $\rho\le1$. These bounds apply to a specified root and flux. The five pairs of closing length and maximum word length are $(4,70),(6,96),(7,93),(9,118),(12,140)$. For the unmarked sums also keep the old cyclic rotation minima, which require averaging over the root.

Use the [two-arc convolution](WILSON_MARKED_PAIRS.md#3-computing-the-marked-sums) without altering its two-arc counts. For lengths through 12 count support indicators exactly. The plain and weighted counts through 12 are also checked against the separate arc recurrences. Longer marked sums may use occurrences with multiplicity. In particular each of the two marks uses the two-arc correction only when on the same word.

Let $P_{i,d,f}$ be the upper one-word mass touching link $i$, binned by $d$ as above, with no interword discount. Use $P_{ij,d,f}$ for two different links on one word. Products below are XOR convolutions. Before adding the common tail and centering, the root and joint sums are bounded by
$$
 \sum_d P_{i,d}* Z(d),\qquad
 \sum_d P_{ij,d}* Z(d)+
     \left(\sum_d P_{i,d}\right)*\left(\sum_d P_{j,d}\right)* Z(4).
$$
One may choose each marked word last in the integration order. For two distinct marked words put both last, discard their mutual sharing discount and use that their union has size at least four. The choices of positions cancel the corresponding factors in the list factorial. For zero and three odd axes transitivity gives the additional bound by total degree divided by 375 on the truncated collections, with the same separate tail. The degree sum marks a word and weights it by $n$. For all four winding classes it also supplies the degree input to the angular estimate.

For a **lower** joint bound in the neutral sector, keep one short neutral word touching both links and up to eight other short neutral words, all pairwise vertex-disjoint. The distinguished word is unique. If $v$ sites have been used and the next word has $d$ sites, the fraction of translations avoiding the used set is at least $(1-vd/125)_+$. Iterate with the next size $v+d$, dividing at insertion number $j$ by $j$ for the extra words. All those products have their undiscounted values by §2. Deduct the lone square term from both kinds of joint estimate. The results divided by the common root bound give the coefficient intervals in the [transfer application](WILSON_SHARED_TRANSFER.md).

## 5. Numbers and verification

Units in the table are $10^{-8}$. Each row is **per sector**, with $r$ odd axes. $Z(0)$ still includes the empty term where applicable, and the listed $Z$ values need the separate long-word allowance. The last column includes the allowance and the neutral correction.

| $r$ | $Z(0)$ up | $Z(4)$ up | Root mass $y_r$ up |
|---:|---:|---:|---:|
| 0 | 363166772 | 354892441 | 9895636 |
| 1 | 59594892 | 55168668 | 5586928 |
| 2 | 33693142 | 30333223 | 3965091 |
| 3 | 25545589 | 22626148 | 3348374 |

The allowance for the number of words is at most $54010\cdot10^{-18}$ and for at least one word over length 180 at most $1562890564203\cdot10^{-18}$. The [full replay](scripts/wilson_shared_transfer.py) checks the entire sites record before using it. The [Lean file](UnifiedTheory/Audit/WilsonSharedTransfer.lean) proves finite steps including incidence summation, insertion, summation by parts and the upper-tail comparison. The analytic path formula and the external counting implementation remain separate inputs.

