# A finite binary test after erasing spatial alignment

31 December 2026 · Conditional result for review · [Setting and detector](WILSON_WINDOW_QUANTILE.md#2-detector-and-independent-windows) · [Source hypothesis using two records](WILSON_ALIGNMENT_TRACE.md) · [Checks](scripts/check_wilson_alignment.py)

A [separate calculation](WILSON_ALIGNMENT_FILTER.md) bounds mutual information directly for signs in disjoint time slots. The two spatial arrays here have different separation conditions.

## 1. Three tests on the ordinary Wilson cube

Use the four-dimensional periodic $SU(2)$ Wilson law of physical side $P$ and $D$ ticks per unit, $L=PD$, with the original coefficient and all electric sectors. Time is measured in physical units. In two reflected windows of fixed width $w$ and facing gap $t\sim(\alpha/2)\log P$, read the same real bounded local detector $G$, $|G|\le1$. Translate the second window by an independent uniform spatial shift $h$ on the entire **fine** torus $(\mathbb Z/L)^3$. Keep this shift secret.

At each chosen integer spatial site output one sign with conditional mean $G$ at that site. All sign coins are private and conditionally independent. Observers receive only their own bit strings. Write $\mathsf P$ for the resulting joint law, $\mathsf Q$ for the product of its two marginals, $J=\log(d\mathsf P/d\mathsf Q)$ on the joint support, and $I=\mathbb E_{\mathsf P} J$ for the mutual information in nats. No fine displacements, boundary links or measured field values are supplied in the record.

Use the bounded detector assumption (3) of [the two-window argument](WILSON_WINDOW_QUANTILE.md#2-detector-and-independent-windows) with the hierarchy and reconstruction stated there. The detector has fixed support, a one-tick translation modulus $C/D$ and at least two normalized unit spatial differences in each axis. The bound below is needed for the applicable detector for every fixed $a>m$ being tested, where $m$ is the selected physical mass. One may impose it uniformly on this detector class instead. Assume $\alpha>0$, $0<\delta\le1$, arbitrarily large retained periods and then arbitrarily late full meshes at each successful period. Under these assumptions **any one row** below suffices for its conclusion.

| Sites supplied to each observer | Sufficient bound | Consequence |
|---|---|---|
| Two perpendicular planes, $P^2$ sites each | $I\le P^{1-\delta+o(1)}$ | $m\ge\delta/\alpha$ |
| Two stacks of parallel planes, at most $\lceil\sqrt P\rceil P^2$ sites each | $I\le P^{1-\delta+o(1)}$ | $m\ge 2\delta/\alpha$ |
| All $P^3$ integer sites | $(\mathbb E_{\mathsf P} J_+^{3/2})^{2/3}\le P^{1-\delta+o(1)}$ | $m\ge 3\delta/\alpha$ |

The full grid also gives the middle implication by discarding coordinates. These are alternative sufficient conditions to the heat trace and alignment tests. **No one of the information upper bounds has been established for Wilson theory.** The finite alphabet alone only bounds the mutual information by the number of reported signs times $\log 2$. The extra information about the hidden translation considered in [the opposite-slice estimate](WILSON_WINDOW_FINE.md#8-a-test-on-the-ordinary-cube-that-needs-no-detector-data) is a different quantity.

## 2. A score computable from each pair of records

Let $U,V$ be the two sign arrays in local coordinates. Write $d=1,2,3$ for the row of the table. Choose a line grid $\Gamma$ of $J_0\asymp P$ integer points inside an interval of length $P/4$, at a fixed integer spacing much larger than all detector supports and difference steps. For every integer displacement $b=(b_1,b_2,b_3)\in(\mathbb Z/P)^3$ define
$$
 X_b=J_0^{-d}\sum_{x\in S_b} U_x V_{x+b},
 \qquad M=\max(0,\max_b X_b).
$$
The locations $S_b$ depend on the displacement being tried. All spatial indices are cyclic.

1. Use the first plane $z=0$ and second plane $y=0$. Take $S_b=\{(x,-b_2,0): x\in\Gamma\}$.
2. Put $q=\lceil\sqrt P\rceil$. The first stack has heights $-j$ and the second heights $qi$, for $0\le i,j<q$, removing duplicates. For the nonnegative representative of $b_3$ divide $b_3=qi+j$. Take $S_b=\Gamma^2\times\{-j\}$.
3. Use $S_b=\Gamma^3$.

In all cases there are exactly $J_0^d$ distinct signs from each array for a fixed $b$. No assumption of independence between the $P^3$ scores is used.

This bit count has a simple lower bound for the stated matching scheme. For any two reported site sets $A,B$, the sum over the $P^3$ displacements of the number of coincident pairs is exactly $|A||B|$. Each pair contributes once. If every trial must match at least $cP^d$ distinct pairs, the larger record therefore needs at least $\sqrt{c} P^{(3+d)/2}$ sites. The three constructions attain these orders. This count concerns direct matches of reported sites, without claiming optimality over other observation procedures.

## 3. Coupling the hidden fine shift to an integer trial

At each cutoff choose independent $R,R'$ uniform on $\{0,\ldots,D-1\}^3$ and $B$ uniform on $(\mathbb Z/P)^3$, all independent of the field. In this proof generate $h=R-R'-DB$ modulo $L$. This is uniform because the difference is uniform modulo $D$ and $B$ fills the remaining coset. The law of the signs is unchanged. The score at the latent trial $B$ is bounded above by the observed $M$. Translation invariance and conditional independence of the coins give
$$
 \mathbb E_{\mathsf P}M
  \ge \mathbb E X_B
  =\sum_{ij} p_j e^{2wE_j}|G_{ij}|^2 e^{-t(E_i-E_j)}
                  F_D(\ell_i-\ell_j),                               \tag{1}
$$
where $G_{ij}$ are the window insertion matrix elements, $E_i$ the physical energies, $p_j=e^{-PE_j}/z(P)$ and $\ell_i$ the fine translation labels. The multiplier is the characteristic function of $R-R'$. In terms of the principal physical momentum $p=2\pi(\ell_i-\ell_j)_{\rm pr}/P$ it is
$$
        F_D=\prod_{\nu=1}^3
                 \frac{\sin^2(p_\nu/2)}{D^2\sin^2(p_\nu/(2D))}
$$
with the continuous value at zero. The sign convention for spatial shifts does not matter. This randomized rounding is important because all spectral terms are nonnegative.

Fix $a>m$. The unmultiplied zero-delay weights have mass at least $c_a>0$ on $0<E_i-E_j<a$. The one-tick modulus bounds each second moment of $p_\nu$ under the weights, since $D|1-e^{ip_\nu/D}|\ge 2|p_\nu|/\pi$ and a bounded reading has reflected norm at most its sup norm. Discard $|p|_\infty>K$ for a large fixed $K$. Also discard $|\sin(p_\nu/2)|<\epsilon$ in any axis. Each such deletion costs at most $\epsilon^{2d_0}$ for difference order $d_0$, by factoring off that axis's normalized differences and using the norm of the remaining bounded reading. Increase $K$ and decrease $\epsilon$ to retain at least $c_a/2$. On that set $F_D\ge(2\epsilon/K)^6$. Thus uniformly on the ordered tails,
$$
                          \mathbb E_{\mathsf P}M\ge c e^{-at}.       \tag{2}
$$
This proof needs no limiting estimate at a varying delay. Only the zero-delay band is extracted.

## 4. Independent records and the unknown trial

Under $\mathsf Q$ the two fields are independent. For any fixed $b$ and $1\le n\le J_0$ the moment estimate is
$$
             \mathbb E_{\mathsf Q} X_b^{2n}
                   \le (C n/J_0)^{dn}.                              \tag{3}
$$
For clarity, here are details of [the axial argument](WILSON_WINDOW_QUANTILE.md#2-detector-and-independent-windows) with signs. Expand an ordered $2n$-tuple. In either array, repeated signs to even powers cancel, and the expectation of a remaining sign given the field is its detector. In a chosen active axis put $r_i$ equal to the nearest distance in grid steps from tuple position $i$ to any other projected position, including coincidences. An index with $r_i\ge8$ occurs once and its projected row contains no other marks. Thus the ordinary one-array expectation is bounded in modulus by
$$
               C^{2n}\prod_i (1+r_i)^{-2}.
$$
Indeed retain two differences at each such mark. Enclose occupied rows in equal strips narrower than a quarter of the grid spacing. Pad on the right to a common length between one third and one half of the spacing using an even Schatten exponent as in the cited argument. Independent complex displacements through discs of radius a small fixed fraction of each nearest distance fit the gaps on both sides. Positive transfer powers and Hölder give normalized bound one. Cauchy's estimates for two derivatives per moving row and integration over the unit differences give the displayed bound. All rows of a given variable occur at one chosen grid spacing, up to a common translation. Coincidences use the sup bound.

Multiply the two bounds and take the geometric mean over $d$ active axes. The exponent on each axis is $4/d>1$. In a single axis draw a nearest-neighbor arrow from each position index to a different index. Delete one edge per directed cycle. This increases the product bound and leaves a forest with $c\le n$ roots. There are at most $\binom{2n}c(2n)^{2n-c}$ choices. Summing the weights from leaves to roots costs at most $J_0^c C^{2n-c}$ per choice by summability. Summing in $c$ costs at most $(C'nJ_0)^n$ for $n\le J_0$. Factor the sums over the $d$ axes and divide by $J_0^{2nd}$ to prove (3).

Choosing $n$ a sufficiently small constant times $P x^{2/d}$ rounded down, and using the trivial estimate when it is less than one, gives
$$
     \mathsf Q(M>x)\le \min(1,C P^3 e^{-cP x^{2/d}}),
                     \qquad 0<x\le1 .                               \tag{4}
$$
Only the integer trials were counted. At fixed $P$ this bound is uniform in $D$.

## 5. Information lower bounds

Put $W=cP M^{2/d}$ with $c$ from (4). Integration gives $\mathbb E_{\mathsf Q} e^{W/2}\le1+CP^3$. Jensen applied under $\mathsf P$ to $e^{W/2-J}$ gives
$$
                   \tfrac12\mathbb E_{\mathsf P} W
                       \le I+\log(1+CP^3).
$$
For $d=1$ use $\mathbb E M^2\ge(\mathbb E M)^2$. For $d=2$ use (2) directly. We obtain, respectively,
$$
   I+C'\log P\ \ge\ c'P e^{-2at},\qquad
   I+C'\log P\ \ge\ c'P e^{-at}.                                    \tag{5}
$$
For $d=3$ the second estimate still holds, since $M^{2/3}\ge M$. More precisely, let $T=(W/2-J_+-\log(1+CP^3))_+$. Markov gives $\Pr_{\mathsf P}(T>u)\le e^{-u}$ for $u>0$. Hence its $L^{3/2}$ norm is bounded by an absolute constant. Minkowski gives
$$
 \|J_+\|_{3/2}+C'\log P\ \ge\
          \tfrac12\|W\|_{3/2}
        = cP(\mathbb E_{\mathsf P}M)^{2/3}/2
        \ \ge\ c'P e^{-2at/3}.                                    \tag{6}
$$
All three claims now follow on taking $t\sim(\alpha/2)\log P$ and testing any $a$ strictly between $m$ and the claimed bound. In particular a zero mass would force, for every $\epsilon>0$, at least $P^{1-\epsilon}$ nats of mutual information between the two perpendicular plane records on the ordered tails **for a suitable fixed detector depending on $\epsilon$**. One cannot reverse that quantifier and claim a single detector tests all exponents.

There is also a direct tail test. If $\Pr_{\mathsf P}(J>B)\le P^{-\gamma+o(1)}$ with $0\le B\le P^{1-\delta+o(1)}$, use (4) at $cP x^{2/d}=B+(\gamma+5)\log P$. Then $\mathbb E_{\mathsf P}M\le x+P^{-\gamma+o(1)}$ by splitting at $J=B$. Thus $m\ge\min(d\delta,2\gamma)/\alpha$.

## 6. What is missing

The proof bounds the probability of a spurious match under **independent** records, for the actual Wilson marginals and without a separate pressure assumption. The interacting pair is the outstanding part. The independent law cannot be substituted for it. Erasing the fine translation before measuring also leaves correlations in the two arrays of signs. The estimates here require a bound on those correlations that saves a power of $P$.

The [finite script](scripts/check_wilson_alignment.py) checks the randomized shift, covering of displacements, entropy comparisons and related identities in [the gain argument](WILSON_ALIGNMENT_GAIN.md). The [Lean file](UnifiedTheory/Audit/WilsonAlignment.lean) includes the finite change-of-measure inequality, maximum comparison and square-mean bound. These checks leave the detector, the analytic estimates, the construction and the mass gap unverified.
