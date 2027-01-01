# A variance bound on the entire four-torus

28 December 2026 · Conditional argument for review · [Regional bound](WILSON_REGIONAL_AREA_BOUND.md) · [Sparse interfaces](WILSON_REGIONAL_INTERFACES.md) · [Paired refinement](WILSON_COUPLED_REFINEMENT.md) · [Slab observations](WILSON_TORUS_SLAB_PINS.md)

## 1. Whole-volume conclusion

Take the ordinary $SU(2)$ Wilson law of $U_N$ on a periodic four-cube with $D_N$ ticks per physical unit. Assume the single-family calendar, history and arbitrary-volume analytic estimates of [the regional comparison](WILSON_REGIONAL_RESAMPLING.md#1-result) and its cited inputs, uniformly on the periods used here. In particular this uses the matched actual bare coefficient on the cube, the normalized forward laws, mark estimates with their size and divisibility conditions, and the posterior and exchange estimates. The calendar is held fixed with $b_i=B+\xi\log D_i$ and sufficiently large $B$. We require the large-period estimates at fixed $B$. The small-period range at the beginning of [the sampling note](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md) alone would not authorize this use.

Fix $a>0$. Take the physical period $P$ a large multiple of $128a$, with all grids admissible. For a closed cube $Q_a(x)$ of maximum radius $a$ write
$$
 E(Q_a(x),f)=\mathbb E\operatorname{Var}(f\mid U_N\text{ off }Q_a(x)),
 \qquad G=(a\mathbb Z/P\mathbb Z)^4,
$$
locating links at their starting sites. For each $\epsilon>0$ there is a finite constant depending on the fixed data, $a,\epsilon$, such that at **every depth**, for every real $|f|\le1$ and $t\ge1$,
$$
 \boxed{\displaystyle
     \operatorname{Var}(f)
       \le \exp[C(P^3+t)^{1+\epsilon}]
                      \sum_{x\in G} E(Q_a(x),f)+e^{-t}.}             \tag{1}
$$
The point is the variance on the left, including the variation of any function of the exterior of a large nonwrapping box. Allowing $P$ to be only a fixed multiple of the side of such a box in the earlier regional result would still leave this variation.

## 2. The periodic interfaces

Divide each coordinate circle into 64 equal intervals. Use the $64^4$ product cells with centers $z_i$ and the cubes of radius $s=P/128-a$ around them. All centers are in $G$ and the cubes have pairwise separation at least $2a$. Let $J$ consist of the centers in $G$ with at least one coordinate within $3a$ of a division point. Then
$$
 |J|\le 4\cdot64\cdot7(P/a)^3,\qquad
 \{y:\operatorname{dist}(y,J)>a/2\}
                        \subset \bigcup_i Q_{s-2\tau}(z_i),
                   \qquad \tau=a/1000.                              \tag{2}
$$
Indeed rounding on the circle puts every point within $a/2$ of a grid point. If any coordinate was within $5a/2$ of a cut, the rounded point is in $J$. This gives the inclusion with slack.

We need the following periodic variant of [the interface inequality](WILSON_REGIONAL_INTERFACES.md#1-a-sparse-set-of-small-updates). For any $\nu>0$ it gives
$$
   \operatorname{Var}(f)\le
   \exp[C(P^3+t)^{1+\nu}]
      \left(\sum_{x\in G} E(Q_a(x),f)+\sum_i E(Q_s(z_i),f)\right)
                           +e^{-t}.                                \tag{3}
$$
We detail why wrapping and an empty common exterior are allowed here.

## 3. Periodic pairing

Take $0<\nu\le1$, $X=P^3+t+X_0$, $\delta=\nu/200$. Use [the same windows](WILSON_REGIONAL_RESAMPLING.md#2-preparing-a-level-at-which-to-compare-fields), starting at the first $H$ with $D_H\ge X^\delta$, ending at $l$ on crossing $X^3$ or reaching $N$. First suppose $H<N$. For every window $h\to j$ one has
$$
        \log(2+P D_h)\le C_* b_h,\quad
        D_h\ge X^\delta,\quad D_j\le X^{3.1}.
$$
Here $C_*$ can depend on $\nu$. Choose the exchange exponent after $C_*$. The sum of all layer widths in physical units is less than $\tau/2000$ for sufficiently large $X_0$, because each is bounded by a fixed power of $1+\log X$ divided by $X^\delta$ and there are $O(\log X)$ windows.

The following details extend the [paired step](WILSON_COUPLED_REFINEMENT.md#1-one-stage) to this geometry.

* The site and cell counts on **the entire grids** in one window are at most $e^{C b_h}$. Thus the [local exchange rule](WILSON_LOCAL_EXCHANGE_RULE.md) applies with the whole torus as enclosing ball. To see this directly, all counts of possible balls, dirty labels, descendant cells, aligned seeds and locations of changed terms can use these total counts. For tails even the total number of anchors fits the bound $e^{C b_h}(1+u)^4$ at radius $u$. There are no terms omitted beyond the enclosing ball. The reads, interpolation by distance, and cut counts use the periodic metric, whose balls have at most the ordinary lattice volume. The fixed-width neighborhoods fit locally by the lower bound on $D_h$. [Alignment](WILSON_WINDOW_SEED_ALIGNMENT.md) only limits the number of requested sites and requires local agreement there.
* Use the whole torus as the initial allowed disagreement set $A$. Thereafter enlarge it by $\tau$ and remove the current radius-$5a/8$ cores as in the paired construction. Its three target lists use distances to the current $A$ and to the nearest center of a color. Distance to a nonempty set is 1-Lipschitz also at a seam. For empty $A$ both fields agree everywhere and subsequent field changes can be the identity. The donor insertion at $H$ touches at most $C_a |J|D_H^4$ links. Thus its log cost is at most $C_a b_{H+1}|J|D_H^4$ by the same conditional density bound. Neither the fresh parent comparisons nor the single-branch domination induction depend on the topology of $A$.

Now use two independent samples of the auxiliary input at $l$ (true marginal and independent uniforms). No portion has to be held in common. The grid has an even integer number of points per axis. Use the sixteen parities on $J$, so within a color the periodic separation is at least $2a$. After their stages both fields agree within $a/2$ of every center in $J$, since $a/8>16\tau$. As in [the sparse path](WILSON_REGIONAL_INTERFACES.md#2-refinement-with-only-the-indicated-centers) the remaining field changes are a single transition on $\bigcup_i Q_{s-2\tau}(z_i)$ by (2). Change the independent uniforms on that union at the same time, and the rest in at most sixteen color groups. In particular if field changes became unnecessary, these uniform changes are still made.

The [log bound (2)](WILSON_REGIONAL_RESAMPLING.md#3-a-bounded-number-of-stages) remains $M_*=X^{1+\nu/2}$, since $|J|\le C_aX$, with discard at most $320q e^{-4X}$ for $q$ windows. For each of at most 49 transitions the two marginals on the retained path are bounded by $e^{M_*}$ times the auxiliary law. Inserting the common exterior predictor costs at most $4e^{M_*}$ times the appropriate auxiliary energy for the squared change. Use the [two-way comparison](WILSON_BOX_PREDICTION_SANDWICH.md) on the **entire** torus at radius $\tau$ for the transfers. Its cost before the log factor is $C_a(1+P)^C e^{-c_aD_l/b_l^{80}}$ when $l<N$, and zero for the identity at $N$. This also bounds the error on the original endpoint variance, since the best constant predictors are bounded by one. For $l<N$ we have $D_l\ge X^3$. Hence all errors, including discard, fit $e^{-t}$. The enlarged color cubes have radius at most $7a/8+2\tau<a$. The enlarged cell interiors have radius at most $s$. Each such union has independent interiors conditional on its exterior by plaquette separation. Product variance on them and the path Cauchy–Schwarz inequality prove (3).

If $H$ is absent or $H=N$, then $D_N\le X^{2\delta}$. Exchange the outgoing links of two independent true Wilson samples in lexicographic site order, using a fundamental period. Only plaquettes straddling the current prefix can change their total price. The periodic seams add at most $C(PD_N)^3$ plaquettes to the [prefix count](WILSON_REGIONAL_INTERFACES.md#3-a-bare-comparison-using-ordered-substitutions). The log domination is therefore at most $C b_N (P D_N)^3$. Each move is covered by a nearest grid update. The logarithms of the path length factors and this domination fit $C X^{1+\nu}$, proving (3) directly without the cell terms.

## 4. Removing the cell terms

Choose $\nu>0$ with $(1+\nu)^2<1+\epsilon$. Apply (3) with $t+\log 2$ and write $M=C(P^3+t+\log 2)^{1+\nu}$ for the log coefficient. For large $P$, $P\ge100(1+s+a)$, so each cell uses the [regional area bound (1)](WILSON_REGIONAL_AREA_BOUND.md) with allowance $\nu$ at
$$
                  t'=t+M+\log(2\cdot64^4).
$$
All its small centers lie on $G$. The sum of its errors after multiplication and summation is at most $e^{-t}/2$. The log of the resulting coefficient is bounded by $C'(P^3+t)^{(1+\nu)^2}$, proving (1). This argument uses no independence between cells in the **unconditional** measure. The coefficient in (1) deteriorates with the accuracy. It gives no positive physical mass by itself.
