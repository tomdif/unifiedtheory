# A plaquette contribution to the square of the resampling generator

29 December 2026 · Finite operator inequality for review · [Sharper bound with two rows](WILSON_LINK_ROW_COERCIVITY.md)

## 1. Result

For the same periodic $SU(2)$ Wilson laws with periods at least ten, let $H=\sum_i Q_i$ and $E=\langle h,Hh\rangle$. Write $\mathcal P$ for **ordered** pairs of links excluding identical, cofacial and consecutive collinear pairs. Take $h$ gauge invariant. We obtain the following volume-independent estimate for some absolute $c>0$.
$$
 \boxed{\displaystyle
          \|Hh\|^2+N\ge\frac{c}{(1+\beta)^4} E,\qquad
          N=\sum_{(i,j)\in\mathcal P}\|Q_i Q_j h\|^2. }             \tag{1}
$$
The mixed term uses no distance weight and no moment assumptions. In particular, at fixed $\beta$ a sequence with vanishing resampling rate $\|Hh\|^2/E$ and $E>0$ must retain a strictly positive fraction of mixed changes outside this short list. This does not control the rate when the mixed term is large.

## 2. A common projection on all four sides

For each square $p$ let $J_p$ be projection onto the [common range](WILSON_COMMON_LINK_PROJECTIONS.md#1-a-local-quantity-with-no-cutoff-parameter) on its four links. Put $f_p=J_p h$, $G=\sum_p\|f_p\|^2$. Then
$$
                            G\le C(\|Hh\|^2+N).                   \tag{2}
$$
No gauge invariance is necessary in (2).

Here are the geometric facts. Fix one link $i$ of direction $u$. All other links not paired with it in $\mathcal P$ belong to its two endpoint stars or are the six parallel transverse translates. If another square $p$ misses $i$, some side of $p$ is paired in $\mathcal P$ with $i$. Indeed if $p$ has no side on axis $u$, its sides would all have to be incident on the endpoints, impossible since the square is in one layer of constant $u$ coordinate. If $p$ uses that axis then its two transverse sides would each have to meet an endpoint, forcing both layers to be the layers of $i$ and the intervening square to contain $i$.

Expand the pairing of $f_p$ with $Hh$. The four sides give $4\|f_p\|^2$. A link $i$ outside $p$ and noncofacial with every side has $Q_i$ commuting with $J_p$ since it preserves the common range and is self-adjoint. Thus its contribution is $\|Q_i f_p\|^2\ge0$. Every remaining $i$ meets a face with a side, so there are at most 72 choices. Choose $j\in p$ paired with it in $\mathcal P$. The contribution in absolute value is bounded by $\|f_p\|\|Q_j Q_i h\|$, giving a total at most $C\sqrt{G N}$ by bounded multiplicity.

For two squares call them close if some pair of sides is identical, cofacial or consecutive collinear. The close contribution to $\|\sum_p f_p\|^2$ is at most $C G$. On all other pairs $J_p,J_{p'}$ commute, since each defining projection of either set commutes with every defining projection of the other. The contribution is $\|J_p J_{p'}h\|^2\le\|Q_i Q_j h\|^2$ for any sides $i,j$ of the respective squares by inclusion of the common range. Each side belongs to six squares, so
$$
              4G\le \|Hh\|\sqrt{CG+36N}+C\sqrt{GN}.
$$
This proves (2).

## 3. Following the commutator along a square

Apply [the one-link smoothing and commutator bounds](WILSON_COMMUTATOR_STEPS.md) with $t=1/(16\sqrt{1+\beta})$. At a given link $i$ choose its tail $x$ and call its head $y$. Bound $M_{\{i\}}^2$ by $C t^{-2}\sum_j M_{\{i,j\}}^2$ over the seven other spokes at $x$. For each $j$ apply the same step at its other vertex $u$, using $j$ as rotating edge. The old link $i$ misses $u$. There are two possibilities.

* For a collinear continuation $j$ every new edge at $u$ other than $j$ pairs in $\mathcal P$ with $i$.
* For a perpendicular $j$, only the edge $m$ parallel to $i$ from $u$ to $w=u+y-x$ can avoid this property. Apply the commutator at $w$ with rotating edge $m$. Neither old edge $i,j$ meets $w$. Of the seven options only the edge $w$ to $y$ can avoid a pair in $\mathcal P$ with $i$. This completes a square.

Consequently each final difference has either a pair in $\mathcal P$ or all four sides of a square. By (2) of the commutator proof its squared norm is bounded by a constant times the squared projection on the common range for that pair or square. Only a bounded number of paths reach any given pair or square, hence
$$
                \sum_i M_{\{i\}}^2\le C t^{-6}(N+G).
$$
Using (6) of the commutator proof in its weakest form gives $E\le C t^{-8}(N+G)$. Insert (2) to get (1).

The proof allows concentrated readings and arbitrary positive Wilson coefficients. No statement about uniform positive physical mass follows without a further estimate controlling $N$ relative to $E$ and the rate.

[Checks](scripts/wilson_link_row_checks.py) · [Record](data/wilson_link_row_checks.json) · [Selected algebra](UnifiedTheory/Audit/WilsonLinkRowBounds.lean)

