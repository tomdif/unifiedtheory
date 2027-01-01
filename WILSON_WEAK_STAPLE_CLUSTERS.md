# Weak staples cannot carry all the variation

29 December 2026 · Wilson estimate for review · [Local rows](WILSON_COMMON_LINK_PROJECTIONS.md) · [Earlier disk estimate](WILSON_GROWING_ROOT_FLATNESS.md#3-weak-conditional-fields-away-from-the-marked-link) · [Consequence](WILSON_LINK_ROW_COERCIVITY.md)

Use (1) of [the local rows](WILSON_COMMON_LINK_PROJECTIONS.md#1-a-local-quantity-with-no-cutoff-parameter) and the ordinary $SU(2)$ Wilson law with half-trace coefficient $\beta$. This step does **not** require gauge invariance of the reading, a bound on its sup norm, or a lower bound on its energy relative to the volume. Write $\Sigma_i$ for the sum of the six unit staples at $i$, so $r_i=\beta|\Sigma_i|$.

There are absolute $c>0$, $C<\infty$, $\beta_0<\infty$ such that for all $\beta\ge\beta_0$,
$$
        \boxed{\displaystyle
           E\le C\left(B+\sum_i\mathbb E\,
                            \mathbf1_{\{|\Sigma_i|>c\}}|a_i|^2\right).}       \tag{1}
$$

## 1. An estimate on two fixed links

Let $W_i=\{|\Sigma_i|\le c\}$, independent of coordinate $i$ as an event on configurations. In this note $P_i=1-Q_i$. Given any $\eta>0$ we can choose $c>0$ small enough and then $\beta_0$ large enough so that for **distinct** $i,j$ within midpoint distance three,
$$
        \|\mathbf1_{W_i}P_i a_j\|^2
                 \le \eta\|a_j\|^2+ C\|Q_k a_j\|^2 ,              \tag{2}
$$
where $k$ is parallel and opposite to $i$ in a face, distinct from and noncofacial with $j$. Such a $k$ always exists. For example if $j$ is parallel to $i$, the six choices are the axis neighbors in the three transverse coordinates at the same layer. A distinct point of that layer can rule out at most two by adjacency or equality. If $j$ is perpendicular, at most four parallel links in the entire lattice can be cofacial with it. The distance from $j$ to $k$ is at most four.

Take
$$
     G_k=\{|\operatorname{proj}_{U_k^\perp}\Sigma_k|\le M/\sqrt\beta\}.
$$
Then $P_k\mathbf1_{G_k^c}\le C e^{-M^2/24}$. Indeed the tilt loss $\beta(|\Sigma_k|-U_k\cdot\Sigma_k)$ is at least $M^2/12$ on the complement. Its conditional half-exponential moment is bounded since
$$
          \int_{S^3} e^{-r(1-u_0)}\,d\sigma(u)\asymp(1+r)^{-3/2}
$$
by polar coordinates. Zero tilt causes no exception.

Under $P_i$ the vector $\Sigma_k$ is a fixed vector plus an orthogonal image of $U_i$. Project onto two orthonormal coordinates perpendicular both to $U_k$ and to the transformed tilt direction of $i$. They exist in four dimensions. For zero tilt take any two orthogonal directions in $U_k^\perp$. The tilted marginal on the unit disk in these two coordinates has density at most $C(1+r_i)$. In fact Haar gives uniform disk density and the remaining two coordinates are uniform on the circle of radius $\sqrt{1-|z|^2}$ at disk position $z$. The tilt factor averaged over the circle is at most $C e^{r_i}/\sqrt{1+r_i}$ by expanding the positive even moments and bounding the circle integral at radius one using $1-\cos\theta\ge 2\theta^2/\pi^2$ on $[-\pi,\pi]$. Divide by the sphere normalization above. This saves a factor of $\sqrt{1+r_i}$ compared with the maximum density on the full sphere.

Consequently on $W_i$,
$$
         P_i\mathbf1_{G_k}\le C M^2(c+1/\beta).
$$
Split $P_i a_j$ on $G_k$ and its complement. Use conditional Cauchy–Schwarz for the former. On the latter drop the restriction $W_i$ after Jensen, and bound $\|\mathbf1_{G_k^c}a_j\|$ using $a_j=P_k a_j+Q_k a_j$ and the conditional tail. Take $M$ large, then $c$ small and $\beta_0$ large. This proves (2) with the coefficient of the last term bounded absolutely.

## 2. Excluding a collection of weak links by the rows

Put $z_i=\mathbf1_{W_i}a_i$ and
$$
       F=B+\sum_i\|a_i-z_i\|^2+\eta E.
$$
In the estimates below an error denoted by $O_2$ is an array whose sum of squared norms is at most $C F$, with an absolute constant independent of $\eta$. Arrays have a bounded number of labels per link given by nearby signed directions. They can be multiplied by indicators, relabeled with bounded multiplicity and summed a bounded number of times. The estimate (2) is $O_2$ in this convention since the chosen pairs $k,j$ have bounded multiplicity.

For $j$ within distance three, distinct and noncofacial with $i$, we obtain
$$
                      \mathbf1_{W_i}a_j=O_2
$$
by (2) and $Q_i a_j$ from $N_4$. Also, on $W_i$, in both rows at $i$ each $Q_i a_j$ can be replaced by $z_j$ with error $O_2$ by (2). The rows themselves are $O_2$. In particular
$$
      \mathbf1_{W_i}\left(z_i+\sum_{k\sim_o i}z_k\right)=O_2,\qquad
      \mathbf1_{W_i}\sum_{j\sim i}d_{ij} z_j=O_2.                   \tag{3}
$$

Fix a face through $i$ and a signed transverse axis $w$ pointing toward the opposite link $k=i+w$. Denote the perpendicular sides by $j,l$, based at opposite ends of $i$. Use $k',j',l'$ for their counterparts in the other face at $-w$. The following two facts give the estimate.

* On $W_i$, $z_j+z_l=O_2$. Indeed on $W_i\cap W_j$ use the first row at $j$ in (3). Besides $l$, its other five opposite neighbors are noncofacial with $i$ and hence negligible on $W_i$. On $W_i\cap W_l$ exchange $j,l$. When neither $W_j$ nor $W_l$ holds the sum vanishes. One may split into disjoint events to combine these estimates. The same reasoning covers $z_{j'}+z_{l'}$.
* Now use the $w$ component of the second row at $i$. On $W_i$ it reads
$$
             z_k-z_{k'}+\tfrac12(z_j+z_l-z_{j'}-z_{l'})=O_2 .
$$
Thus $\mathbf1_{W_i}(z_k-z_{k'})=O_2$. The two links $k,k'$ are noncofacial, so $\mathbf1_{W_k} z_{k'}=O_2$. Multiplying the preceding difference by $\mathbf1_{W_k}$ proves $\mathbf1_{W_i} z_k=O_2$.

Sum over the six transverse choices and return to the first row of (3). This gives $z_i=O_2$, hence $E\le C F$. Take $\eta$ sufficiently small to absorb its term. This proves (1). All the calculations concern local rows on the ordinary lattice and no conditional estimate on a growing box has been inserted.

[Checks](scripts/wilson_link_row_checks.py) · [Data](data/wilson_link_row_checks.json) · [Lean](UnifiedTheory/Audit/WilsonLinkRowBounds.lean)

