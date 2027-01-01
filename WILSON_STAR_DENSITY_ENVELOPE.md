# A joint density bound on the twelve spatial faces at a vertex

27 December 2026 · Proof for review · [Octahedral matrix](WILSON_OCTAHEDRAL_FACE_CHART.md) · [Inverse estimate](WILSON_INVERSE_PLAQUETTE_GRAM.md)

Use the periodic or stationary Wilson law of [the local recovery proof](WILSON_LOCAL_JACOBIAN_TRANSFER.md#1-statement), with $h=(1+b)^{-1/2}$. For the twelve different spatial plaquettes through a vertex use their **full** holonomies $H_e$ based there, in the orientations of [the local matrix](WILSON_OCTAHEDRAL_FACE_CHART.md#1-a-local-map-with-more-link-components-than-faces). The index $e$ denotes an edge of the octahedron. Then
$$
 \boxed{\displaystyle
   d\mathcal L((H_e))\ \le\
     C h^{-36}\exp\!\left(-c h^{-2}\sum_e|1-H_e|^2\right)
                                            \prod_e dH_e,}           \tag{1}
$$
with probability Haar in each entry. Constants are independent of all periods and coupling. This is a density upper bound, with no assertion that the holonomies are independent.

## 1. A smoothing inequality on the outer links

Recall that there is one different outer link on each of these twelve plaquettes belonging to no other member of the list. Condition on every spacetime link except those chosen twelve. The conditional measure on the twelve group variables $H=(H_e)$ is then a density $\rho$ relative to product Haar because each holonomy uses its chosen link exactly once with other factors fixed. This change also works with inverted links. At each $H$ use $H'_e=q(h z_e)H_e$ for the quaternion parametrization in [the matrix proof](WILSON_OCTAHEDRAL_FACE_CHART.md#2-independent-changes-in-the-twelve-rows) and $|z|\le1$ in $\mathbb R^{36}$. As in [the log-density estimate (5)](WILSON_LOCAL_JACOBIAN_TRANSFER.md#3-integrating-in-the-wilson-probability), there is a half ball, with normal allowed to depend on the conditioning and on $H$, on which
$$
                           \rho(H')\ge c\,\rho(H).
$$
A direct proof takes the half ball with first variation of the log density nonnegative. Its second derivative on the unit radial interval is bounded by $C b h^2$, by the six incident plaquettes and the derivative bounds of $q$.

The image of the half ball has product Haar volume at least $c h^{36}$, since the chart $q$ is smooth and injective with positive Jacobian bounded below on the closed unit ball. In fact $q(y)$ is inverse stereographic projection rescaled by two, with round volume factor $(1+|y|^2/4)^{-3}$. Every such $H'$ has $\sum_e|H'_e-H_e|^2\le C h^2$. Thus
$$
       \rho(H)\le C h^{-36}
          \int_{\sum|H'_e-H_e|^2\le C h^2}\rho(H')\prod_e dH'_e .
$$
The right side now uses a neighborhood independent of the conditioning. Average over the exterior.

## 2. Tail

For $b\ge1$, the [simultaneous face Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) with a small fixed parameter gives
$$
    \mathbb E\exp\left(c_0 h^{-2}\sum_e|1-H_e|^2\right)\le C .
$$
Use $|1-H|^2=2(1-\operatorname{Re} H)$ and $h^{-2}\le2b$. The same inequality holds for $b\le1$ by boundedness and in stationary time by the periodic limit at finite spatial volume. On the neighborhood in the last integral the sum for $H'$ is at least half that for $H$ minus $C h^2$. Apply the exponential bound to the averaged neighborhood probability. This proves (1).

The proof also gives a simultaneous version. For $l$ distinct faces in spacetime each admitting a selected link occurring in no other selected face, the multiplier is $C^l h^{-3l}$ with the same Gaussian exponent per face. To retain the exponential dependence on $l$, use a product of $l$ unit three-balls intersected with a single half-space through the origin. It has half the product volume by central symmetry. The log-density loss is at most $C l$ by the four-factor bound and incidence counting, and the total squared displacement is $O(l h^2)$. The same proof then applies. This extension uses nondegenerate plaquettes and the original Wilson law.
