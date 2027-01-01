# Mixed derivatives on distinct links of an interacting Wilson block

27 December 2026 · Proof for review · [Weighted circle proof](WILSON_WEIGHTED_CIRCLE_DEGREES.md) · [Application](WILSON_SPARSE_POLYNOMIAL_COST.md)

## 1. Estimate

Use the conditional block probability $\rho\,dy$ of [random rotation](WILSON_RANDOM_TARGET_ROTATION.md), with $B$ any set of $k$ spatial links on a time slice and every other link fixed. For each $I\subset B$ let $D_I$ be the tensor taking exactly one tangent derivative at each of the slots of $I$. Use the components given by independent choices of $y_i\mapsto y_i\exp(t e_{a_i})$, $a_i\in\{1,2,3\}$, and the Euclidean sum of squared component norms. $D_\varnothing p=p$. The order of derivatives at distinct slots is immaterial. Write $\|\cdot\|$ for the resulting $L^2(\rho)$ norm.

For every polynomial $p$ of total real degree at most $d\ge0$, possibly vector-valued,
$$
       \boxed{\displaystyle
       \sum_{I\subset B}(1+b)^{-|I|}\|D_I p\|^2
                                      \le C^d\|p\|^2.}                \tag{1}
$$
The constant is independent of $k$ and of the frozen links. The same inequality holds when integrating over exterior data on which the coefficients can depend. In particular one may integrate in the stationary cut norm. For fixed order $s$ a version with a degree-dependent base instead of $C^d$ is
$$
                  \sum_{|I|=s}\|D_I p\|^2
                         \le \frac{[27(d+2\sqrt{12db})^2]^s}{s!}\|p\|^2 .
                                                                         \tag{2}
$$
This follows from [the circle gradient estimate (1)](WILSON_WEIGHTED_CIRCLE_DEGREES.md) on the 27 families described [here](WILSON_PREDICTABLE_SLICE_GRADIENTS.md#2-choosing-the-simultaneous-moving-sets), iterated on the resulting components, all still of degree at most $d$. Keep only sequences of distinct slots and use the $s!$ orders. For $s$ proportional to $d$ this argument can lose a growing factor per derivative. The point of (1) is to avoid such a loss.

## 2. One class of slots

Partition $B$ into at most nine classes so that no incident face contains two members of one class, by the same coloring. Fix one class $A$. For each $i\in A$ select an arbitrary one of the three directions $a_i$. Conditional on all other slots and the circle orbits in these directions, we have independent angle probabilities with sinusoidal log weight of amplitude at most $6b$. The orbit representatives and directions need not coincide across slots. Write $\partial_I=\prod_{i\in I}\partial_{t_i}$ in these coordinates, for $I\subset A$.

For this paragraph take norms in the conditional product of circles. Expand $p=\sum_{|m|_1\le d}p_m$ in the weighted orthogonal blocks of [the one-variable proof](WILSON_WEIGHTED_CIRCLE_DEGREES.md#2-a-trace-identity-in-one-variable). For $m_i=j\ge1$ either the preserving or lowering block of $\partial_{t_i}$ has norm at most
$$
                j+\sqrt{12bj}\le (1+\sqrt{12})\sqrt{1+b}\,j .
$$
Both vanish at $j=0$. Each fixed assignment of preserving or lowering to $I$ sends distinct surviving indices to mutually orthogonal blocks, since the output index is $m$ minus a fixed indicator. Use the triangle inequality for the $2^{|I|}$ assignments and square to obtain
$$
  \|\partial_I p\|^2\le [C_1(1+b)]^{|I|}
                \sum_m\Big(\prod_{i\in I}m_i^2\Big)\|p_m\|^2,\qquad
                     C_1=4(1+\sqrt{12})^2.
$$
Consequently
$$
 \sum_{I\subset A}\left(\frac{3}{1+b}\right)^{|I|}
                       \|\partial_I p\|^2
   \le\sum_m\prod_{i\in A}(1+3 C_1 m_i^2)\,\|p_m\|^2
   \le C_2^d\|p\|^2 .
$$
One may take $C_2=4(1+3 C_1)$ by $j^2\le4^j$ for $j\ge1$. Integrate out the conditioning, then average the original choices $a_i$ independently and uniformly. For each $I$ the average of the squared derivative is $3^{-|I|}$ times the squared tensor norm, so we get (1) for all subsets of $A$.

## 3. All classes

Starting from one class, apply the next class estimate to every tensor component already obtained and sum with its existing weight. The earlier derivatives preserve the total degree, since differentiation in the chosen frame replaces an entry by a linear combination of entries of the same link. In particular none of the circle coefficients selected in the proof for a preceding class are differentiated. The integrated estimates compose in the original probability. There are at most nine classes, giving (1) with $C=C_2^9$.

The method also applies to a four-dimensional block of arbitrary links with nondegenerate faces. Use at most twelve classes by separating orientations and using the sum of three transverse colors modulo three. No Markov or reflection assumption is needed for this conditional assertion.
