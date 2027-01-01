# The spatial stress tensor of a critical Wilson reading

29 December 2026 · Proposed proof for review · [Color triples](WILSON_CRITICAL_LINK_COLOR.md) · [Application](WILSON_SPARSE_WILSON_TESTS.md)

## 1. Hypotheses and formula

On ordinary rectangular four-dimensional Wilson tori, take the [critical moment hypotheses (1)](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion) with $b\to\infty$, gauge-invariant real $|h|\le1$ and $\log(16V/E)=O(b)$ as in [the critical flatness estimate](WILSON_CRITICAL_WILSON_FLATNESS.md#1-a-wilson-specific-conclusion-on-large-tori). Here $V$ is the number of sites, $a_i=Q_i h$, $E=\sum_i\|a_i\|^2>0$, and $Q_i=1-P_i$ is the one-link resampling residual. Denote by $d_{ij}$ the displacement from midpoint $i$ to midpoint $j$. Write $j\sim i$ for distinct cofacial links, using ordered pairs. Let $c_i$ be [the conditional color](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response). At a site $x$ define unsigned colors in its frame by
$$
 u_{\mu+}=c_{x,\mu},\quad
 u_{\mu-}=\operatorname{Ad}_{U_{x-\hat\mu,\mu}^{-1}}c_{x-\hat\mu,\mu},
 \qquad
 t_\mu=\tfrac12(u_{\mu+}+u_{\mu-}),\quad
 d_\mu=\tfrac12(|u_{\mu+}|^2+|u_{\mu-}|^2).
$$
Use the four-by-four matrix
$$
            G_{\mu\mu}(x)=d_\mu,\qquad
            G_{\mu\nu}(x)=t_\mu\cdot t_\nu\quad(\mu\ne\nu).
$$
This is positive semidefinite pointwise, being a Gram matrix plus a diagonal of entries $|u_{\mu+}-u_{\mu-}|^2/4$. Its integrated trace summed over all sites is $(1-o(1))E$.

Let $J(x)$ be a symmetric matrix field, possibly chosen from the configuration. Require a uniform bound on its entries, uniform $o(1)$ change over any unit distance in space, and uniform $o(1)$ oscillation on changing any one link arbitrarily. Use $J_i$ at the midpoint or any point within one unit of it. Then
$$
 \boxed{\displaystyle
  -\sum_{i,j\sim i}\mathbb E a_i a_j\, d_{ij}^t J_i d_{ij}
    =\tfrac13\sum_x \mathbb E\left[
         (\operatorname{tr}G(x))\operatorname{tr}J(x)
                         -\operatorname{tr}(G(x)J(x))\right]+o(E).} \tag{1}
$$
Random factors in expressions with $\mathbb E$ are all inside the expectation. The trace is determined by the known scalar rows. The positive matrix controlling the anisotropy in (1) will allow use of a spatial vector field whose derivative has one negative direction.

## 2. A cofacial pair

First we justify the pair replacements used in (1). All errors here are after summing the absolute errors of expectations over the indicated pairs, and are $o(E)$. Multiplication by a bounded scalar $J$ as in §1 is allowed. For the opposite links in direction $\mu$ separated by one transverse step,
$$
                    \mathbb E J\, a_i a_j
                           =-\tfrac16\mathbb E J\, |c_i|^2
                                +\mathrm{error}.                    \tag{2}
$$
For two links meeting at $x$ on axes $\mu\ne\nu$, let $\sigma,\tau\in\{+1,-1\}$ indicate whether the link at $x$ points along the positive or negative axis when viewed **outward**. Then
$$
                    \mathbb E J\, a_i a_j
                          =-\tfrac{\sigma\tau}{6}\,
                            \mathbb E J\,u_{\mu\sigma}\cdot u_{\nu\tau}
                                +\mathrm{error}.                    \tag{3}
$$

Condition on the two-link exterior. For an adjacent pair write both links outward, as $U^{\rm out}, V^{\rm out}$. Multiply the second on the right by the fixed two-step path between their endpoints, with the orientation making it end at the first endpoint. Thus $U=U^{\rm out}$ and the new $V$ traverse paths with the same endpoints, and the common face has real part $U\cdot V$. For an opposite pair use the usual two parallel paths with the two transverse links on the second. The conditional density in either case is proportional to
$$
                 \exp\{b(A\cdot U+B'\cdot V+U\cdot V)\}
$$
where $A,B'$ are sums of five unit staples in these path coordinates.

The pairs with $\inf_e(|A-5e|+|B'-5e|)$ above a threshold decreasing sufficiently slowly to zero have total squared mass $o(E)$ for $a_i,a_j,c_i,c_j$. To see this for $a$ use [critical flatness](WILSON_CRITICAL_WILSON_FLATNESS.md#1-a-wilson-specific-conclusion-on-large-tori) and the triangle inequality. If every incident chord is at most $\epsilon$, the other staples are each within $\epsilon$ of their link in the aligned coordinates and $|U-V|\le\epsilon$. Use the iterated limit or a diagonal threshold. The event is exterior and conditional Bessel $|c_i|^2\le P_i a_i^2$ gives the same bound for the coefficients. All products on these pairs can be discarded by Cauchy–Schwarz. On the remaining pairs replace $J$ by its value with both links frozen at arbitrary fixed values. The variation hypothesis and bounded multiplicity give $o(E)$ in the sums for both sides.

By [the tilted pair limit](WILSON_TILTED_PAIR_LIMIT.md#2-convergence-of-the-conditional-expectation-operator), on the remaining pairs the centered conditional correlation operator between the two coordinates has norm at most $1/2$, and the normalized residuals in the aligned frames satisfy
$$
                        \mathbb E_{ij}\xi_U\xi_V^t
                                      =-\tfrac16 I_3+o(1).          \tag{4}
$$
Indeed the Gaussian tangent limit has precision blocks $6I,-I,6I$ and residuals $\sqrt6(X-Y/6),\sqrt6(Y-X/6)$. These estimates are uniform by the sequential conclusion there. In particular a vector $c_i$ independent of its own link can be replaced by its two-link mean at integrated squared cost $o(E)$. In fact its conditional variance in the pair is at most $(1-1/4)^{-1}\mathbb E_{ij}|Q_j c_i|^2$ by the correlation norm bound. Sum and use [the stability estimate](WILSON_CRITICAL_LINK_COLOR.md#3-stability-under-resampling). Its original product with $\xi_i$ has the same squared replacement cost by conditional orthogonality.

Here is the frame check when a positive link $U_i$ is viewed in reverse. For the normalized staple pole $m_i$,
$$
             \xi_{U_i^{-1}}=-\operatorname{Ad}_{m_i^{-1}}\xi_i
                              =-\operatorname{Ad}_{U_i^{-1}}\xi_i .
$$
Use inversion of the pole, and the fact that the imaginary part of $U_i m_i^{-1}$ is fixed by conjugation by that same quaternion. Right multiplication of a link and its pole together has no effect on the residual. To express $c_i\cdot\xi_i$ in the outward frame one can therefore use the signed coefficient $-\operatorname{Ad}_{m_i^{-1}}c_i$, which still omits coordinate $i$. Its replacement by a fixed two-link exterior coefficient costs $o(E)$ in summed squared norm. Indeed first replace $c_i$ as just proved. Both $U_i$ and $m_i$ are within $o(1)$ in conditional mean square of a common exterior value, uniformly on the good pairs. This follows by concentration at the common pole in the pair proof, undoing the exterior path multiplications or inversions, and by the normalization formula for the conditional pole with length bounded away from zero. Thus replace both rotations by that exterior value after freezing $c_i$. This works also for the unsigned $u_{\mu-}$. For a coefficient multiplying $\xi_i$ use the $m_i$ version throughout the replacement, so conditional orthogonality is available.

Now $a_i=c_i\cdot\xi_i+o_{L^2}(\sqrt E)$ in the direct sum by [the color representation](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response). Use the exterior replacements and (4), then restore the coefficients in the resulting color dot products, paying $o(E)$ by Cauchy–Schwarz. For adjacent pairs this gives (3). For opposite pairs the second color is transported by the transverse link. By the opposite transport estimate in that same representation it differs from $c_i$ at summed squared cost $o(E)$. This gives (2). No assumption on transport in the **longitudinal** direction is needed.

## 3. Summation in the four directions

The opposite pairs in (1) contribute
$$
            \tfrac13\sum_{x,\mu}\mathbb E\,d_\mu
                                (\operatorname{tr}J-J_{\mu\mu})+o(E)
$$
by (2), since the two transverse shifts in each perpendicular direction are both present. One can average the two choices of starting or ending vertex because $J$ changes by $o(1)$.

For adjacent pairs at $x$, $d_{ij}=(\tau e_\nu-\sigma e_\mu)/2$. The diagonal part of the contraction is $(J_{\mu\mu}+J_{\nu\nu})/4$. It contributes only $o(E)$. Indeed by exchanging the ordered pair it suffices to take $J_{\mu\mu}$ at $i$ on every pair. Replace it by a value omitting $i$ at cost $o(E)$. Since $a_i$ is conditionally centered, insert $Q_i$ on $a_j$. The difference of the full and opposite scalar rows of [the critical moments (2)](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion) is precisely $\sum_{j\ {\rm adjacent\ to}\ i} Q_i a_j$ with squared norm $o(E)$ after summation. This proves the cancellation.

For the off-diagonal part insert (3) and use the factor $-\sigma\tau J_{\mu\nu}/2$ of the contraction. Including the outer minus sign gives
$$
      -\tfrac1{12}\sum_{x,\mu\ne\nu,\sigma,\tau}
          \mathbb E\,u_{\mu\sigma}\cdot u_{\nu\tau} J_{\mu\nu}
                =-\tfrac13\sum_{x,\mu\ne\nu}
                            \mathbb E\,t_\mu\cdot t_\nu J_{\mu\nu}.
$$
Adding the three contributions proves (1).

