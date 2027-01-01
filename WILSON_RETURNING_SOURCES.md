# Restarting the radial walk at unused source factors

29 December 2026 (New York) · Proof for review · [Odd electric energies](WILSON_ODD_RADIAL_ENERGY.md) · [Crossing with two factors](WILSON_RADIAL_WALK.md) · [Signed fields](WILSON_RADIAL_TWIST_COMPARISON.md) · [Checks](scripts/wilson_returning_source_checks.py)

## 1. The two planes

Use $x$ as the transfer direction in [the radial expansion](WILSON_RADIAL_WALK.md). The three directions transverse to $x$ are now $t,y,z$, with periods $2T,L_y,L_z$. Keep all periods even and at least six. Take limits in $T$ only, at fixed $L_x,L_y,L_z$. Call $t=0$ the lower plane and $t=T$ the upper plane. Use the ordinary law or the signed coefficients of [the comparison](WILSON_RADIAL_TWIST_COMPARISON.md#1-coefficients). In both cases divide by the **ordinary** partition function.

Consider an insertion which is a fixed monomial in real link coordinates on the two planes, using the $x,y,z$ directions. On each of $k$ selected $x$ crossings spaced at least two apart cyclically, suppose the lower plane carries an odd number of factors on the links pointing along $x$, counted with multiplicity. Upper factors can be arbitrary. Then the absolute normalized integral is at most
$$
                       C\exp(-k\theta T),                            \tag{1}
$$
where $\theta$ is from [the walk table](WILSON_WALK_CAPACITY.md#1-statement). The constant can depend on the monomial and the three fixed spatial periods, and is independent of $T$. In particular it need not be uniform in a degree cutoff.

## 2. The differentiated identity

For $u\in S^3$ put $J_{i_1\cdots i_p}(H)=\int u_{i_1}\cdots u_{i_p} e^{H\cdot u}\,du$. Differentiate [the sphere identity](WILSON_RADIAL_WALK.md#1-a-path-expansion-on-a-time-crossing) in all the indicated directions. With $I=(i_1,\ldots,i_p)$,
$$
 J_{iI}(H)
  =\frac14\int_0^1 4s^3\left[
       H_i s^p J_I(sH)
        +\sum_{\ell=1}^p\delta_{i i_\ell}s^{p-1}J_{I\setminus\ell}(sH)
       \right]\,ds .                                                \tag{2}
$$
The sum is empty at $p=0$. This identity is valid under arbitrary contractions of the index $i$ against a fixed real vector.

On a chosen crossing, take one lower factor as the moving occurrence, leaving all others passive. Use (2) at the current site with the passive occurrences there. The first term moves the occurrence to any one neighbor with the old coupling divided by four and an additional $s^p$. The second contracts the moving index with a passive occurrence and removes the pair. Both types of step multiply all incident couplings by $s$. After a contraction choose another unused lower occurrence in a fixed order and restart. Only original passive occurrences are ever available for the sum in (2).

Stop at the first visit to the entire upper plane, before any expansion there, or after $m_0$ moves in total. Every contraction before stopping uses a lower passive occurrence. Each completed path below the upper plane has consumed exactly two lower occurrences, even for a contraction without moving. Thus the odd count prevents exhaustion. There are at most $(D+1)/2$ paths for $D$ initial lower occurrences. A new moving index after a restart again begins at the lower plane.

Transport along a step is a real orthogonal transformation on the moving vector. A contraction evaluates this transported component against a coordinate vector. For fixed paths and contraction choices all these factors have absolute value at most one at unit link inputs. They remain multilinear in any spatial link variables occurring just once in the entire insertion. This follows also by writing the product along each path, with the transported index evaluated either on a final link or on the coordinate at a pairing.

## 3. Prices use total counts on a crossing

Let $n_u$ count **all** moves out of site $u$ on a crossing. At move $i$ out of $u$, let $p$ be the passive count there and $a$ the number of later arrivals there, counting across restarts. Then
$$
                        n_u-i\le p+a .
$$
Every later departure either uses an arrival or begins a new path from one of the $p$ passive occurrences. Its incoming resource is used only once. Hence the draw at move $i$ has exponent at least $3+p+(n_u-i)+a\ge3+2(n_u-i)$ after including the density, the factor in (2) and the later couplings. Dropping extra powers increases the upper bound. On contraction draws drop the $1/4$, the extra powers and any later weakening they induce when bounding absolute step coefficients and the increasing $z$ terms of the partition comparison. Keep the probability densities. Consequently (3)–(5) of [the expansion](WILSON_RADIAL_WALK.md#2-price-for-repeated-visits) apply with the total counts.

Form $q_u$ by counting edges used exactly once **across all paths on this crossing**. Some such edges on the lower and upper planes could be in the initial monomial. After [the link selection](WILSON_PAIR_TILT.md#4-which-spatial-links-to-integrate) delete all provisional survivors on edges contained in either plane. This loses at most $4L_y L_z$ units of exponent per crossing. Indeed only $y,z$ edges are contained and deletion never creates a conflict. The other marked spatial links are still multilinear. This costs at most $c^{-4L_yL_z}$, independent of $T$. We obtain, up to that constant, the weight
$$
                 w_{\rm list}=\prod_u V_{n_u}(B)c^{h(q_u)}.          \tag{3}
$$
The sign choice in the selection argument can still be shared across all chosen crossings.

## 4. Inserting short connectors

Use fixed shortest paths inside the lower plane to join successive walks in the list. If the original total length was $m$, the joined walk $v$ has length $m+\ell$ with
$$
              0\le\ell\le K=D(L_y+L_z).
$$
Its lifted $t$ displacement is unchanged. In particular a list reaching the upper plane has absolute displacement at least $T$. If $l$ connector departures were added at a site with $n$ moves, then by (5) of the expansion
$$
       \frac{V_n(B)}{V_{n+l}(B)}
       \le z(B)^3(2/B)^l\frac{(n+l+1)!}{(n+1)!}
       \le z(B)^3(2/B)^l(m+K+1)^l \quad(l>0).                       \tag{4}
$$
For $l=0$ use one. The incidence credit can change only at the ends of added edges and lies in $[0,1]$. This gives
$$
                  w_{\rm list}\le C_1 (m+K+1)^K w(v).
$$
At fixed joined walk, the positions of the finitely many cuts and connector lengths, together with the labels of the original chosen occurrences, recover the list. For fixed $D,K$ their number is bounded by $C_2(m+K+1)^{2D+2}$, allowing empty paths and empty connectors. This comparison needs no bound on the typical number of returns to a site.

By the fixed-length inequality (2) of [the walk sum](WILSON_WALK_CAPACITY.md#1-statement), summed for both tilts, the total for lists of $m$ moves reaching the upper plane is bounded by
$$
             C_3(m+K+1)^{K+2D+2}\rho^m e^{-\theta T}.                \tag{5}
$$
Indeed the extra $\ell$ takes at most $K+1$ values and $\rho^{m+\ell}\le\rho^m$. If the list stops at the cutoff without hitting the upper plane, omit the last exponential and put $m=m_0$. The first series is summable and the second bound tends to zero. Taking the product across finitely many crossings and sending the cutoff to infinity proves (1). In this argument the exponential tilt is needed only on the final joined walk. No positivity assumption about individual signed monomials has been used.

