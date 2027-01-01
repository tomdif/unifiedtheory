# A forced discrepancy between paths to neighboring sites

28 December 2026 · Analytic argument for review · [Application to the force correction](WILSON_SINGLE_PATH_OBSTRUCTION.md) · [Finite checks](scripts/wilson_path_rigidity_checks.py)

## 1. Many edges have long comparison loops

On a four-dimensional rectangular torus with all periods greater than $10r$, $r$ a large integer, use coordinates centered at a marked site. To each site $y$ in the positive box $[r,2r]^4$ assign a deterministic path $P_y$ from the marked site to $y$. Assume each path uses any given unoriented link at most once. They may intersect each other arbitrarily, leave the box or wind around the torus. For an edge $l=(y,z)$ in the box let
$$
                   H_l=P_y\,U_l\,P_z^{-1}                            \tag{1}
$$
denote both the comparison walk and its holonomy, with paths also used for their link products.

For at least $c r^3$ edges of positive orientation 1 or 2 in the box, (1) contains at least $c\sqrt r$ distinct links that occur **exactly once**. The absolute constant $c>0$ is independent of all path choices.

To prove this, use chains with coefficients modulo two. Let $s=\lfloor r/3\rfloor$. Take every translate inside the box of the boundary of a square of side $s$ in plane $12$. For one such square, sum the comparison cycles of its $4s$ edges. Every path from the marked site is counted twice and cancels. The sum is the square boundary.

Every two-chain filling this boundary has at least $s^2$ plaquettes. Project to the first two periodic coordinates, sending the other face types to zero. This commutes with boundary since collapsed sides cancel. In the two-dimensional torus any chain with that boundary differs from the square by either no faces or all faces, since a cycle has equal coefficients on neighboring faces. The complement is larger, and projection cannot increase size.

On the other hand any modulo-two one-cycle with $m$ edges fewer than the shortest period can be filled with at most $m^2$ faces. Split the even-degree graph into closed walks using each edge once. Each lifts to a closed walk since it is shorter than the period. Interchange adjacent steps on different axes to group by axis. Each interchange costs one elementary face, and after grouping each axis cancels by immediate reversals. The sum of squared lengths is at most $m^2$.

Consequently at least one comparison cycle of the square has at least $\sqrt{s}/2$ edges after modulo-two cancellation. Otherwise summing the small fillings would cost strictly less than $4s(\sqrt s/2)^2=s^2$. Apart from the distinguished edge $l$, an odd multiplicity in the comparison walk must be one by the path assumption. This leaves at least $\sqrt{s}/2-1$ single occurrences. There are at least $c_1 r^4$ translated squares and each fixed edge belongs to at most $2s$ of their boundaries. This proves the count.

## 2. Conditional adjoint contraction uniformly in the staples

Let one link have conditional tilt $a=\beta|\Sigma|\le6\beta$ about a unit pole $m$. Write $U=q m$, $q=(t,x)$ real plus imaginary. Its conditional density is proportional to $e^{at}$ on the round sphere. The conditional expectation of $\operatorname{Ad}_q$ is a scalar times identity, by conjugation symmetry. By taking its trace this scalar is
$$
                h(a)=1-\tfrac43 \mathbb E_a(1-t^2).
$$
In particular $h\ge-1/3$. Also $\mathbb E_a(1-t^2)\ge c_2/(1+a)$. For example the density of $t$ is proportional to $e^{at}\sqrt{1-t^2}$ on $[-1,1]$. For $a\ge2$ the interval $1-1/a\le t\le1-1/(2a)$ contributes at least $c_3 e^a a^{-3/2}$ to its normalizer, while the total is at most $C e^a a^{-3/2}$ by setting $u=a(1-t)$. On the indicated interval $1-t^2\ge1/(2a)$. For $0\le a\le2$ use the density ratio to Haar. Hence for either orientation of the link and $\beta\ge1$
$$
                 \|P_l\operatorname{Ad}_{U_l^{\pm1}}\|_{\rm op}
                                     \le 1-c_4/\beta .             \tag{2}
$$

For a comparison walk from §1, greedily select at least a nineteenth of its single occurrences so that no two share a plaquette, since the cofacial graph has maximum degree 18. Given the exterior these links are conditionally independent. Every selected matrix appears just once in the ordered adjoint product. All intervening factors are fixed rotations, so the operator norm of the conditional expectation of the product is at most
$$
                          \exp(-c_5\sqrt r/\beta).                  \tag{3}
$$
In particular no independence of the original two paths has been assumed.

## 3. Transfer to the squared color weight

Use the [critical triples](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs), or any $c_i$ with
$C=\sum_i\|c_i\|^2>0$ and $\sum_{i,k}\|Q_k c_i\|^2=o(C)$. Let $f_i$ satisfy $\sum_i\|f_i-c_i\|^2=o(C)$ and sample $(i,U)$ with weights $|f_i|^2/\sum_j\|f_j\|^2$. At each $i$ choose an edge uniformly from any prescribed nonempty list of the long comparison edges of §1. Choices of paths and lists may depend on $i$ but not the field. Write $\mathbb E_*$ for this sampling.

For each choice let $\mathcal K$ denote the selected separated links in §2. In the squared weight replace $c_i$ by $P_\mathcal K c_i$, integrating out $\mathcal K$. These conditional projections commute and
$$
      \|c_i-P_\mathcal K c_i\|^2
                      \le\sum_{k\in\mathcal K}\|Q_k c_i\|^2
                      \le\sum_k\|Q_k c_i\|^2 .
$$
The bound on the right is independent of the sampled edge. Averaging and summing over $i$, the total cost is $o(C)$. Cauchy–Schwarz on differences of squared densities shows the resulting normalized joint law differs in total variation by $o(1)$ from the law using $f_i$. Under the replaced weights (3) applies directly. Thus if $\sqrt r/\beta\to\infty$,
$$
  \boxed{\displaystyle
       \|\mathbb E_*\operatorname{Ad}_{H_l}\|_{\rm op}\to0,\qquad
       \mathbb E_*\|I-\operatorname{Ad}_{H_l}\|_{\rm HS}^2\to6 .}   \tag{4}
$$
Indeed for a three-dimensional rotation the squared distance in (4) is six minus twice its trace. The estimate concerns the selected set of edges of size of order at least $r^3$. It does not require a positive fraction of all $r^4$ sites to have a long comparison loop.
