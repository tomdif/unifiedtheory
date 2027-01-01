# Which sym27 map was measured in Wave 28?

24 December 2026 AST · [Route D Wave 28](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE28_PILLAR4_SYM27_WEIGHTED_EXIT_0649_AND_SQUARE_TUBE.md) · [Source](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave28_sym27_0649_and_square_tube.py#L413) · [Replay](scripts/wilson_sym27_kernel_audit.py) · [Rational values](data/wilson_sym27_kernel_audit.json)

## 1. Two different projections

The Monte Carlo part of W28-2B is described as using the exact 79-path map of the [sym27 flip example](WILSON_SYM27_FLIP.md). The two maps give **opposite normalized outputs** on a field in that example.

Fix one of the 27 offsets, of weight $2^{-3-k}$ when it has $k$ nonzero coordinates, and let $p$ range over the $k!$ orders of its signed steps. Write $A_p,C_p$ for the transverse connectors from opposite ends of the target, both pointing outward, and $L$ for the displaced longitudinal double. The [original 79 paths](scripts/wilson_sym27_flip.py#L19) and [Wave 28 code](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave28_sym27_0649_and_square_tube.py#L462) respectively use
$$
             \frac1{k!}\sum_p A_p L C_p^{-1},
       \qquad
             \left(\frac1{k!}\sum_p A_p\right)
              L\left(\frac1{k!}\sum_q C_q^{-1}\right).
$$
The functions for the two connectors tabulate the averages separately. This produces $1+6+12\cdot4+8\cdot36=343$ paths. It applies also to the [circle implementation](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave28_sym27_0649_and_square_tube.py#L549). Equal marginal distributions preserve the derivative at the identity, hence the linear Bloch calculation is unaffected. Agreement of a cached update with a full recomputation of the same map cannot distinguish these rules.

Take the two stars of the flip example. The signed first step is the same at each end for the paired rule. Under independent orders the two first steps agree in axis with probability $1/k$, and the signs on distinct axes have zero product on average. The real means, with the imaginary parts cancelling, are
$$
       M_{79}=(7c^2-3)/4,\qquad
       M_{343}=(71c^2-23)/48 .
$$
Indeed the total weights for $k=1,2,3$ are $3/8,3/8,1/8$ and the conditional real average under independent orders is $c^2-(1-c^2)/k$. At $c=13/20$ the means are $-17/1600$ and $933/6400$. The live Wave 28 functions on $8^4$ return $+1$ up to roundoff for both $SU(2)$ and $U(1)$. On 12 additional noncommuting examples the largest norm errors against the direct sums over 79 and 343 paths were respectively $0.48837$ and $9.44\cdot10^{-16}$.

**The switch at penalty 18 survives this change.** At $c=14/25$ both means are strictly negative. The other links see at most one star endpoint, so both definitions have the same other pin costs. Their common action is
$$
 \frac{16896}{625}+
 216\left(1-\frac{a}{\sqrt{a^2+(1-c^2)/64}}\right)<30<36,\qquad
 a=(14+34c)/48 .
$$
The checker verifies this by rational squaring. This is an existence statement. A measured flip Hessian alone does not identify a transition into this particular configuration or identify the global minimizers.

## 2. The disconnected group in the program

The [multiplication routine](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave28_sym27_0649_and_square_tube.py#L360) and the two circles allowed by the projector and heat bath implement the subgroup
$$
            \{e^{k\theta}\}\ \cup\ \{e^{k\theta} i\}
              \ \subset SU(2),\qquad i^2=k^2=-1,\quad ik=-ki.
$$
This is the quaternionic $\mathrm{Pin}(2)$. Every element outside the identity component squares to $-1$. In $O(2)$ every reflection squares to $+1$. The discrepancy reaches the plaquette Boltzmann factor. With the two positively traversed links in a square both equal to the same reflection representative and the other two identity, the real parts are $-1$ for the quaternion product and $+1$ for the ordinary orthogonal product. This matters in both the pinned test and the [tube control](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave28_sym27_0649_and_square_tube.py#L932).

For a genuine $O(2)$ simulation use $(z,\sigma)$ with $|z|=1$, $\sigma=\pm1$, product $(z w^\sigma,\sigma\tau)$ and inverse $(z^{-\sigma},\sigma)$. The Wilson term is the real part of the rotation coefficient, zero for a reflection. The reflection component of the matrix average still transforms appropriately when projected to the winning circle. Also a rotation's sine is odd under conjugation by a reflection. Correlations of sines at distinct base vertices vanish after local gauge averaging for the full disconnected law. This is relevant to the use of an untransported imaginary trace component in the tube diagnostic.

## 3. Scope and checks

Run the exact two-star calculation with the first command. The second command additionally extracts the named path routines from the Wave 28 file without executing its Monte Carlo driver and compares their outputs with independent enumeration. It uses NumPy.

~~~sh
python3 -I -S -B scripts/wilson_sym27_kernel_audit.py
python3 -B scripts/wilson_sym27_kernel_audit.py --live
~~~

These findings leave the algebraic path count and the Bloch derivative intact. The finite-strength numbers for W28-2B should be labeled with the map and group used. Transferring its threshold measurements to the paired map requires a new calculation. In particular the conditional or analytic spin-foam estimates are separate from this implementation question.

