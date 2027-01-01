# A bounded patch of the intermediate field with the same gap thresholds

27 December 2026 (New York) · Conditional result for review · [Fine box test](WILSON_LOCAL_CUBE_CRITERION.md) · [Transport](WILSON_POSTERIOR_DISSIPATION.md) · [Increasing boxes](WILSON_INCREASING_BOXES.md) · [Checks](WILSON_RAW_PIN_CHECKS.md)

## 1. A test on ordinary finite patch marginals

Keep [the box theorem's assumptions](WILSON_LOCAL_CUBE_CRITERION.md) and the [raw-pinning extension](WILSON_PINNED_WHITENING.md) on the actual history. Choose any one $n,\gamma$ in its table, including the mass examples. Fix integer $L>0$ and centers $Li$, $i\in V=\{0,\ldots,n-1\}^4$. For each sufficiently high intermediate level $h<N$ define
$$
        r_h=L\left(\tfrac34-\frac1{16(h+1)}\right),\qquad
        \delta_h=\frac{L}{1000(h+1)^2}.
$$
Use the patch $C=[-L,nL]^4$ of the **actual** field $Y=U_h$. This is a physical cube of side $(n+1)L$ with a fixed integer center grid, regardless of the volume or finest cutoff. Use just the law of its $h$-links, located by starting site. For $i\in V$ take the residual $D_i^{[h]}$ after predicting from all the other patch links outside the closed box about $Li$ of radius $r_h$. Define
$$
  K_h=\sum_{i\in V}D_i^{[h]},\qquad
  e_h(P,N)=\sup_{|u|\le1}
          \{\gamma\langle u,K_h u\rangle-\|K_h u\|^2\},
$$
where $u$ is any real reading on this one patch. The sufficient **open Wilson estimate** is
$$
            \boxed{\displaystyle
        \liminf_{h\to\infty}
            \limsup_{P\to\infty}\limsup_{N\to\infty}e_h(P,N)=0 .}    \tag{1}
$$
Use the ordered extraction of the construction. All limits are along admissible sizes and depths. In particular each fixed $h$ test sees only finitely many group variables, even after refinement. There is no uniformity in exterior pin values and **no** requirement on a second spatial size. The conditional projections use only the specified patch. The field law itself is the sampled marginal from the full Wilson system. Its action need not be reflection positive.

Under (1) one gets exactly the mass conclusions of [the fine table](WILSON_LOCAL_CUBE_CRITERION.md#1-a-test-whose-support-stays-bounded-in-space-and-time). In particular, on a patch of side $33L$ with $32$ centers per axis,
$$
             \gamma=1/16\quad\Longrightarrow\quad
                      m_{\rm selected}\ge\log(1001/1000)/L .
$$
The hypothesis allows an arbitrarily sparse unbounded sequence of levels. A check at only one fixed intermediate cutoff would still leave an additive error.

## 2. Transferring on particular trajectories

Write $r_h^\pm=r_h\pm2\delta_h$. These intervals are strictly ordered with $r_h^+<r_{h+1}^-$. They lie between $2L/3$ and $3L/4$ for all sufficiently high $h$. In [the two-way map](WILSON_REVERSIBLE_POSTERIOR_MAP.md) take read radius $\delta_h$. Its local TV cost $\eta_h$ tends to zero uniformly in the finer levels and large volumes. To verify this when the radius shrinks, the step distances are of size $c_0\delta_h D_h\sqrt{D_{i-1}/D_h}$ and still dominate every polylogarithmic read radius. The sum of deterministic forward read radii is $O(\mathcal L_{b_h}/D_h)=o(\delta_h)$. The TV summation in [the circuit proof](WILSON_LOCAL_POSTERIOR_CIRCUIT.md#3-costs-across-the-entire-history) includes at most additional fixed polynomial factors in $d_i,D_{i-1}$ for raw pins. All are absorbed since $\delta_h D_h/b_h^{80}\gg \log D_h$ by $D_h\ge3^h$. The fixed patch contains the exterior plaquette collar and the needed map reads of all the $r_h^+$ boxes for sufficiently high levels.

Apply [the transport inequality (2)](WILSON_POSTERIOR_DISSIPATION.md#2-from-a-squared-norm-on-one-grid-to-the-other) at the specified patch. Its conclusion applies to arbitrary global fine readings. By translation invariance of the **fine** field it holds on all the required translated windows with the same error. We only have to make the sums of squared collar differences small for the readings used in the propagation proof.

Fix the distance $k$ for the two fine tests $f,g$ in [the box evolution](WILSON_BOX_PROPAGATION.md#1-the-evolution-on-the-original-field). Fix a large but finite active grid radius $M$. Use the list $J$ of all centers in the grid enlarged by $n+5$ steps. For each eligible $h$ consider the fine-field residual projections for the two radii $r_h^-,r_h^+$ at every $i\in J$. They form nested lists in a **single Hilbert space** at each fine mesh. For the outer radius use equal-rate heat on the active grid as in that proof, running for $0\le t\le 2\sqrt M$. For each translated window touching the gradients also use its own equal-rate heat after this first evolution, through an additional time $0\le u\le U$.

We explain how to obtain (4) in [the Fourier calculation](WILSON_BOX_MULTIPLIERS.md#2-application-to-a-local-dissipation-inequality) on the first evolutions for **every such window and both time orientations**, with any prescribed error $\zeta>0$.

1. The heat comparison (5) in [the increasing-box argument](WILSON_INCREASING_BOXES.md#3-local-heat-makes-the-required-weighted-comparison) has just two fixed coefficient lists for these orientations. Its input vectors have norm and sup norm at most two. Choose $U$ large, then $d>0$ small enough that the last two terms together cost at most $\zeta$ for both lists.
2. Choose the tolerance in (3) of that argument sufficiently small that the collar error in the transport bound costs less than $d/2$ on the indicated second evolutions when $\eta_h$ is sufficiently small. There are $n^4$ summands per window. This fixes a finite number $Q$ of levels sufficient for a common good index, depending on the fixed grid, readings' bounds and tolerances, independently of the fine Hilbert space. Use the initial vectors $f/2,g/2$.
3. By (1) choose $Q$ sufficiently high distinct fixed levels with all the required TV costs small and with the ordered upper limits of $e_h$ small enough for the remaining error, accounting for the sup norm factor four. On all sufficiently large periods and then all sufficiently deep meshes these finitely many upper bounds hold simultaneously. By (3) in the increasing-box argument there is at least one index on this list where all required squared collar differences are small, uniformly through both time ranges. Apply (2) in the transport proof at this index. It gives (4) in the increasing-box argument with the desired $d$ on every second evolution. Thus its (5) gives the required weighted inequalities.

The common index can depend on the mesh and the initial readings. It is fixed throughout the heat calculation. No statement is inferred about other readings for that index.

## 3. Removing the grid and taking the mass

Use any $x=e^s>1$ with $\Gamma_n(s)<\gamma$ from [the multiplier table](WILSON_BOX_MULTIPLIERS.md#3-the-numerical-certificates). In §2 take $\zeta=e^{-(2s+2)M}$. For each fixed $M$ the required conditions hold eventually in the ordered limits. Hence $M$ can tend to infinity sufficiently slowly. Explicitly one can impose the eventual conditions for successively larger finite initial segments of grid sizes, as well as $M\le P/(10L)$. When there are several admissible sizes select the largest one in the segment certified on that mesh. The choice does not depend on the particular tests until selecting a radius.

Now the remainder of [the weighted propagation proof](WILSON_BOX_PROPAGATION.md) applies verbatim with the uniform error $\zeta$. Its support bounds are uniform for the displayed range of radii. In particular nonneighbors still share no plaquette, and a radius-$L/8$ cube still fits inside the nearest update box since $L/2+L/8<2L/3$. Apply the fixed-box removal of the residual and the reflected measure argument there. This gives the claimed mass bound with the original constants. The local dissipation coefficient of the true patch marginal remains unproved.
