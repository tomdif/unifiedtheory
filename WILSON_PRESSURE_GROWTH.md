# Continuing the pressure certificate to arbitrary spatial periods

26 December 2026 (New York) · Proof for review · [Pressure certificate](WILSON_PRESSURE_PROGRAM.md) · [Interval continuation](scripts/wilson_pressure_growth.py) · [Record](data/wilson_pressure_growth.json)

## 1. Result

In the setting of the pressure certificate, assume the positive integer transfers and the same symmetry of log partition per site on **all** rectangles. Write $U(t;c)=\operatorname{Tr}(Q_c^t)-1$ with all sectors present. Then the indicated input at just one cube implies
$$
   U(t;c)\le e^{-gt}\quad\text{for }t\ge200,\quad
                    6\le c_i\le 2t .                               \tag{1}
$$

| Upper bound on $U(4;6^3)$ | Direct rate through the finite range | Rate after tail reserve | Usable $g$ |
|---:|---:|---:|---:|
| .01050000 | .01249707 | .01106585 | .0110 |
| .01043000 | .02595393 | .02372655 | .0237 |
| .01020000 | .05663431 | .05329191 | .0532 |
| .00923402 | .13953171 | .13451404 | .1345 |

Fixing the spatial periods and sending $t$ to infinity gives a gap at least $g$ on **every** such spatial rectangle, without an aspect restriction. For the Wilson action the [infinite-volume argument](WILSON_INFINITE_TRANSFER.md#3-passing-to-infinite-volume) then gives the corresponding correlation bound and lattice spectral exclusion on periodic limits.

At $b_W=1.020$ the [parallel contacts calculation](WILSON_PARALLEL_CONTACTS.md#8-the-fourth-moment-and-propagation) gives the third input. The fourth uses the smaller input reported by [Route A MH1K, Tier 3](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1K_PURE_WILSON_1020_CLOSURE.md). Use the upper bound $.00923402$ since $.30999^4<.00923402$. These applications take their respective estimates on the six-cube as hypotheses. The new comparison is independent of their feature accounting and improves the propagation even using only the third input. Units in (1) are inverse lattice steps at fixed action. A positive rate from this calculation alone does not control a sequence of refining actions.

## 2. Updating at clock ten

Use the clock parameter, binary comparison and clipping convention of [§3 of the certificate](WILSON_PRESSURE_PROGRAM.md#3-getting-each-cap-in-the-witness). Below $z$ denotes the parameter in $h_{s/t}(z)$ itself, so $z/t$ is the rate. Up to time ten use the [six-cube argument](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail), with the exact two-interval gains and bisections of [the spatial comparison](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side).

For clarity, the nominal sides at times $5,6,7,8,9,10$ are $8,9,11,13,14,16$. The first step to eight uses the direct fourth-moment bound on the first change. At each clock $6\le t$ before the stopping value in §3, to bound a full change $s\to k$ apply equation (6) there three times, with the two spectators $(s,s),(k,s),(k,k)$ in succession. Its saved input at side $t$ is a cube bound at the old clock when that side was reached. The checker saves intermediate lengths crossed in one jump using three plain changes to that intermediate length. The new endpoint of the jump gets the actual comparison. Lifting the order to the reached length is allowed by the binary comparison.

For a clipped target with an already frozen side, at most two changes are needed. If no side is frozen and the triple clips at this step, one change has length at most $k-1$. The routine *partial* takes the minimum of the resulting lower parameters, checking all three positions when necessary. The plain rule is monotone in the growth length and incoming parameter. This suffices to bound every such target even when clipping occurred earlier.

The new full-cube bound is inserted once. At time nine and side sixteen put $J_*$ equal to the relevant bound in the pressure certificate. There
$$
 H_{16/9}(9)\le (16/9)J_* .
$$
Invert this at order $16/9$ and multiply the lower parameter by $10/9$ on moving to clock ten and order $16/10$. **Only the full $16^3$ triple receives this improvement.** At time ten distinguish the target lengths as follows.

* If all are at least sixteen, use the improvement. Apply the full comparison for a full next jump and the plain clipping check for a partial jump.
* If one is below sixteen, use the lower parameter from *partial* at the preceding change $14\to16$, after advancing time. At least one axis stays frozen, so two full plain changes suffice.

Both partial cases give a stronger parameter than the full change. The two branches therefore rejoin at time eleven. In computing the later gain at $t=16$ the saved earlier result for the sixteen-cube can still be the ordinary pre-improvement comparison.

## 3. Endpoints and passage to infinity

Use $k=\min(\max(s+1,\mathrm{round}(r(t+1))),t+1+D)$ after time nine. Ties in rounding go to the even integer. Stop using the gains at $t=t_*$, retaining the three plain changes thereafter. At $t=L-1$ override the next side by $2L$.

| Input in $10^{-8}$ | $r$ | $D$ | $t_*$ | $L$ |
|---:|---:|---:|---:|---:|
| 1050000 | 1.63 | 10000 | 130 | 2100 |
| 1043000 | 1.61 | 10000 | 130 | 1350 |
| 1020000 | 1.57 | 100 | 90 | 900 |
| 923402 | 1.53 | 44 | 56 | 600 |

For each $200\le T<L$ take a separate plain branch from clock $T-1$ to side $2T$, then increase the clock to $T$. The lower rate on these branches gives the second column of the first table. At $t=L$, subtract $3.003/(L-1)$ from $z_L/L$. The checker verifies both $z_L>15$ and that the reserved rate times $L$ exceeds fifteen. With the actual side $2L$ the [infinite comparison](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) applies. Its per-step rate loss of at most $3.003/t^2$ is covered by the decrease of the reserve. Clipping continues as before. This proves (1).

The [checker](scripts/wilson_pressure_growth.py) imports the original interval functions for single-side changes. It reconstructs all four finite pressure certificates before using their upper bounds. Both 160-bit and 256-bit calculations give the same displayed records, rounded down for rates. The argument uses no approximation of a noninteger clock by a finite lattice trace.
