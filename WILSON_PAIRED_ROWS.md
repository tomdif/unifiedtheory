# The paired 79-path score with ordered and random starts

24 December 2026 AST · Numerical controls only · [Kernel audit](WILSON_SYM27_KERNEL_AUDIT.md) · [Ward comparison](WILSON_SCORE_WARD.md) · [Weak pins](WILSON_PIN_ORBITS.md)

## 1. What was measured

I repeated the flat test suggested by [Route D Wave 28, §2.2](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE28_PILLAR4_SYM27_WEIGHTED_EXIT_0649_AND_SQUARE_TUBE.md) at $8^4\to4^4$, $b_0=2.30$, $\alpha=0.40$, $\kappa=0.92$. This implementation evaluates each of the 79 matched paths explicitly and uses the ordinary orthogonal group for the disconnected control. Wave 28 used 343 independently paired paths and quaternionic reflection products. Route D now records this distinction in Patch D28-3. Initial conditions and score estimators also differ, so a difference between results cannot be assigned to any one change.

Use an independent Wilson single-link heat proposal and accept according to the change in the pin factors. In a second experiment, after each sweep update all retained gauge orbits, then one central cut per direction, and additionally propose a unit flux change every fourth sweep in the circle and orthogonal controls. There are eight independent pseudorandom chains per group, kernel and start, 96 in all. Each has 320 warmup sweeps, then 200 observations spaced by two sweeps. Ordered means all fine links start at identity and random means independent Haar.

The table uses the first two ordered chains *of each sampler and group* to fix signs. Average the training entries over signed hypercubic symmetries before taking signs. These fixed signs are the same for both starts within the sampler. Apply them to the last six chains of each start. $h$ is the scalar diagonal of the action Hessian. $S_0,S_e,S_c$ are linear tests of the off-diagonal row, respectively with weights $1,\exp(d/4),\cosh(d/2)$. Distance $d$ is one plus the shortest endpoint distance on distinct links. Entries show means and standard errors across six test chains, conditional on the signs. The final column is the change in $S_c$ from the first half of measurements to the second within those chains.

| Sampler | Group | Start | $3h$ | $S_0$ | $S_e$ | $S_c$ | Change in $S_c$ |
|---|---|---|---:|---:|---:|---:|---:|
| Single link | SU(2) | ordered | .475 ± .016 | .766 ± .034 | 1.323 ± .062 | 1.423 ± .068 | −.176 ± .224 |
| | SU(2) | random | .494 ± .030 | .824 ± .049 | 1.441 ± .090 | 1.565 ± .105 | .290 ± .229 |
| | U(1) | ordered | 1.700 ± .004 | 3.253 ± .095 | 6.100 ± .304 | 7.153 ± .534 | −.794 ± .415 |
| | U(1) | random | 1.376 ± .083 | 1.536 ± .398 | .999 ± 1.153 | −1.819 ± 1.980 | .424 ± .865 |
| | O(2) | ordered | 1.696 ± .004 | 3.289 ± .074 | 6.227 ± .225 | 7.426 ± .374 | −.341 ± .839 |
| | O(2) | random | .256 ± .036 | .327 ± .064 | .496 ± .135 | .451 ± .193 | −.209 ± .338 |
| With orbit moves | SU(2) | ordered | .497 ± .017 | .828 ± .032 | 1.463 ± .067 | 1.618 ± .098 | −.120 ± .107 |
| | SU(2) | random | .503 ± .018 | .823 ± .037 | 1.439 ± .072 | 1.575 ± .092 | .236 ± .144 |
| | U(1) | ordered | 1.700 ± .004 | 3.356 ± .032 | 6.559 ± .109 | 8.188 ± .221 | −.058 ± .286 |
| | U(1) | random | 1.699 ± .002 | 3.251 ± .030 | 6.179 ± .094 | 7.462 ± .188 | −.364 ± .240 |
| | O(2) | ordered | 1.660 ± .003 | 3.178 ± .042 | 6.030 ± .140 | 7.242 ± .259 | .236 ± .261 |
| | O(2) | random | 1.345 ± .158 | 4.822 ± 1.349 | 12.368 ± 4.814 | 19.290 ± 8.894 | .160 ± .748 |

The two SU(2) starts with orbit moves agree to this resolution. Each fixed sign functional at its population means tests the row from **below**. The errors above do not cover equilibration, sign uncertainty, model changes or implementation errors. A sample test can even be negative. Neither a uniform upper bound of 2.370 for SU(2) nor the conditional fine-field estimate follows. The SU(2) sufficient threshold is not a theorem for either control group.

## 2. A persistent sector diagnostic

The orthogonal polar output has zero rotational components on a reflection. This records every coarse determinant sign. Multiply these signs around each elementary square and each straight noncontractible line at every observation. The last column counts chains in which *every* measured straight-line product was $+1$.

| O(2) sampler | Start | Fine plaquette | Reflected pins | Negative coarse squares | All positive line products |
|---|---|---:|---:|---:|---:|
| Single link | ordered | .88396 | 0 | 0 | 8/8 |
| Single link | random | .88024 | .47874 | .01067 | 1/8 |
| With orbit moves | ordered | .88391 | .01778 | 0 | 8/8 |
| With orbit moves | random | .87999 | .10876 | .01438 | 2/8 |

The distinction is present even among chains with no recorded negative square. For instance in the second sampler, random run 3 has line products $(+1,+1,-1,-1)$ throughout, while runs 9 and 15 have only positive line products. Vertex gauge moves preserve the line products. Any center cut in the real orthogonal group also preserves them because $-I$ has positive determinant. The added flux proposal uses rotations. Single-link steps alone can change the determinant topology among these updates. The results do not determine the equilibrium sector weights. Changing to signs learned from the random starts changes the last row's $S_c$ to $-3.733\pm5.099$. This is one reason a small signed row in short runs is inconclusive.

## 3. Implementation and replay

The [C++ sampler](scripts/wilson_paired_sampler.cpp) uses the draws in [the corner code](scripts/wilson_corner_sampler.cpp). The fine action is linear in a single link at fixed neighbors, so its heat proposal cancels the Wilson part of the Metropolis ratio. For the orthogonal group represent the real map by $z\mapsto a z+b\bar z$. Exactly one coefficient has unit norm and the other vanishes. The heat bath on the union of the two circles chooses the component with weights $I_0$ of the two corresponding field lengths. The orthogonal polar map keeps the larger of the two complex norms and normalizes it. Ties use the rotational component. At a retained site a gauge rotation acts on every outgoing pin on the left and on incoming pins by its inverse on the right. Thus the logarithmic orbit density is linear in that group element, with the fine Wilson action invariant. For a central cut the transverse connector contributions cancel and the longitudinal words crossing the cut acquire a single central multiplier. In the Abelian flux test the sign of the proposed flux is chosen symmetrically. In the disconnected case the rotation frame is determined by determinants along a fixed tree and therefore unchanged by the proposal. Opposite proposals are measure-preserving inverses. The full action change is recomputed. Only one U(1) proposal and no O(2) proposal of this type was accepted across the extended runs.

Each coarse mean sums 79 paths of total mass one. The sampler checks for repeated fine links in each word, bounds the number of touched entries and compares updated means with direct sums. The maximum discrepancies at the performed cache and orbit checks were below $4\cdot10^{-14}$. These are floating-point checks. At the flat target imaginary means vanish in equilibrium by conjugation or complex conjugation. The analyzer uses this identity and Fourier translation averages to form
$$
       H_{ef}=\delta_{ef}\kappa\,\mathbb E B_{e,0}
         -\frac{\kappa^2}{k}\mathbb E(Y_e\cdot Y_f).
$$
Here $k=3$ for SU(2) and one otherwise, $Y$ consists of the tangent components, and a reflection contributes zero to both $B_{e,0}$ and $Y_e$. Averaging over signs and coordinate permutations reverses a tangent when its link is reversed. The analysis also reports ungrouped training signs, independent training within each start, Ward residuals and all half-chain changes.

[Single-link data](data/wilson_paired_rows.npz) · [Summary](data/wilson_paired_rows.json) · [Extended data](data/wilson_paired_orbits.npz) · [Summary](data/wilson_paired_orbits.json)

The compressed files retain both half-chain Hessian estimates and per-observation diagnostics. From the repository root replay both summaries with

~~~sh
python3 -B scripts/wilson_paired_rows.py
python3 -B scripts/wilson_paired_rows.py --orbit
~~~

To generate the raw measurements, compile the C++ file with clang++ -O3 -std=c++17 and use the two seed sequences in the [analyzer](scripts/wilson_paired_rows.py) in separate directories. Pass the matching directory and flag to the analyzer. Floating-point implementations need not yield identical random histories across platforms.
