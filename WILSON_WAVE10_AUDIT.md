# What the Wave 10 Lean replay establishes

Lean 4.28.0 checked **401 public theorem declarations in the Gemini Wave 10 snapshot** across 25,653 lines in 17 files. A separate check of the later B0820 header adds **9**, bringing the total to **410** across 25,783 lines in 18 files. The results include exact inequalities, a lattice counterexample and conditional implications. Establishing a continuum Yang–Mills mass gap still requires proof of the missing analytic and physical inputs.

[Replay script](scripts/check_wilson_wave10.py) · [Source hashes, theorem names and axiom reports](data/wilson_wave10_lean.json) · [Route F sources](mass_gap_swarm_20261221/route_f_formal_comp) · [Route C headers](mass_gap_swarm_20261221/route_c_crossover)

Two separate calculations build on the same ideas. The [finite star comparison](WILSON_STAR_GAP.md) gives a direct transfer gap of $0.075$ through $\beta=0.422$ on spatial sides at least 4099. The [proposed $0.820$ extension](WILSON_SWARM_820.md) would give $0.021$ per tick from $U(4;5,5,5)\le0.003063$. The starting trace estimate remains open. The proofs and numerical checks for these conclusions are separate from the declaration count.

## Accounting and reproducibility

| Cohort | Files | Local theorems | Imported reports excluded |
|---|---:|---:|---:|
| Route F through Wave 10, including `SwarmWave10AD` and `SwarmWave10BC` | 14 | 384 | 0 |
| Route C B0815, B0817 and B0819 | 3 | 3 + 4 + 10 | 10 |
| Later Route C B0820, namespace `Wave11StrongB0820` | 1 | 9 | 5 |
| Combined | 18 | 410 | 15 |

Each counted declaration has a matching `#print axioms` report in its own file. The 425 reports include five [shifted resolvent](UnifiedTheory/Audit/WilsonShiftedResolvent.lean) results printed by each of B0817, B0819 and B0820. Those repeated imports, private helpers and declarations in the support modules do not increase the count. Of the 410 local theorems, 408 reported `propext`, `Classical.choice` and `Quot.sound`. The other two, `f2_symplectic_no_3d_isotropic` and `routeC_thmW10_1_spanning_forest_gauge_bijection`, reported `propext` and `Quot.sound`. None reported `sorryAx` or an additional axiom. Hypotheses in a theorem's type still have to be satisfied when applying it.

The initial record uses the successful runs of all 18 files under `lake env` with `lean -j2`. We checked that each compiled copy matched its source byte for byte, its final exit code was zero and its log covered exactly the expected qualified names. B0820 was rerun after an earlier failed draft. Only the corrected source and successful log enter the record. The report hashes use sorted names and axiom lists so line wrapping has no effect.

From the repository root, with the pinned Lake dependencies available and the companion Wilson checkout alongside this repository, run

```sh
python3 scripts/check_wilson_wave10.py --sources-only
python3 scripts/check_wilson_wave10.py
```

The first command checks hashes and declarations only. The second compiles fresh copies of the seven companion `fourlink/Rect*.lean` modules used for B0815, the two local audit modules and all 18 targets in a temporary directory. It checks the emitted names and axiom sets and compares the results with the saved record. Pass `--source /path/to/physical` to change the companion location from `../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical`. Use `--write` only to refresh the record after a full successful compile. The file list is explicit so that new waves stay separate.

## How far the results go

* **Single-star comparison.** In [SwarmWave10BC](mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave10BC.lean#L931), `routeB_thmW10_1C_break_haar_wall_at_04177` proves at the exact point $b=4177/10000$ that $1<\mathrm{alphaInfW9}(b)$ and $\mathrm{alphaInfSingleStar}(b)<1$. The theorem compares two defined scalar formulas. Applying the second formula to a Wilson transfer requires the conditional star estimates, the treatment of deleted links and repeated visits, the passage to finite tubes and the transfer argument. An upper bound above one for the old comparison says nothing about whether the physical gap closes. See the [finite tube comparison](WILSON_LINK_DIAMETER.md) for the underlying geometry.
* **A configuration with zero staple field.** The [three Ustar results](mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave10BC.lean#L1191) give a four-periodic sign field on the integer lattice, a plaquette sign $(-1)^{x_\mu+x_\nu}$ for distinct directions and pairwise cancellation of forward and backward staples at every edge. Interpreting the signs as central elements $\pm I$ gives the example on tori with each side divisible by four. This rules out a uniform strictly positive pointwise lower bound on staple magnitude. It gives no estimate of the probability of small fields.
* **Forest and gauge arguments.** The [gauge bijection](mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave10BC.lean#L1925) takes a supplied vertex frame $g:V\to G$ and proves invertibility and conjugation of closed four-edge products. The [factorization theorem](mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave10BC.lean#L1863) concerns finite groups with specified bijections and invariance hypotheses. Choosing a spanning forest, constructing frames from its link variables and proving the corresponding Haar integral identity for continuous $SU(2)$ require separate arguments.
* **Cube polynomial.** For the [specified degree-eight polynomial](mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave10BC.lean#L2123), Lean checks $P_{\rm full}(1)=532957$, an upper bound $x/P_{\rm full}(x)<0.005675$ for every $x\ge0$ and a witness above $0.005674$ at $x=0.018949$. The coefficients are hard-coded. Deriving them by geometric enumeration and translating the scalar ceiling into an activity or bare coupling bound are outside this theorem.
* **Strong coupling headers.** [B0815](mass_gap_swarm_20261221/route_c_crossover/CheckWilsonStrongB0815.lean#L83) uses an abstract periodic family and a supplied fourth-moment bound $2416/10^6$ on the side-five cube. B0817 and B0819 include tail inductions from given data. The later [B0820](mass_gap_swarm_20261221/route_c_crossover/CheckWilsonStrongB0820.lean) result `tail_820` takes any real sequence $z$ with $z(359)/359\ge0.021+3.06/358$. For $j\ge359$ and $z(j)\ge6$ it assumes $z(j+1)/(j+1)\ge z(j)/j-3.06/j^2$. It concludes $z(n)/n\ge0.021+3.06/(n-1)$ for every $n\ge359$. Identifying the sequence for the Wilson model and verifying its starting value and recursion remain separate from this induction. The Lean replay does not run the numerical witness generators.
