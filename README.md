# UnifiedTheory

Lean 4 formalization and numerical research on causal-order models, quantum
dynamics, geometry, and Yang–Mills theory.

**A physical theory of everything, a nontrivial continuum Yang–Mills theory,
and a physical Yang–Mills mass gap remain unproved.** Formal results establish
consequences of their definitions and hypotheses; names such as “capstone”,
“Standard Model”, or “complete synthesis” do not certify those physical targets.

Current review: **2026-11-09**. The research was published on `main` in
[PR #1](https://github.com/tomdif/unifiedtheory/pull/1). See [status](STATUS.md) and the
[remaining research obligations](TOE_COMPLETION_PLAN.md).

## Current work

| Area | Current result and boundary | Evidence |
|---|---|---|
| Wilson windows, 22 December 2026 | The [open time column](WILSON_MK_COLUMN.md) gives a lattice gap of at least $0.079$ through $b=0.4358$ without path inputs. It bounds the six signed changes by $0.492$ through $0.431$ at 64 ticks. The [bounded-score test](WILSON_WINDOW_GAUGE.md) leaves five changes open at $2.5$. | [Lean comparisons](UnifiedTheory/Audit/WilsonMkColumn.lean), [replay](scripts/wilson_mk_column.py), [reflection test](WILSON_WINDOW_REFLECTION.md) |
| Conditional Wilson gap, 22 December 2026 | The [original transfer calculation](WILSON_MK_STRONG.md) and [thermal refinement](WILSON_WINDOW_THERMAL.md) give a lattice gap of at least $0.14460107$ through $b=0.820007$ and $0.01303046$ through $0.82027$ under the Wave 11 path, projection, feature and numerical assumptions. Continuum scaling remains open. | [Thermal replay](scripts/wilson_window_thermal.py), [record](data/wilson_window_thermal.json) |
| Wilson decimation, 22 December 2026 | The [full character estimate](WILSON_MK_INTERVAL.md) covers eleven iterations for $0\le b\le2.5$. The [last three absolute changes](WILSON_MK_COMPARISON.md) of the normalized trace cost sum to less than $6.86\cdot10^{-23}$. Transferring the result to the original action at $2.5$ remains open. | [Direction of the comparison](WILSON_MK_DIRECTION.md), [signed window](WILSON_MK_WINDOW.md), [two windows](WILSON_MK_INTERPOLATION.md) |
| Wilson trace at one scale, 22 December 2026 | At any coupling the [aspect ratio criterion](WILSON_ASPECT_SEED.md) gives a lattice gap of at least $1/(25n)$ on spatial rectangles of sides at least $n$ from one small trace at $n$. Proving the trace bound at bounded physical size along refinement remains open. | [Interval replay](data/wilson_aspect_seed.json), [Lean comparisons](UnifiedTheory/Audit/WilsonAspectSeed.lean) |
| Wilson signals and conditioning, 22 December 2026 | Under the stated analytic inputs, [the low signed-energy fraction](WILSON_COLOR_CANCELLATION.md) vanishes for sums on $o(b^{4/5})$ overlapping faces. [A bound for one neighboring link](WILSON_CONDITIONAL_LINK.md) works with earlier observations in two geometries. [Many last links](WILSON_SAME_CUT.md) can be treated together with a bounded earlier trace. Collective information on the full cut remains open. | [Finite checks](data/wilson_conditional_link.json), [Lean identities](UnifiedTheory/Audit/WilsonConditionalLink.lean), [mask checks](data/wilson_same_cut.json) |
| Wilson cut information, 22 December 2026 | The [entropy comparison](WILSON_CUT_INFORMATION.md) reaches the sufficient bound for $b\le0.422$. At increasing coupling the [growing patch estimate](WILSON_PATCH_INFORMATION.md) controls an initial part of the information. The full continuum estimate remains open. | [Numerical checks](data/wilson_cut_information.json), [Lean comparisons](UnifiedTheory/Audit/WilsonCutInformation.lean), [wall information](WILSON_WALL_INFORMATION.md) |
| Wilson link observations, 22 December 2026 | [A bound on the exact purity shortfall](WILSON_LINK_REVEAL.md#10-a-direct-bound-on-the-purity-shortfall) controls the error from unmeasured high polynomial degrees. The required upper bound on the remaining one-link contributions is open. | [Restricted slabs](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs), [stationary test](WILSON_LINK_REVEAL.md#9-a-test-with-one-stationary-slab-and-no-distant-pin), [finite checks](data/wilson_link_reveal.json), [progress](WILSON_MASS_GAP_PROGRESS.md) |
| Wilson purity, 22 December 2026 | [A sharp transfer estimate](WILSON_PURITY_ANGLE.md) reduces the truncated purity needed to apply Gemini's Wave 11 pressure test. The required Wilson integral estimate remains open. | [Rational thresholds](data/wilson_purity_angle.json), [one-size test](WILSON_ENTROPY_SEED.md) |
| Wilson tests for low energies, 22 December 2026 | Under field and pressure assumptions, arbitrarily low positive energies imply [almost perfect agreement on a fair bit](WILSON_WALL_BIT.md). The [Wave 11 review](WILSON_WAVE11_REVIEW.md) identifies upper bounds missing from measured cut correlations. The continuum estimate remains open. | [Finite labels](WILSON_WALL_SAMPLING.md), [displacements](WILSON_WALL_SHIFT.md), [stationary pressure](WILSON_PRESSURE_WALL.md) |
| Wilson observations on spatial walls, 22 December 2026 | At logarithmic coupling, [the wall comparison](WILSON_WALL_STRIP.md) bounds the energy of states missed after hiding box interiors. A physical gap still needs control of the correlations seen on those walls. | [One-color estimate](WILSON_LOG_STRIP.md), [transfer audit](WILSON_TRANSFER_AUDIT.md), [pressure tests](WILSON_PRESSURE_SEARCH.md) |
| Wilson mass gap at physical scales, 22 December 2026 | Under the stated lower slope on the bare coefficient, [removing high total plaquette prices](WILSON_SLAB_TRUNCATION.md) changes the normalized transfer over a fixed physical time by a vanishing operator error. A [four-box test](WILSON_BUFFER_GAP.md) would give a physical gap if the needed correlations across open boxes can be controlled. This last estimate is open. | [Defect bounds](WILSON_RG_EXIT_AUDIT.md), [three periods](WILSON_PRESSURE_EXIT.md), [patch limitation](WILSON_PATCH_EXIT.md) |
| Wilson bounds from local heat baths, 22 December 2026 | The [conditional star comparison](WILSON_STAR_GAP.md) gives a lattice gap of at least $0.314$ for $0\le\beta\le0.4177$ on spatial sides at least 643 and $0.075$ through $\beta=0.422$ on sides at least 4099. At arbitrary coupling a local weighted rate $2/L^2$ on one [open patch](WILSON_PATCH_GAP.md) with $L\ge1000$ would imply a transfer gap $0.06/L$ on spatial sides at least $2L+4$. The local input along the refining sequence is open. | [Finite matrices](WILSON_PATCH_DISCRETIZATION.md), [averaged boundaries](WILSON_TYPICAL_PATCH.md), [plaquette response](WILSON_HEAT_RESPONSE.md) |
| Periodic SU(2) Wilson estimates, 22 December 2026 | Under the stated analytic assumptions, [the lattice gap](WILSON_SWARM_BRIDGE.md) is at least $1/2$ through $b=0.810$, $1/4$ through $b=0.813$ and $0.087$ through $b=0.814$. With [additional sector and path inputs](WILSON_SWARM_SECTORS.md), the bound is $0.135$ through $b=0.817$. The [0.819 calculation](WILSON_SWARM_819.md) gives $0.104$ with separate path and feature assumptions. The [0.820 replay](WILSON_820_REPLAY.md) gives $0.06266975$ under the Wave 11 path, projection, feature and numerical assumptions. It uses saved determinant budgets. See the [Wave 10 Lean audit](WILSON_WAVE10_AUDIT.md) for the earlier scope. At any coupling a [two-period test](WILSON_SLAB_PERIODS.md) bounds the low-energy weight from reflected covariances and a partition ratio. [Local low-energy weight](WILSON_BAND_UPPER.md) is at most quadratic in the cutoff under the stated transfer assumptions. A [reflection sign](WILSON_ODD_UPPER.md) improves the power to four. [Orientation differences](WILSON_ORIENTATION_SUM.md) have absolutely summable correlations under the stated hypotheses. A [path flip sign](WILSON_PATH_SIGN.md) gives exponential suppression in path length divided by the Wilson coefficient. The [three-rectangle estimate](WILSON_STRAIGHT_SEGMENTS.md) controls sums of joint readings. [Four rectangles](WILSON_RECTANGLE_ALGEBRA.md) can recover a local plaquette. The [small-rotation test](WILSON_ROTATION_STABILITY.md) is too strong on a nonempty band. At the prescribed coupling, [linear plaquette sums on a slab](WILSON_PLAQUETTE_LIMIT.md) lose their bounded-energy fraction of ordinary variance under the cited recursion and pressure hypotheses. [A growing number of sums](WILSON_GROWING_RANK.md) also allows discontinuous tests. A [direct mean estimate](WILSON_MEAN_DIRECT.md) gives separate bounds for [sparse gauge links](WILSON_SPARSE_LINKS.md) and [threshold tests across a slab](WILSON_GROWING_TESTS.md). For $n\ge b\to\infty$, arbitrary readings on [one box of radius $o(b^{1/40})$ or $o(b^{1/5})$ separated bounded boxes](WILSON_REFINED_CHART.md) lose their low-energy variance fraction under the stated slab and cutoff conditions. The same holds for [sums over $o(b^{1/5})$ overlapping faces](WILSON_OVERLAPPING_FACES.md). Signals from [parities and counts modulo an integer](WILSON_EXPONENTIAL_TESTS.md) have exponentially small low-energy fractions in the stated regimes. With additional assumptions on the prescribed history, [a two-source bound](WILSON_THRESHOLD_INSERTION.md) excludes bounded signals from [fixed finite histograms](WILSON_STENCIL_SUMS.md#7-joint-histograms-and-overlapping-counts). [Long products on the bridge](WILSON_BRIDGE_PATHS.md) obey a direct spectral upper bound. The [nonlinear nine-path estimate](WILSON_SYM9_ATTENUATION.md) identifies information loss in unnormalized blocking. [Finite cut records](WILSON_FINITE_WALL.md) and [fixed opposite cuts](WILSON_CUT_PROBES.md) bound signals missed by their respective tests. On doubled physical sizes the [new pressure comparison](WILSON_ASPECT_PRESSURE.md) allows a growing [short-clock ratio](WILSON_THIN_CLOCK.md) under the stated analytic assumptions. A [three-period test](WILSON_LOCAL_CLOCK.md) reduces the gap question under the same hypotheses to an upper bound on a weighted sum of local covariances. For the [unnormalized radial map](WILSON_PIN_COMPARISON.md) the fine Poincaré constant changes by a factor tending to one uniformly in the specified pin. A [fixed-aspect test](WILSON_RECTANGLE_DEFICIT.md) uses six ordinary integrals with sides between $L$ and $4L$, with an [upper bound from ordinary plaquette measurements](WILSON_THREE_CLOCK_SCORE.md). A [single-link comparison](WILSON_LINK_INFLUENCE.md) gives an independent small-coupling gap for $\beta<\pi/24$. The [fixed-window test](WILSON_RESPONSE_WINDOW.md) needs only the integrated excess above a threshold on one family of cubes. The required Wilson estimate remains open. | [Scope and results](WILSON_MASS_GAP_PROGRESS.md), [replay](scripts/check_flux_gaps.py) |
| Yang–Mills flux bootstrap | Conditional transverse/in-plane iteration and thermal-excess reductions. Uniform spectral and renormalization estimates remain open. | [Program](UnifiedTheory/Clay/YangMills/README.md), [twisted route](UnifiedTheory/Clay/YangMills/Twisted/README.md), [band tests](UnifiedTheory/Clay/YangMills/GAP_BAND_STATEMENT.md) |
| Pinned Yang–Mills blocking construction | 1005 separately checked Lean endpoints, including an all-branch remainder estimate relative to the original shared-loop mean. An analytic finite-patch Taylor bound retains linear curvature averaging, but its exponential-moment range still deteriorates with geometry. Uniform nonlinear iteration and a physical mass gap remain open. | [Analysis and formal scope](external/yang_mills/README.md#a-finite-remainder-bound-retaining-the-linear-curvature-average), [remainder checks](data/yang_mills_prediction_remainder_diagnostic.json) |
| Abelian curvature heat | Exact cell averages converge uniformly over grid nodes at each fixed positive time to a field satisfying the heat PDE. The L² initial trace, uniqueness in C([0,T];L²), and convergence uniform on [t0,T] are now formalized at coefficient level. An explicit O(h) rate is proved for cell-average data, and the L² flow is identified with the pointwise series. The abelian transport bound (20) is proved conditionally on the nodal error and Lipschitz constant; the single end-to-end statement is not assembled. | [Model and formal scope](ABELIAN_CURVATURE_HEAT_LIMIT.md) |
| Quantum operator domains and response | Explicit operator, resolvent, regularization, and response theorems for specified causal models. Their hypotheses and domains must be retained. | [Lean audit modules](UnifiedTheory/Audit), [latest causal checkpoint record](data/twenty_seven_checkpoint_complete_tier_one_synthesis_audit.json) |
| Chiral continuum comparison | Flat-holonomy refinement and a nonzero curved fifth-order phase response. Completed-measure phase matching and uniform continuum control remain open. | [Comparison and reproduction](CHIRAL_CONTINUUM_COMPARISON.md) |
| Order, gauge, and geometry | Finite algebraic constructions, obstruction results, and conditional continuum bridges. Physical SM/GR identification remains open. | [Gauge and alpha gates](GAUGE_AND_ALPHA_GATES_2026-10-25.md), [metric assessment](EINSTEIN_MODEL_DECISION.md), [causal holonomy](MONOPOLE_CAUSAL.md) |
| Empirical accountability | Separate proof obligations, numerical tests, and observational claims. The Gate 4–7 ledger contains five pending draft attacks. | [Attack ledger](TOE_GATE456_ATTACK_LEDGER.json), [Yang–Mills requirements](data/yang_mills_requirements.json) |

The thermal-excess reduction in
[`TwistedThermalExcess.lean`](UnifiedTheory/Clay/YangMills/Twisted/TwistedThermalExcess.lean)
establishes finite thermal-excess inequalities, a finite telescoping identity, and a
conditional flux-sector bound reducing `Kper` to the zero-flux ratio within
factors `1/8` and `64`. The lattice trace identification, sector positivity,
and required uniform boundedness are additional obligations.

Work in [TwistedFluxBasis](UnifiedTheory/Clay/YangMills/Twisted/TwistedFluxBasis.lean)
expresses the transverse step through sector interface ratios.
[TwistedSubArea](UnifiedTheory/Clay/YangMills/Twisted/TwistedSubArea.lean)
allows scale-dependent log constants bounded by `A + B q^j`, `q < 4`, with
a sufficient initial margin. Establishing those estimates for physical
transfer operators remains open.
[TwistedSlabCriterion](UnifiedTheory/Clay/YangMills/Twisted/TwistedSlabCriterion.lean)
specializes the recurrence to a slab with fixed transverse dimensions.
The [weighted-budget criterion](UnifiedTheory/Clay/YangMills/Twisted/TwistedWeightedBudget.lean)
also permits a summable normalized cost of order `1/j²`.
[Matrix sector traces](UnifiedTheory/Clay/YangMills/Twisted/SectorTraceMatrix.lean)
and [probability-space kernels](UnifiedTheory/Clay/YangMills/Twisted/KernelDoubling.lean)
now supply doubling inequalities for their specified models.
[WilsonTransferKernel](UnifiedTheory/Clay/YangMills/Twisted/WilsonTransferKernel.lean)
identifies the periodic and twisted lattice partition functions with those kernel
traces for a general lattice gauge model; uniform bounds remain open.
The [Z₂ torus result](UnifiedTheory/Clay/YangMills/Twisted/Z2Torus.lean)
proves a finite-lattice rectangular-loop bound in its explicit strong-coupling
regime; it does not establish the SU(2) continuum target.
The concurrent [gauge reconstruction study](GAUGE_DISCRETE_CONTINUUM.md)
separates an analytic square-grid argument from its formalized transport
stability ingredients.
The [Abelian heat model](ABELIAN_CURVATURE_HEAT_LIMIT.md) derives the needed
positive-time bounds from specified diffusion dynamics. Its
[new formal extension](UnifiedTheory/LayerA/AbelianCurvatureHeatDynamics.lean)
identifies the actual heat series with the discrete ODE and proves its
semigroup law, uniqueness, conserved sum, and uniform initial-data response.
The [cell-average continuation](UnifiedTheory/LayerA/AbelianCurvatureHeatCellAverage.lean)
proves convergence of the actual grid heat initialized by exact cell averages
of bounded measurable real data. Convergence is uniform over grid nodes at
each fixed positive time. The coefficient bounds, consistency, and finite
reconstruction are derived from cell integration, and the limiting Fourier
series satisfies the [heat PDE](UnifiedTheory/LayerA/AbelianCurvatureHeatPDE.lean).
The [L² module](UnifiedTheory/LayerA/AbelianCurvatureHeatL2.lean) now proves existence, the L² initial trace, L² contraction, and uniqueness in `C([0,T]; L²(𝕋²))` for the coefficient-level heat flow, and the [uniform-time module](UnifiedTheory/LayerA/AbelianCurvatureHeatUniformTime.lean) proves grid-to-continuum convergence uniformly on every `[t0,T]` with `t0>0`. The [rate module](UnifiedTheory/LayerA/AbelianCurvatureHeatRate.lean) gives an explicit `O(h)` bound, uniform on `[t0,T]` and in space, for cell-average data of any integrable datum. The [pointwise module](UnifiedTheory/LayerA/AbelianCurvatureHeatL2Pointwise.lean) identifies the L² flow at positive time with the continuous function whose values are the series of the PDE module. The [transport module](UnifiedTheory/LayerA/AbelianCurvatureHeatTransport.lean) proves uniqueness of the axial potential and the abelian path bound (20) with constant `2L` in place of `L`, taking the nodal error and the Lipschitz constant as hypotheses. Still open: instantiating those two hypotheses from the heat theorems in one statement, and identifying the Fourier grid series with the node values of the finite grid ODE inside that statement.

The [chiral comparison](CHIRAL_CONTINUUM_COMPARISON.md), motivated by
[Hsu's continuum-Weyl construction](https://arxiv.org/abs/2610.29019v2),
fixes the complementary-chirality convention and supplies an actual complex
response benchmark. Its nine new Lean results establish supporting algebra;
the numerical refinement is not a theorem about the completed measure.
The [open-obligation attack](OPEN_OBLIGATIONS_ATTACK.md) records the completed
phase test, a sharper Yang–Mills weighted-cost criterion, and the remaining
physical inputs across the canonical requirement ledgers.

## Build and audit

The project pins Lean and Mathlib to **v4.28.0**, with the companion dependency
pinned in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).
Install Elan, then run from the repository root:

```sh
lake exe cache get
lake build
python3 scripts/audit_repository.py --build --output /tmp/unifiedtheory-audit.json
python3 scripts/check_repository_axioms.py --output /tmp/unifiedtheory-axioms.json
python3 scripts/check_yang_mills_requirements.py
python3 scripts/validate_toe_attack_ledger.py
```

`lake build` now checks every library module under `UnifiedTheory/`, including
independent research modules outside the umbrella import graph. The audit
command independently enumerates those modules and checks Python syntax, JSON,
local file links, imports, and Lean proof escape hatches. It does not run
simulations or independently establish the physical meaning of a theorem.
`python3 scripts/check_twisted_axioms.py` verifies the explicitly listed
twisted-program theorem dependencies, including the November thermal reductions.
The complete-library axiom check also reports native computation dependencies
used by older modules; it does not claim the whole library uses only three axioms.

Recorded checkpoint reports are historical snapshots. Their hashes and old
build logs must match before their verification claims can be reused for a
new checkout. The [initial cleanup audit](data/repository_audit_2026_11_09.json)
retains its original scope. The [published verification checkpoint](STATUS.md)
covers all 5,440 library modules and 150,121 local declarations; the
[post-merge cleanup record](data/post_merge_cleanup_2026_11_09.json)
records subsequent documentation and temporary-file changes.

## Repository layout

- `UnifiedTheory/`: formal sources; `Audit/` contains causal-model research and
  `Clay/YangMills/` contains the Yang–Mills program.
- `scripts/`, root Python files, and `experiments/`: verification and numerical
  experiments. Runtime dependencies vary by experiment; GPU/hardware scripts
  require their own environment.
- `data/`, `results/`: recorded evidence, including failed tests and obstructions.
- Topic notes: dated research context; use `STATUS.md` for the current overview.

Superseded paper drafts and global completion claims have been removed from
this checkout. There is no manuscript presented here as a current account of
the whole program. The [cleanup manifest](data/repository_cleanup_2026_11_09.json)
records removals and reasons; Git history and a separate local backup preserve
the prior material.

Companion foundations: [causal-algebraic-geometry-lean](https://github.com/tomdif/causal-algebraic-geometry-lean).
License: [Apache 2.0](LICENSE).
