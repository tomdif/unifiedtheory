# Current research status

Reviewed **2026-11-09** after publication on `main` in
[PR #1](https://github.com/tomdif/unifiedtheory/pull/1). Historical verification
records retain their original source hashes and checkout scope.

**The physical TOE and the Clay Yang–Mills target remain open.** No theorem
count, algebraic parameter fit, finite-volume gap, or numerical scan closes
those targets on its own.

## External Yang–Mills integration (2026-11-11)

The [October construction](external/yang_mills/README.md) is pinned at upstream
revision `55ba9fc36293b3f4d52c6b1f813169a0be76ee98`, isolated on Lean 4.32.0.
The main project remains on 4.28.0. The unchanged upstream public specification,
local field interfaces, and the new coordinate/field bridge compile on 4.32.0.
All **17 audited adapter endpoints** use only standard axioms. Upstream integrity
checks covered 9,508 supplied files, 43 review modules, and four normalized
specification correspondences; these counts are not a completed proof rebuild.

The local construction build was stopped after the disk-capacity check. On the
supplied RunPod, the complete source build and all 43 review modules passed.
`Constructed.lean` now compiles against that build, with both construction
endpoints passing the standard-axiom audit. The four Comparator controls and the public-submission Comparator check passed.
The acceptance check stopped when the persistent volume hit its disk quota;
acceptance and OPE then passed on separate scratch storage. All three targets
passed across these runs. The
configured development mode has no Landrun isolation or external kernel. The
[verification record](data/yang_mills_external_verification.json) preserves this
boundary, and the [mapping](data/yang_mills_external_integration.json) retains all
twelve full-target rows as open. Neither the assessment nor these adapters
establishes a mass gap or TOE.

The [excitation bridge](external/yang_mills/Excitation.lean) proves a
nonzero vacuum-orthogonal vector and an existential non-vacuum field word
for the same accepted construction and selected phase.
[EnergyWindow](external/yang_mills/EnergyWindow.lean) constructs a nonzero
packet supported in `(delta,R]`, with `0<delta<R` and two-sided exponential
heat-correlation bounds. The lower endpoint depends on the packet.
[HeatGap](external/yang_mills/HeatGap.lean) proves that an empty positive-energy
interval for the actual PVM is equivalent to a common strict heat contraction
at one positive time. It also constructs arbitrarily slow packets if no gap
exists; it does not assert that Yang–Mills is gapless. All 20 endpoints passed
kernel and standard-axiom checks after the fresh constructed replay.
The common contraction and local Hamiltonian-spectrum bridge remain open;
see the [record](data/yang_mills_external_excitation_verification.json).

The [mass-gap obstruction attack](external/yang_mills/README.md#mass-gap-obstruction-attack-2026-11-11)
has **86 checked theorem endpoints** across the two toolchains. A new shell
estimate replaces support-volume times a sup-norm bound by the actual spatial
L1 norm of the averaged vacuum commutator; integrability is proved for
compactly supported word observables. The same reconstructed phase's
low-energy projection vanishes under an explicit quantitative approximation
bound; that analytic bound remains unproved. The work also certifies a
localization-cost obstruction and a one-time contraction criterion for the
main OS Hamiltonian. A further checked obstruction shows that batching the
current finite-volume contraction estimate over a fixed physical time gives
a cap tending to one. This concerns that estimate, not the true operator norm.
The subsequent actual-transfer attack proves a volume-independent slow-mode
action-density bound and a volume-improved low-density compression estimate.
For `Q=LPL`, the squared iteration error is at most
`4 k² β^(-N_links) ‖f‖²`; it tends to zero at fixed physical time, uniformly
over growing spatial boxes under the stated scaling. `WilsonVacuumCompression`
removes the actual vacuum on both sides: `E_k=Pi (LPL)^k Pi`. The same squared
error is controlled by variance, and the connected-correlation error by the
product of variances, even for observables with unbounded means. The original
physical Hilbert-space transfer and vacuum orthogonality are identified
explicitly. A strict uniform bound for `E_k` along a physically calibrated
coupling/spacing trajectory remains unproved. Neither a continuum limit nor
existence of an infinite-volume limit follows from this approximation alone.
The new all-root cluster compression removes large high-defect clusters
with squared operator error `8 N/(2 beta+5) * 2^(-(m-1))`, and retains this
bound after exact vacuum subtraction. Its gauge-invariant cutoff covers every
root; the explicit root count `N` must be compensated as volume grows.
Contraction of the retained dynamics is still unproved.
The [verification record](data/yang_mills_mass_gap_route_verification.json)
keeps these reductions separate from an actual mass-gap proof.

## Coupling consistency review (2026-11-10)

[The coupling review](GAUGE_AND_ALPHA_GATES_2026-10-25.md#scale-independent-obstruction-and-remaining-sign-repair-2026-11-10)
repairs the remaining infrared-running sign and `1/g²` normalization error in
`CouplingUnification.lean` and its downstream synthesis. Both proposed nonabelian
endpoints lie past a one-loop pole. The new
[scale-independent obstruction](UnifiedTheory/LayerA/GaugeUnificationObstruction.lean)
excludes equal-boundary one-loop SM running for every scale and common coupling
throughout broad intervals containing the repository's recorded electroweak inputs.
It also proves a sharp necessary correction budget of `265/222` inverse-alpha
units per coupling. Physical threshold and higher-loop corrections are not bounded
by this result. A revised coupling mechanism remains necessary; the physical TOE
is not proved by the finite or conditional synthesis theorems.
The [two-loop continuation](UnifiedTheory/LayerA/TwoLoopGaugeUnificationObstruction.lean)
also excludes equality for supplied trajectories in its explicit coupling/Yukawa
region and `0 <= log(mu/M_Z) <= 40`. It proves the drift bound from the differential
equations; existence and preservation of the required region remain assumptions.

Local verification passed: the full **5,457-module** library build (**13,493 jobs**),
static source/documentation checks, and **25 focused theorem axiom checks** using
only the standard axioms. The [verification record](data/gauge_unification_obstruction_verification.json)
contains the working-tree source hashes, reproduced numerical diagnostics, and the
resolved file-limit failure from the first build attempt. These checks do not close
any physical TOE or full-target Yang–Mills obligation.

## Yang–Mills: current frontier

The [band program](UnifiedTheory/Clay/YangMills/GAP_BAND_STATEMENT.md) develops
a flux-bootstrap route using the sector thermal inequality **(S)** and a bound
**K-bar** on in-plane thermal excess above an onset length `L0(beta)`.
The recurrence results relax bounded scale constants to specified growth below the
area rate. The physical estimates and their control as `beta → infinity`
are still missing.

- [TwistedFluxInduction](UnifiedTheory/Clay/YangMills/Twisted/TwistedFluxInduction.lean)
  proves the stated conditional iteration and area-type decay implications.
- [TwistedThermalExcess](UnifiedTheory/Clay/YangMills/Twisted/TwistedThermalExcess.lean)
  proves the finite thermal sandwich, `K <= 2 Kper`, finite telescoping,
  signed-sum comparison, and conditional flux split. For eight sectors,
  the displayed assumptions bound `Kper` between `K0/8` and `64 K0`.
  The physical trace correspondence, positivity of the sector partition
  functions, infinite-spectrum limits, and uniform bound are not supplied
  by these elementary inequalities.
- [TwistedFluxBasis](UnifiedTheory/Clay/YangMills/Twisted/TwistedFluxBasis.lean)
  proves an algebraic transverse identity and conditional inequality in terms
  of `K0/Ke`. [TwistedSubArea](UnifiedTheory/Clay/YangMills/Twisted/TwistedSubArea.lean)
  proves a recurrence bound when `m_j <= A + B q^j`, `0 <= q < 4`.
  A positive area-decay margin requires `u_0 > A/3 + B/(4-q)`.
  These hypotheses must still be established for the lattice theory; the
  theorem does not cover every arbitrary `o(L^2)` growth law.
- [TwistedWeightedBudget](UnifiedTheory/Clay/YangMills/Twisted/TwistedWeightedBudget.lean)
  now gives the exact normalized-cost criterion for the saturated recurrence
  and a sufficient telescoping envelope of order `4^j/j^2`. A formal harmonic
  counterexample is pointwise subarea but has a divergent cost budget. These
  ten theorems sharpen the physical estimate still needed for the flux route.
- [TwistedSlabCriterion](UnifiedTheory/Clay/YangMills/Twisted/TwistedSlabCriterion.lean)
  specializes the recurrence to `q=2`. Its slab interpretation keeps the
  transverse dimensions fixed; the lattice-to-recurrence identification is
  not formalized there, and it does not establish the four-dimensional limit.
- The November 8 [transverse scan](data/yang_mills_twist_transverse_scan_2026_11_08.json)
  supports the registered test (16) at the sampled sizes; test (17) fails as
  written. It does not prove (S), address K-bar, or establish uniformity.
- The November 9 [thermal-excess probe](scripts/yang_mills_thermal_excess.py)
  now has [recorded results](data/yang_mills_thermal_excess_2026_11_09.json).
  Test (18) misses its central-value threshold: `1.25 ± 0.55` versus `< 1.0`,
  only `0.46 sigma` above it. Test (19) fails its monotonicity requirement:
  the beta 2.6 to 3.0 decrease is about `3.93 sigma`, assuming independent errors.
  The [second batch](data/yang_mills_thermal_excess_2026_11_09b.json) also misses
  test (20) as written: beta 2.6, L=12 gives `2.78 ± 1.02` versus `< 1.0`.
  The [higher-statistics follow-up](data/yang_mills_thermal_excess_2026_11_09c.json)
  misses test (21)'s beta 2.6 threshold on the central value: `1.40 ± 0.58`
  versus `< 1.0`, about `0.7 sigma`; its beta 2.5 threshold holds.
- The [sector-slab probe](scripts/yang_mills_sector_slab.py) records failure
  of test (22): at beta 2.4 the fitted exponent is `2.8 [1.7, 4.1]`, with
  approximately volume-like scaling. Beta 2.3 remains undetermined by the noise.
  See the [recorded data](data/yang_mills_sector_slab_2026_11_09.json).
- [SectorTraceMatrix](UnifiedTheory/Clay/YangMills/Twisted/SectorTraceMatrix.lean)
  proves sector doubling for a positive semidefinite matrix commuting with a
  symmetric involution. [KernelDoubling](UnifiedTheory/Clay/YangMills/Twisted/KernelDoubling.lean)
  proves the corresponding even-time inequality for bounded symmetric measurable
  kernels on a probability space, with the stated measure-preserving involution
  assumptions. [WilsonTransferKernel](UnifiedTheory/Clay/YangMills/Twisted/WilsonTransferKernel.lean)
  now formalizes the identification: Fubini over time slices, symmetry and twist
  invariance of the gauge-averaged kernel, and `Z_e(4s) <= Z_e(2s)^2` stated for the
  periodic and twisted lattice partition functions of any group with an invariant
  probability measure on any finite spatial graph. For a plaquette-product slice
  weight, twist invariance is derived from trivial twist holonomy around each
  spatial plaquette (`wilson_sector_double`), with instances for finite gauge groups
  and for the periodic cubic lattice with a plane twist. It supplies no uniform bound.
- [Z2Torus](UnifiedTheory/Clay/YangMills/Twisted/Z2Torus.lean) supplies the concrete
  discrete Stokes/minimal-area and degree bounds for rectangular loops on the
  finite four-dimensional Z₂ torus. Its Wilson bound assumes `2^24 t < 1`,
  `0 <= t`, `1 <= R`, `2R <= L`, and `T < L`. This is a separate finite model.

The [physics-gap attack](PHYSICS_GAPS_ATTACK_2026-11-09.md) tests a gauge-selection
principle (it fails; the SM is minimal only with three added inputs), tabulates the
Planck-scale couplings the data require (g² ≈ 0.25, sin²θ_W ≈ 0.47), and recomputes
PR3 with its correlation (1.2–1.4σ, not discriminating).
[SMMinimalHiggsPhase](UnifiedTheory/LayerA/SMMinimalHiggsPhase.lean) proves, with no
multiplet template and for any colour group without 1- or 2-dimensional representations,
that renormalizable masses from one Higgs doublet need at least 15 Weyl fermions, and that
15 forces colour dimension 3 and the SM hypercharge ratios. SU(3) colour and SO(3) colour
both attain it; requiring quarks in a complex colour representation leaves only the SU(3)
triplet. [SMMinimalHiggsPhaseWeak](UnifiedTheory/LayerA/SMMinimalHiggsPhaseWeak.lean)
proves the same bound when weak multiplets of any dimension are allowed. The hypotheses
are physical inputs, not consequences of the causal order.

All **twelve full-target requirements remain open** in the
[requirements ledger](data/yang_mills_requirements.json). The
[Yang–Mills overview](UnifiedTheory/Clay/YangMills/README.md) separates this
frontier from the earlier Wilson/OS and twisted finite-lattice work.

## Causal quantum dynamics and geometry

The new [chiral continuum comparison](CHIRAL_CONTINUUM_COMPARISON.md) tests the
actual mass-one overlap operator against continuum Weyl references. At temporal
holonomy `h=0.13`, the absolute log-weight error decreases from `0.0147553` at
`N=8` to `0.000200319` at `N=64`. A curved background has a nonzero imaginary
fifth-order response, with refinement toward the continuum cutoff calculation.
The comparison retains the complementary chirality required by the positive
continuum Weyl domain. Nine new algebraic Lean results build and pass a focused
three-standard-axiom inspection. The curved experiment uses the dynamical
current in a radial Kato frame; the completed cohomology phase and a uniform
continuum estimate remain separate, unresolved obligations.
The separate [completed-phase probe](data/chiral_completed_phase_response.json)
finds a roughly 13.5% fifth-current correction on its generic finite `2^4`
field. Its amplitude fits do not establish decay under continuum refinement.

New [gauge transport work](GAUGE_DISCRETE_CONTINUUM.md) gives a deterministic
square-grid reconstruction argument with explicit regularity assumptions.
[GaugeTransportStability](UnifiedTheory/LayerA/GaugeTransportStability.lean)
formalizes tree-gauge identities, ordered-product and unitary-path stability,
and axial-integral estimates. The note identifies the remaining gap between
these ingredients and a fully formalized discrete-to-continuum theorem.
It does not construct the physical quantum theory or a mass gap.

For the specific [Abelian curvature heat model](ABELIAN_CURVATURE_HEAT_LIMIT.md),
the [dynamics extension](UnifiedTheory/LayerA/AbelianCurvatureHeatDynamics.lean)
adds 15 formal results: the existing Poisson series solves the actual finite
grid ODE, obeys the semigroup law, conserves the sum, and is unique among global
differentiable solutions with the same initial value. Its initial-data
derivative is the heat operator, of norm at most one for nonnegative time.
The [cell-average continuation](UnifiedTheory/LayerA/AbelianCurvatureHeatCellAverage.lean)
now derives the Fourier coefficient bounds and consistency from integration,
proves normalized inversion on the centered frequency window, and identifies
the reconstructed data with the exact cell averages. The actual grid heat
therefore converges uniformly over nodes at each fixed positive time for
bounded measurable real data. The
[PDE extension](UnifiedTheory/LayerA/AbelianCurvatureHeatPDE.lean) justifies
termwise differentiation and proves the limiting heat equation.
The [L² module](UnifiedTheory/LayerA/AbelianCurvatureHeatL2.lean) now proves existence, the L² initial trace, L² contraction, and uniqueness in `C([0,T]; L²(𝕋²))` for the coefficient-level heat flow, and the [uniform-time module](UnifiedTheory/LayerA/AbelianCurvatureHeatUniformTime.lean) proves grid-to-continuum convergence uniformly on every `[t0,T]` with `t0>0`. The [rate module](UnifiedTheory/LayerA/AbelianCurvatureHeatRate.lean) gives an explicit `O(h)` bound, uniform on `[t0,T]` and in space, for cell-average data of any integrable datum. The [pointwise module](UnifiedTheory/LayerA/AbelianCurvatureHeatL2Pointwise.lean) identifies the L² flow at positive time with the continuous function whose values are the series of the PDE module. The [transport module](UnifiedTheory/LayerA/AbelianCurvatureHeatTransport.lean) proves uniqueness of the axial potential and the abelian path bound (20) with constant `2L` in place of `L`, taking the nodal error and the Lipschitz constant as hypotheses. Still open: instantiating those two hypotheses from the heat theorems in one statement, and identifying the Fourier grid series with the node values of the finite grid ODE inside that statement. The
[attack report](OPEN_OBLIGATIONS_ATTACK.md) records how this restricted model
relates to the broader open physical requirements.

The current sources contain extensive operator-domain, resolvent, response,
finite-order, and geometric constructions. The latest causal checkpoint
record is the [twenty-seven-checkpoint synthesis](data/twenty_seven_checkpoint_complete_tier_one_synthesis_audit.json).
Its stated scope includes wide-strip residual/full-Hamiltonian output
regularization and conditional synthesis results; it is not a TOE certificate.

That historical report contains 3,906 source/script hashes. Two no longer match
this checkout: `KFCausalNeutralHermiteDomain.lean` and
`KFCausalNeutralHermiteBasis.lean`. Its root-import hash also differs.
The old overlay verifier additionally requires the original temporary build
artifacts. It must not be advertised as a fresh verification of today's tree.
The repository audit records current checks separately, without changing the
historical report to make it pass.

Some older modules use `native_decide`, which introduces Lean's native
computation trust dependency. The whole repository must not be described as
using only the three standard axioms on the strength of a selected theorem
audit. The source audit lists these sites; the Twisted and q-series axiom
checks have their own explicit declaration scope.

The remaining physical work includes selecting the microscopic dynamics and
states, recovering clocks and observables with the required domain control,
proving controlled continuum/regulator limits, and identifying the same
candidate with physical SM/GR fields. Consult the
[research plan](TOE_COMPLETION_PLAN.md) for acceptance criteria. Dated notes and
negative experiments remain evidence about their specified models, even when
the overall research direction has advanced.

## Published verification checkpoint

The published tree `6eaedd7a5ff697df75accde9d0686aa971e417c4`
passed the full library build and static source audit for **5,440 modules**.
Axiom inspection covered **150,121 declarations**: 150,051 in the preceding
complete snapshot, followed by all 44 matrix-sector and 26 kernel declarations.
There were no unexpected axioms; the older native-computation dependencies
remain disclosed. All five audit tests, both research ledgers, and the
231-declaration focused Twisted axiom check passed. These are local validation
results; [GitHub Actions](https://github.com/tomdif/unifiedtheory/actions)
records remote CI separately.

The [post-merge cleanup record](data/post_merge_cleanup_2026_11_09.json)
documents later overview corrections, historical citation repairs, and removal
of unreferenced temporary downloads. Formal statements, proofs, and recorded
experiment results are preserved.

## Initial repository audit and cleanup

The [audit record](data/repository_audit_2026_11_09.json) gives check outcomes
and limitations. Before cleanup, the checkout contained 3,181 tracked files
and 5,102 untracked files. There were 5,418 library Lean modules, with 251
outside the default root import graph. The Lake configuration now builds every
library module; the audit command independently inventories those modules and
verifies the complete library with `--build`.

Two previously omitted modules failed when compiled independently:
`LayerB/FiberSections.lean` and `LayerB/PartitionFunction.lean`. Missing imports,
a malformed standalone docstring, noncomputability, and a missing nonempty-index
instance were repaired without changing theorem statements. Their explanatory
comments now describe the results actually established.

The README, this status, the completion plan, and both Yang–Mills overviews
replace accumulated progress-feed summaries. Superseded paper drafts, old
global completion/handoff plans, and generated bytecode were removed with
an external working-tree backup and a [deletion manifest](data/repository_cleanup_2026_11_09.json).
Formal research and experiment evidence remain available. Historical
checkpoint reports are retained with their original hashes.

The completed cleanup audit is a snapshot predating the chiral comparison
above. Its final local verification included the research additions that
arrived during that audit:

| Check | Result |
|---|---|
| Complete library build | Passed for all **5,422** modules, including modules outside the umbrella graph. Incremental Lake verification; unchanged artifacts may be replayed. |
| Complete-library axiom inspection | **149,442 declarations** inspected, including private declarations; no unexpected axioms. Dependencies are `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, and `Lean.trustCompiler`. |
| Focused theorem axiom checks | **231** Twisted and **51** q-series/occupation declarations passed with only the three standard axioms. |
| Source and documentation checks | Imports, proof-escape scan, Python syntax, JSON, local links, and section links passed; **44** native-computation source sites are disclosed. |
| Research ledgers | Both validators passed; twelve Yang–Mills full-target obligations remain open and five TOE attacks remain draft/no-result. |
| Dependency and backup integrity | All ten dependency checkouts match their pinned revisions; all **8,283** pre-cleanup backup files match their recorded hashes. |

The cleanup removed **108** obsolete or unrelated files. The audit record
contains compressed logs and source/configuration hashes. Docker was not
available; the image and remote GitHub Actions were not run. Historical and
GPU experiments were not comprehensively rerun. That audit preceded publication;
concurrent research updates were preserved.

The Lean/Mathlib version remains the pinned v4.28.0 baseline. Dependency
upgrades require a separate compatibility migration; this audit does not
change mathematical foundations to obtain newer package numbers.
