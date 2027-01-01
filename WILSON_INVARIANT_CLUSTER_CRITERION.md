# One invariant sector and a gap above finitely many states

28 December 2026 · Conditional research argument for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Exact list of tests](WILSON_INVARIANT_PRESSURE_RETURN.md#1-inputs-and-list) · [Earlier two-sector criterion](WILSON_POLYNOMIAL_ZERO_MOMENTUM.md)

**The Wilson energy estimates are open.** The result here is an implication. It does not construct the four-dimensional continuum theory or establish its mass gap.

## 1. Conditional conclusion

Use all the assumptions in [the pressure return](WILSON_INVARIANT_PRESSURE_RETURN.md#1-inputs-and-list). They include the common refining isotropic $SU(2)$ Wilson law, ordinary compactness, transfer and marking hypotheses, and the stipulated single-cube history and posterior estimates on the exact physical cube. At a sufficiently large threshold $Q$ and a width $r\in16\mathbb N$ in $[64,Q^2]$, require the stated upper bound on the log thermal trace and lower bounds $G_I(s)\ge Q$ at the listed rational aspects. The energy units are $1/r$. Each direct spectral test is in the same sector, with zero electric character, zero momentum, all coordinate reflection parities positive and positive exchange parity for the two short axes.

Under these assumptions, there are $m_*>0$ and $U<\infty$ in physical units such that for sufficiently fine meshes, on all spatial cubes of physical side at least $U$, the **129th ordinary transfer level**, counting the vacuum first and retaining multiplicities, has energy at least $m_*$ above the Perron level. This includes every electric sector. The constants may depend on the successful parameters and the comparison data.

Indeed the [pressure proof](WILSON_INVARIANT_PRESSURE_RETURN.md#4-returning-to-the-width) gives $p_3(1/2,1,1)\le e^{-cQ}$. At $s=1$ include translations and electric characters in the abelian subgroup on physical states. The coordinate reflections and the exchange give index at most 16, including when some symmetries act trivially. In $n(1-T)$ units the fully invariant gap exceeds 40 eventually at large $Q$. By [the multiplicity estimate](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) the number at the trivial character through energy 1 is at most $16/(1-2/40)<17$. This also bounds the count for scaled logarithmic energies. Use [the finite multiplicity return](WILSON_FINITE_MULTIPLICITY_RETURN.md) with $b=16$, $W=2+P+Q$, $H=cQ$. It provides an ordinary two-clock seed with $k_0\le128$, which gives the assertion by [the finite-seed theorem](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../swarm/sign/thermal_seed.md#1-finite-statement).

With the additional field approximation, compatibility, reconstruction and Poincaré covariance hypotheses of [A198–200](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../gap/finite_rank.md#1-inputs-at-the-actual-large-volume), the half-clock bound and finite cluster imply
$$
             E_H((0,m_*))=0,\qquad \dim\ker H\le128^2 ,
$$
decreasing $m_*$ if needed. The finite-dimensional subspace below the threshold cannot contain a positive energy-momentum orbit in a relativistic representation. This step requires the field hypotheses at the actual volumes. Identification and nontriviality of a Yang–Mills theory and selection of a vacuum still require proof. No uniqueness of the vacuum or positive lower bound on the second ordinary lattice level is claimed.

## 2. What changed

The [polynomial criterion](WILSON_POLYNOMIAL_ZERO_MOMENTUM.md) used an additional, weaker lower bound covering all zero-momentum neutral parities. It also gave a stronger neutral conclusion. The new criterion allows multiple low levels and has a much larger maximum aspect, exponential in a polynomial in $Q$. There are polynomially many tested lengths. All are fixed before refinement.

| Step | Role |
|---|---|
| [Stationary cylinder](WILSON_STATIONARY_CYLINDER_INFORMATION.md) | Use the exact squared likelihood against a periodic ring to price separated records. |
| [Passive observation](WILSON_PASSIVE_CORNER_REPAIR.md) | Keep a central record on one branch while matching both complete ends and walls under marginal bounds. This uses the single-cube hypotheses. |
| [Reflection bound](WILSON_STATIONARY_REFLECTION_FLOOR.md) | Condition the padded free law on its walls, compare the two assignments, then use the stationary pair to bound every later clock. |
| [Clock recursion](WILSON_ADAPTIVE_FOLDED_CLOCKS.md) | Choose a time from the preceding pressure drop. Positivity after folding controls the next drop. |
| [Thermal row norms](WILSON_THERMAL_ROW_CONCENTRATION.md) | Use invariant concentration and the reflected trace to exclude cancellation by very slow odd states at late clocks. |
| [Three passes](WILSON_INVARIANT_PRESSURE_RETURN.md) | Reach a fixed logarithmic error, then exponential smallness of the pressure and return to unit aspect. |
| [Bounded multiplicity](WILSON_FINITE_MULTIPLICITY_RETURN.md) | Group the moduli of slow states by a finite net and multiply their phases with the common minimum. Find a two-clock ordinary seed by successive doubling. |

## 3. Scope of checks

[Finite models and arithmetic](scripts/wilson_stationary_reflection_checks.py) with [record](data/wilson_stationary_reflection_checks.json) check the stationary square and row estimates in 576 examples, including 264 nonempty exceptional sets and 155 positive overlap bounds. They also check 360 conditional arm examples, 80 passive observations, 13,572 clock steps and 262,080 different subset labels counted across test cases. Run the script without options to compare with the record.

Lean 4.28 checks [12 scalar implications](UnifiedTheory/Audit/WilsonAdaptiveFoldedClocks.lean) and [11 additional inequalities](UnifiedTheory/Audit/WilsonFiniteMultiplicityReturn.lean), with axiom lists [for the clocks](scripts/CheckWilsonAdaptiveFoldedClocks.lean) and [for the count](scripts/CheckWilsonFiniteMultiplicityReturn.lean). These cover selected algebra and induction, including the capped recursion, row truncation loss, minimum product estimates and rounding. The probability constructions, Wilson inputs, spectral arguments, earlier analytic comparisons and continuum implications have not been formalized by these checks.

