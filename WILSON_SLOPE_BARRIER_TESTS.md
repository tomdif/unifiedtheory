# Numerical margins for the pressure slope and sweep bounds

27 December 2026 (New York) · [Replay](scripts/wilson_slope_barrier_tests.py) · [Record](data/wilson_slope_barrier_tests.json) · [Algebra](UnifiedTheory/Audit/WilsonSlopeBarrierTests.lean)

Replay from the repository root with

```sh
python3 -B scripts/wilson_slope_barrier_tests.py
```

The results below are arithmetic checks of implications. They use no measurements of mixing in an interacting Wilson measure.

* The [coefficient of the pressure decrement](WILSON_CONSTANT_THRESHOLD.md#2-a-pressure-inequality-using-only-four-slope-integrals) has exact slack $3(24/25)^3-2(1+1/5+1/25)=2722/15625$. There are 4,000 rational checks of the inequality for $J(S)$, which is also among the Lean deductions.
* The factors $2a8^q/q$ for $q=1,6,1/4$ are all below $1/4$. The first two are checked rationally and the third by interval arithmetic. The limiting deficit $2a\log2+\pi\,10^{-32}$ is below $2\cdot10^{-18}$.
* For the [alternating sweep rows](WILSON_CONSTANT_SWEEP.md#2-the-first-four-rows), the script computes both the direct hyperbolic expression and the integer-degree Chebyshev recurrence. The reciprocal denominator agrees between the two interval evaluations. For the additive-error and single-link tests it checks the full right sides of the heat estimates.

| Test | Upper bound from the scalar calculation |
|---|---:|
| 128 cuts, correlation $1/8$ | $1.70\cdot10^{-36}$ |
| 256 cuts, correlation $1/2$ | $6.93\cdot10^{-36}$ |
| 512 cuts, gap $1/2$ | $4.62\cdot10^{-35}$ |
| 1024 cuts, gap $1/10$ | $2.27\cdot10^{-34}$ |
| 2048 cuts, additive error | $1.01\cdot10^{-33}$ |
| Full fine links, additive error | $1.91\cdot10^{-34}$ |

The stored integers truncate the exponents times $10^6$ and the indicated bounds times $10^{40}$. The script checks both 160-bit and 256-bit Arb enclosures, agreeing at those precisions for the recorded integers. The Lean module checks 16 algebraic deductions. It does not formalize the measure, limiting procedure, or spectral comparison as a whole.
