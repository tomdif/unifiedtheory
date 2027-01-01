# Local errors for a stack of Wilson observations

27 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md)

For a reading $f$, delete a ball of links and predict from its exterior. The relevant number is the smallest $L^q$ norm of the error, computed under the actual unconditioned marginal at that level. Square it and sum over centers and integer radii, with an exponential weight in the radius. For a bounded local reading this sum is bounded by a polynomial times the support size times the squared oscillation.

1. [Local variation and exchange](WILSON_LOCAL_READING_ERRORS.md) control the true output gradient in $L^3$ and its residual term in $L^2$ using $q=4$. This also gives the local version of the [round gradient theorem](WILSON_EXPONENTIAL_GRADIENT_RESIDUAL.md).
2. [Variance and successive gradients](WILSON_LOCAL_POSTERIOR_VARIANCE.md) have the same local residual at rate $e^{-b/P}$. The successive metric theorem uses pin precision 12.
3. [One exchange between two different observations](WILSON_OUTPUT_VARIATION_COSTS.md) controls those $q=4$ errors at every prefix by the $q=8$ sum at the initial law. No iteration of moment exponents is necessary.
4. [Cumulative comparison](WILSON_DETERMINISTIC_TEST_REGIONS.md) sums the differences of the scaled gradients and the conditional variance losses. The remaining coarse variance is not estimated by this method.

As in the sampled stack proofs, $P=C N^a$, $N=2^s$, $b\ge P$. All thresholds may grow with depth. The arguments use the original Wilson marginal and normalized observations throughout. No hypothesis that intermediate laws are Wilson laws is made.

## Checks

The [finite replay](scripts/wilson_exchange_variation_tests.py) and [record](data/wilson_exchange_variation_tests.json) use 11,200 exchanges for a common score and 11,200 exchanges off frozen components with differing data. The replay verifies all 60 marginal pairs in integer arithmetic. In 5,600 cases swapping the frozen components too changes the mass. An independent rational calculation covers 324 prefixes of finite Markov chains, including direct conditional means and every conditional variance loss.

~~~sh
python3 -B scripts/wilson_exchange_variation_tests.py
~~~

[Lean deductions](UnifiedTheory/Audit/WilsonVariationChecks.lean) and [axiom queries](scripts/CheckWilsonVariationChecks.lean) cover ten identities and inequalities, including the sum of variance differences and the accumulation of a positive term along an arbitrary finite recurrence. They compiled without warnings under Lean 4.28.0 and use only subsets of propext, Classical.choice and Quot.sound. The exchange estimates and the analysis of Wilson measures are proofs for review, outside these checks.
