# What changes when the transmitted function is skew?

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Conditioning and the four-copy comparison](WILSON_WALL_RANK_GUIDE.md)

## The stronger bound

A bounded skew function cannot have too many almost identical rows of nearly full norm. [A concentration bound for those rows](WILSON_SKEW_SMALL_BALLS.md) gives a positive kernel of small operator norm. Applying it to the one-arm conditional expectation yields the [following estimate](WILSON_SKEW_CHANNEL_POWER.md) for the correlation loss of bounded vector observables of two independent copies:
$$
    \epsilon\ge\max\left\{\frac{1-\rho^2}{32d_\rho},
                        \frac{2}{e}(1-1/\sqrt2)e^{-I}\right\}.
$$
Here $d_\rho$ is the number of singular values above $\rho$ and $I$ is the mutual information of one copy. The proof of the information term uses just one common row. A copying example shows that the powers in both terms are optimal for general channels.

For the Wilson time transfer, [averaging eight squared amplitudes](WILSON_REFLECTION_ORBIT_GAP.md) uses the fully invariant spectral bound in the modulus step. The [combined test](WILSON_SUBLINEAR_CHANNEL_TEST.md) now permits a count growing as **any fixed power below one** of the aspect ratio at a fixed positive probability, with parameters chosen accordingly. A version with two separate orientations of the wall record leaves a weak spectral test only in the exchange-odd, site-even, zero-momentum space. The strong invariant tests are still needed.

None of the required long-distance bounds on the actual refining family has been obtained here. The vector and row estimates hold for abstract channels and the transfer implication uses the actual Wilson law conditionally. Convergence to local fields and identification of the continuum theory require additional hypotheses.

## Checks and reproduction

The [finite checks](scripts/wilson_skew_channel_checks.py) give 3,549 rational row tests and 149 copying examples. Numerical diagnostics cover 168 vector channels, 3,696 kernel and trace tests, 1,176 rank thresholds and 520 time projections for 104 square orbits. [Record](data/wilson_skew_channel_checks.json).

The [row proof components](UnifiedTheory/Audit/WilsonSkewSmallBalls.lean), [channel algebra](UnifiedTheory/Audit/WilsonSkewChannelPower.lean) and [orbit inequalities](UnifiedTheory/Audit/WilsonReflectionOrbitGap.lean) cover 31 identities and implications in Lean 4.28. The corresponding [row](scripts/CheckWilsonSkewSmallBalls.lean), [channel](scripts/CheckWilsonSkewChannelPower.lean) and [orbit](scripts/CheckWilsonReflectionOrbitGap.lean) axiom lists contain only standard axioms. The Hilbert-space feature expansion, conditioning and continuum comparison are written arguments for review.

~~~sh
python3 -B scripts/wilson_skew_channel_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonSkewSmallBalls.olean UnifiedTheory/Audit/WilsonSkewSmallBalls.lean
lake env lean scripts/CheckWilsonSkewSmallBalls.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonSkewChannelPower.olean UnifiedTheory/Audit/WilsonSkewChannelPower.lean
lake env lean scripts/CheckWilsonSkewChannelPower.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonReflectionOrbitGap.olean UnifiedTheory/Audit/WilsonReflectionOrbitGap.lean
lake env lean scripts/CheckWilsonReflectionOrbitGap.lean
~~~
