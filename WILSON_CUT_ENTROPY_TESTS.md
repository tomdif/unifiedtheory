# Exact finite checks and an invisible parity

27 December 2026 (New York) · [Replay code](scripts/wilson_cut_entropy_tests.py) · [Stored output](data/wilson_cut_entropy_tests.json) · [Analytic statements](WILSON_LAG_VARIANCE.md) · [Lean algebra](UnifiedTheory/Audit/WilsonLagVariance.lean)

## What was checked

Run from the repository root with

```sh
python3 -B scripts/wilson_cut_entropy_tests.py
```

The default run compares the entire output with the record. All tests use integers and rational numbers. Fields ending in `_e9` truncate the nonnegative quantity times $10^9$.

* For 108 strictly positive, positive definite integer transfers in dimensions 2, 3 and 4, the script forms exact periodic laws at clocks 16 and 32 and tests 39,456 sign assignments across the two lags, after identifying a simultaneous reversal of signs. These maximize the covariance over all symmetric tests of modulus at most one because the quadratic form is positive semidefinite. The two lags are $s/4$ and $s/8$, with $u=s/8$. This is a stress test of the product argument with a large displacement. We test the common mass **directly**, without invoking long-clock interpolation. The smallest observed value was greater than 0.8406.
* For (3) of [the likelihood calculation](WILSON_LAG_VARIANCE.md#3-a-product-of-three-likelihood-comparisons) the script clears the Perron factor on both sides before squaring. The largest squared left side divided by the right side squared was below 0.415. For (4) the largest diagonal of the unnormalized transfer is a lower bound on its Perron eigenvalue. The stronger check obtained with this lower bound succeeds on these samples.
* For periodic Ising chains with 4, 6 and 8 sites the script constructs 81 instances of the [weighted projection identity](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter) and its differential inequality. We use $\exp\theta$ rational, so the squared weights require no floating point evaluation.

The Lean module checks 24 scalar deductions including the common-point calculation, a vacuum alternative, and the algebra of the propagation scales. The integral identities, comparison of ordered levels, interpolation and physical limits are outside that module.

## A sharp warning about replacing a cut by a short record

Let $k\ge2$ and let a cut carry $k$ independent uniform signs before interaction. Write $z$ for their product. For an even integer $s$ use a transfer of weight $s$ between cuts of equal parity and weight one between opposite parities. This is positive semidefinite, with two nonzero eigenvalues in Perron units
$$
                 1,\qquad q=\frac{s-1}{s+1}.
$$
Use $s$ ticks. The thermal log trace is $\log(1+q^s)\to\log(1+e^{-2})$. On opposite cuts direct squaring of the half-period kernel gives a density relative to the product of the two uniform laws
$$
           1+c z z',\qquad
               c=\frac{2q^{s/2}}{1+q^s}\ \longrightarrow\
                    \operatorname{sech}(1).
$$
The per-tick gap tends to zero. Every observation missing even one bit on the first cut is independent of **the entire opposite cut**. This remains true jointly for any number of first-cut observations whose union misses a bit. The conclusion need not hold for a joint list that covers the cut.

Reveal the first cut one sign at a time in any order. At each step compare the conditional density of the next sign with and without the opposite cut, given all preceding signs. With reference equal to the uniform law on a sign, the expected squared $L^2$ differences are
$$
                         0,\ldots,0,c^2 .
$$
The replay enumerates the two-cut law for $(k,s)=(2,16),(5,32),(7,128)$, including all prefixes. The last contribution ranges from 0.4191 to 0.4200. Thus the late terms of the [conditional-channel sum](WILSON_CUBE_CHANNELS.md) can carry all the signal in a general positive transfer. A lower-dimensional record would need a separate sufficiency argument for the actual fields.

This construction is a family with changing interaction. It neither models the Wilson law nor supplies a counterexample to a theorem about it. None of the exact checks proves decay for the physical cubes.
