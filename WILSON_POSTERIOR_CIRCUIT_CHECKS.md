# Finite tests of conditional exchange and local sampling

27 December 2026 (New York) · [Extra conditioning](WILSON_SEED_CONDITIONING.md) · [Circuit](WILSON_LOCAL_POSTERIOR_CIRCUIT.md) · [Local consequences](WILSON_POSTERIOR_INFLUENCE.md) · [Code](scripts/wilson_posterior_circuit_checks.py) · [Record](data/wilson_posterior_circuit_checks.json)

The four-site check uses two random background bits and a ferromagnetic bond weight split into a constant and a nonnegative activation. For every subset of the three other sites as earlier observations it enumerates pairs of replicas conditional on their shared local record. The 243,360 ordered pairs include 113,024 successful swaps and 130,336 declared failures before weighting. It checks the involution, the frozen observations, exact weight preservation and the TV replacement inequality with probability weights. The raw counts are not probabilities.

The second calculation uses 28 non-product one-dimensional laws and read radii. It checks the cost of replacing conditionals by separated layers, evaluating all conditional probabilities in exact fractions and summing errors in the original law. A separate geometry check covers 1,716 cyclic partitions and 1,920 distinct pairs of same-color cells on a four-dimensional periodic example.

These are finite tests of deductions. They do not prove the posterior crossing estimates for the Wilson history, nor do they bound the dependence of the retained $Y$ field. [The raw-coordinate tests](WILSON_RAW_PIN_CHECKS.md) concern the second construction.

~~~sh
python3 -B scripts/wilson_posterior_circuit_checks.py
~~~
