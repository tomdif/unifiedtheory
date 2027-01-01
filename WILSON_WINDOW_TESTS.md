# Tests of the two successive changes of measure

27 December 2026 (New York) · [Conditional proof](WILSON_SPLIT_PREFIX.md) · [Script](scripts/wilson_window_tests.py) · [Record](data/wilson_window_tests.json)

The [four Lean results](UnifiedTheory/Audit/WilsonWindowTests.lean) verify finite identities for the covariance swap, the image likelihood moment for any real exponent $1+\delta$, the weighted Hölder estimate on bounded tests and its composition on **two different finite probability spaces** related by a marginal map. The latter gives the squared exponent $(1-1/p)^2$ for $1\le p$. The [axiom queries](scripts/CheckWilsonWindowTests.lean) cover the module.

The finite examples use five binary input sites, two copies, two random indicators and three choices of weights. An assignment of the extra interaction to a larger group depends on whether a pair of bits is simultaneously set on at least one copy. That assignment can change during a partial exchange. Summing over indicators restores the exact pair law. Every check uses rational arithmetic.

* The 54,912 whole-component exchanges preserve the graph and the augmented weights.
* The 122,880 partial maps include 6,144 changed groupings. On 2,304 inputs applying the composite map twice fails to return to the original input. Inverting in the opposite order works throughout.
* The checks include 120 applications with exponent $p=2$ on both spaces. They use the full density change on the first and its recomputed marginal version on the second.
* The exact covariance identity holds on 90 nonzero examples. As a negative control, ignoring the live long indicator in choosing the exchange gives the wrong answer on 45.

These are finite checks of the logic of the exchange. They do not formalize the selection of the actual Wilson groups, the auxiliary Gaussian expansion or the bounds on their probabilities.

~~~sh
python3 -B scripts/wilson_window_tests.py
~~~
