# Checks for the fixed-box and four-cut implications

27 December 2026 (New York) · [Gradient argument](WILSON_WINDOW_GRADIENT.md) · [Fixed physical box](WILSON_SMALL_BOX_TAIL.md) · [Single angle](WILSON_ONE_ANGLE.md) · [Script](scripts/wilson_small_box_tests.py) · [Record](data/wilson_small_box_tests.json)

The independent finite checks use a three-level model with shared binary predictors. Numerator and denominator of the conditional mean are affine in one output parameter at a time. The script obtains their derivatives exactly from two evaluations and checks the conditional covariance with the score in 340 cases, all nonzero. In 570 conditional blocks, including different sizes and exterior data, it checks the comparisons to a product reference by changing one link at a time. All these calculations and 3,000 iterations of an affine cost bound use rational arithmetic.

For scale tests the script works with logs at 128, 224 and 384 bits. On 735 strings of 1 to 200 windows, including 29,610 individual steps, it checks the retained exponent and the surplus $1/2-204/1000=37/125$. This verifies the arithmetic inequalities on those inputs. The test does not estimate the constants depending on the window size.

The [nine Lean theorems](UnifiedTheory/Audit/WilsonSmallBoxTests.lean) include arbitrary finite lengths, the product lower bound, the final discount of a negative log, and vanishing under an eventual exponential bound with an arbitrary polynomial log cost. See the [axiom queries](scripts/CheckWilsonSmallBoxTests.lean). The [prefix checks](WILSON_WINDOW_TESTS.md) are separate. No part of the numerical experiments establishes the strict Wilson angle.

~~~sh
python3 -B scripts/wilson_small_box_tests.py
~~~
