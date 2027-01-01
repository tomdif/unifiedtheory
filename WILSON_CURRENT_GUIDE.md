# How to read the Wilson current estimates

27 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md)

The estimates concern ordinary homogeneous $SU(2)$ Wilson fields. There are two uses of the auxiliary Gaussian on the arithmetic midpoint.

* For a common frame along a temporal segment, [two changes of variables](WILSON_MIDPOINT_JACOBIAN.md) give a product bound. Taking rotations on tested slots gives [the transported-curvature inequality](WILSON_TIME_TRANSPORTED_CURVATURE.md). Its coefficients can read every untested midpoint on their own crossing. The [ordered version](WILSON_ORDERED_CURVATURE_TWISTS.md) also allows earlier tested midpoints on that crossing. Stationary time has no cost. For a circle, [the two endpoint halves](WILSON_MIDPOINT_JACOBIAN.md#2-two-independent-changes-of-variables-on-one-step) save one step in both trace costs, so one crossing also has no cost.
* For nonlinear tests read in the initial frame of each individual step, [a conditional moment comparison](WILSON_CONDITIONAL_FIELD_ROWS.md) works around the entire time circle. It will be used for [a four-dimensional signed form](WILSON_FOUR_DIMENSIONAL_FORM.md).

The [finite Gaussian inverse on adjoint entries](WILSON_NOISELESS_MIDPOINT_TRANSPORT.md) removes auxiliary attenuation from products on simple ordered paths of length $O(b)$. [Actual spatial trees](WILSON_ACTUAL_TREE_TRANSPORT.md) then yield, for weights of order $R^{-4}$ in $R$ consecutive steps through a cube of side $R$, fixed-moment bounds $C(R^{-2}+b^{-1/2})$ for one endpoint and $C(R^{-2}+\sqrt R/b)$ for the average of the endpoints. The curvature includes a factor $\sqrt b$. These statements use dyadic $R$, a common root and stationary or suitably long periodic time as specified there. Full square-sum scaling for the averaged reading is obtained through $R=O(b^{2/5})$. This does not reach distances exponential in the bare coefficient or bound the infrared spectrum.

## Checks

[Midpoint tests](scripts/wilson_midpoint_current_tests.py) and [record](data/wilson_midpoint_current_tests.json) cover 1,200 rational quaternion identities, 480 comparisons of the real Jacobians including 120 tests distinguishing a matrix square from a product with its transpose, and 1,092 finite products. The 96 one-dimensional integrals use real-axis means of lengths $.75,.875,1$ and $8\le b\le1024$. For the radial test the ordinary angular integral on the unit three-sphere is $2 I_1(x)/x$ for the exponential of $x$ times its first coordinate. Inserting a diagonal adjoint entry gives $2 I_3(x)/x$, by the conditional spherical average $(4t^2-1)/3$ at first coordinate $t$ and the elementary Fourier integral for the integer modified Bessel functions. The corrected and reversed-sign integrals check the sign of the inverse heat series.

[Tree tests](scripts/wilson_tree_current_tests.py) and [record](data/wilson_tree_current_tests.json) verify connectivity and diameter on 6,909 dyadic boxes, 16,416 quaternion reversal comparisons and 63 telescoping vector identities, including a cube of side 16. The numerical tests use NumPy and SciPy with assertions enabled.

~~~sh
python3 -B scripts/wilson_midpoint_current_tests.py
python3 -B scripts/wilson_tree_current_tests.py
~~~

[Lean identities](UnifiedTheory/Audit/WilsonShiftKernelChecks.lean) and [axiom queries](scripts/CheckWilsonShiftKernelChecks.lean) cover 14 finite deductions, including the angular penalty, the two Gaussian densities, the noncommutative product identity and the tree diameter recurrence. They compiled without warnings under Lean 4.28.0 with only subsets of propext, Classical.choice and Quot.sound. The probabilistic and analytic proofs above are for review and are outside that formalization.
