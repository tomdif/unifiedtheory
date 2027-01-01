# Checking the wall projections and the sweep

27 December 2026 (New York) · [Experiment](WILSON_WALL_LOOP_TEST.md) · [Program](scripts/wilson_wall_operator_checks.py) · [Results](data/wilson_wall_operator_checks.json) · [Lean](UnifiedTheory/Audit/WilsonWallOperatorChecks.lean) · [Axioms](scripts/CheckWilsonWallOperatorChecks.lean)

The checks address finite operators and the numerical conversions. The four-dimensional Wilson inequality in the experiment remains open.

* On 15 positive binary models with five variables, the program computes the true conditional expectation matrices using integer weights and exact fractions. Each model has a fixed boundary variable, two wall variables, and two conditionally independent cell variables. The 45 projections commute with the wall projection and the products give exactly the retained wall projections. Two positive semidefinite forms per model check $K\ge I-P_W$ and $(K^2-K)(I-P_W)\ge0$ in the probability inner product. The program then adds a coupling across the wrong wall. The identity fails in each of the 15 negative controls.
* Six correlated chains have a positive deficit after a short initial evolution. Inclusion and exclusion gives the contribution of words refreshing every box, of length up to 179. All six meet [the lower bound](WILSON_WALL_COVER.md) and the omitted positive kernels have the stated row mass bound. The comparison uses the unnormalized covered contribution.
* All ten choices in the [threshold data](data/wilson_cube_threshold_checks.json) give the recorded pairs of integer lags. The exponential comparison uses the cubic Taylor lower bound for $\exp(3/2)$.
* The eleven Lean statements include the real inner product space calculation dropping the orthogonal complement, the linear identity for a killed sector, the scalar deficit inequalities, the sign margin and two arithmetic checks on lags. They leave the disintegrations, geometry, and Wilson estimates to separate arguments.

~~~sh
python3 -B scripts/wilson_wall_operator_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonWallOperatorChecks.olean UnifiedTheory/Audit/WilsonWallOperatorChecks.lean
lake env lean scripts/CheckWilsonWallOperatorChecks.lean
~~~
