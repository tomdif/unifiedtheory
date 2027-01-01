# Wilson curvature, pressure and spectra below distance $\sqrt b$ by any fixed power

29 December 2026 · Proof for review · [Index](WILSON_MASS_GAP_PROGRESS.md) · [Previous window](WILSON_THREE_EIGHTHS_WINDOW.md)

## 1. Scope

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson law with weight $\exp(-\sum_f X_f)$, $X_f=b(1-\operatorname{Re} U_f)$ in unit quaternions. Let
$$
       B=\sqrt b,\qquad g=B^{-1},\qquad
       S=\lfloor B^{1-\sigma}\rfloor,\qquad 0<\sigma<1/4 .
$$
Fix $\sigma$ before sending $b$ to infinity. Use a periodic Gibbs state on the infinite lattice or an even periodic rectangle with shortest period at least $C_\sigma S\log(2b)$, increasing the constant for fixed geometric margins. Probability norms are in the original law. No estimate is asserted uniformly over pinned exteriors. The results below and their linked proofs are proposed for mathematical review.

* [Prediction](WILSON_SUBLINEAR_ACTION.md). For each fixed $p<\infty$, $p\ge1$, and exterior information beyond a sufficiently large multiple of $R$, $1\le R\le S$,
$$
        \big\|\mathbb E[X_f\mid\mathcal E]-3/4-c_2/b\big\|_p
                                                   \le C_p R^{-4}.
$$
The error at the top radius is $O_\sigma(b^{-2+2\sigma})$ with the same second coefficient as before.
* [Separated products](WILSON_SUBLINEAR_PRODUCTS.md). In a box of diameter $S/8$ and at distance $m-1$,
$$
        \operatorname{Cov}(X_f,X_h)=\tfrac32\Pi_{fh}^2
          +O\!\left(m^{-8}\left[(m/S)^2+B^{-\sigma}\log^C(2B)\right]\right),
            \qquad \Pi=d\Delta^{-1}d^*.
$$
There is a corresponding conditional result for every fixed number of centered energy insertions.
* [Consequences](WILSON_SUBLINEAR_SPECTRUM.md). In the full lattice the positive scalar spectrum at every scale $1\ll D\le b^{1/2-\varepsilon}$, for fixed $\varepsilon>0$, has the same limiting mass measure $3m^5\,dm/(512\pi^5)$ in the $d^3p/E$ convention, with $m$ here denoting mass. This includes the previous endpoint $D\asymp b^{3/8}$. For any $\eta>0$ the all-distance scalar covariance beyond its common invariant component is bounded by $C_\eta(m^{-8}+b^{-3+\eta}m^{-2})$ with $m$ again distance plus one. The pressure expansion through the inverse coupling has remainder $O_\eta(b^{-2+\eta})$.

## 2. Why the estimates can be iterated

The [signed row setup](WILSON_SIGNED_PATCH_ROWS.md) uses normalized tests of three quantities on one open patch of side comparable to $L$, $c\sqrt B\le L\le C S$. Their a priori sizes are allowed to grow. The double cubic in the force has two orderings. In [the summation argument](WILSON_REORDERED_CUBIC.md) the order depends on which factor was differentiated. This keeps a whole signed linear test or a whole controlled cross product inside the norm in every term. It permits [the corrected adjoint](WILSON_COMPARABLE_FORCE.md) to have two comparable radii.

For the transport, a derivative hitting a partner would lose one power of distance in a squared estimate. [An extra short insertion](WILSON_VARIABLE_TEST_ROWS.md) recovers it using two bounds on derivatives of field-dependent coefficients. In [the other derivative](WILSON_PATH_INSERTION.md) the prefix rotation need never be discarded, and only the suffix length costs a power. The resulting [three estimates on larger cubes](WILSON_SMOOTHED_PATCH_BOUNDS.md) can be iterated more than $2/\sigma$ times. The last term then vanishes by the initial polynomial bound. This step accounts for some of the dependence on $\sigma$.

[Interior log products](WILSON_INTERIOR_LOG_SQUARE.md) use a corrected velocity for the potential itself. [The frame estimate](WILSON_EXTENDED_GAUGE_DERIVATIVE.md) controls the wall layer of the derivative with the same signed row estimates. These two steps bound the terms that enter upon squaring the adjoint. The final comparison of deterministic coefficients, and the conditional replacement by local squares, are in the prediction proof linked above.

## 3. Reproduction and limitations

* [Signed tests and finite iteration](scripts/wilson_patch_iteration_checks.py) and [selected identities](UnifiedTheory/Audit/WilsonPatchIterationBounds.lean).
* [Path occurrences and endpoints](scripts/wilson_path_insertion_checks.py) and [selected identities](UnifiedTheory/Audit/WilsonPathInsertionBounds.lean).
* [Two nested insertions in four dimensions](scripts/wilson_comparable_force_checks.py) and [selected identities](UnifiedTheory/Audit/WilsonComparableForceBounds.lean).
* [Corrected velocity derivative and log projection](scripts/wilson_log_square_checks.py) and [selected identities](UnifiedTheory/Audit/WilsonLogSquareBounds.lean).
* [Exponent regions and action errors](scripts/wilson_sublinear_power_checks.py) and [selected identities](UnifiedTheory/Audit/WilsonSublinearPowerBounds.lean).

Run `python3 -B scripts/check_wilson_invariant_return.py` in the project root. Finite numerical checks include sign changes and altered suffixes that spoil a cancellation. Lean checks selected identities and implications. Neither verifies the full analysis or continuum limits.

All the distances above are still restricted to powers of the inverse bare coupling. The estimates give upper bounds on the positive energy infimum in lattice units. They leave open the existence of a nontrivial physical-scale theory and a positive lower bound on its spectrum outside the vacuum.

