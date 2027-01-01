# Checks of the exchange geometry and growth estimates

27 December 2026 (New York) · [Regional argument](WILSON_REGIONAL_RESAMPLING.md) · [Script](scripts/wilson_regional_geometry_checks.py) · [Output](data/wilson_regional_geometry_checks.json)

The script builds 24 short-ball graphs in 12 pairs on two-dimensional tori and evaluates the [exchange rule](WILSON_LOCAL_EXCHANGE_RULE.md) for both internal and external target types. Among 8,425 ball labels, 702 belong to small components. All small components have a common decision at every radius. The 1,593 cuts counted over the candidate radii satisfy the sum-of-diameters bound. The common minimizing radius is tested for each pair. In 240 site tests, deleting every label centered farther than twice the diameter threshold leaves the local decision unchanged. The construction in the proof has additional margin for the local tests determining which labels exist.

The four-dimensional check covers 38,416 combinations of offsets and nearest-center parities, including ties, and 624 nonzero displacements in a same-color grid. Exact arithmetic also checks the accumulated exponents, the three successive log costs on 99 test scales, and 552 finite tridiagonal examples of exponential decay for unrestricted Gaussian coordinates. The latter use the end-to-end inverse entry of a matrix with diagonal $a\ge3$ and unit off-diagonals in absolute value, via its leading principal determinants. The analytic hard-wall argument is separate.

~~~sh
python3 -B scripts/wilson_regional_geometry_checks.py
~~~
