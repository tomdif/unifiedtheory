# Geometry and arithmetic for the interface comparison

27 December 2026 (New York) · [Interface comparison](WILSON_REGIONAL_INTERFACES.md) · [Iteration](WILSON_REGIONAL_AREA_BOUND.md) · [Program](scripts/wilson_regional_area_checks.py) · [Data](data/wilson_regional_area_checks.json)

The four-dimensional partition is a direct product of one-dimensional intervals. The program checks 1,326 axis splittings on 192,738 nearest-center intervals, with exact closed endpoints. Every interval left after marking the interfaces fits inside the specified reduced child interval. The four-dimensional cell count in the data is computed from the axis counts. It is not a separate enumeration of those cells.

At shallow depth it counts crossing squares by the interval of prefix lengths on which each can cross. This covers 188,298 squares for side lengths one through ten ticks, including incident squares at the boundaries. A separate exact test on 669,888 ordered exchanges of pairs of pinned binary chains checks the inverse and the weight ratio at the remaining internal cut. The exponent test verifies ten iterations by rational arithmetic, including $p_j=3\cdot 4^{j+1}/(4^{j+1}-1)$ from $p_0=4$.

The finite tests check these parts of the comparison. They do not address the analytic hypotheses or the strict mass estimate.

~~~sh
python3 -B scripts/wilson_regional_area_checks.py
~~~
