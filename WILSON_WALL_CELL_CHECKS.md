# Wall geometry checks

27 December 2026 (New York) · [Cell argument](WILSON_CELL_WALL_REDUCTION.md) · [Records](WILSON_WALL_LOOP_RECORDS.md) · [Program](scripts/wilson_wall_cell_checks.py) · [Results](data/wilson_wall_cell_checks.json)

The program enumerates 164,016 unit plaquettes on three test grids with two or three update centers per axis. It checks the exact partition of nonwall links, incident stars at all interior vertices, the set of updates containing each cell, and separation of active and held links in the action. Some small geometries have a cell of width one tick in two or more axes. The first test code expected that every cell owned an off-wall link. This failed there. The corrected check allows exactly those empty interiors. Their conditional law is trivial.

A separate test builds 32 wall complexes, including outer boundaries and box exteriors, using two, three and four update centers per axis. It checks connectivity, coverage of all remaining vertices by three-faces, and that the binary span of square boundaries equals the entire cycle space by exact elimination over $\mathbb F_2$. The three- and four-center checks reduce placements by reflection and permutation symmetry. The [general argument](WILSON_WALL_LOOP_RECORDS.md#1-the-graphs) uses the topology of the complement for arbitrary sizes.

~~~sh
python3 -B scripts/wilson_wall_cell_checks.py
~~~
