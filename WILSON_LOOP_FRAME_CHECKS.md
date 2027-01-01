# Finite checks of the spatial frame reconstruction

27 December 2026 (New York) · [Script](scripts/wilson_loop_frame_checks.py) · [Counts](data/wilson_loop_frame_checks.json) · [Adjoint loops](WILSON_LOCAL_LOOP_FRAMES.md) · [Fundamental loops](WILSON_SPATIAL_LOOP_READINGS.md)

Use periodic spatial sides 4 and 5 with time thickness 1, 2 and 3 sites and open time ends. On each of the six graphs draw independent unit quaternions by normalizing real Gaussian vectors. Use the three spatial plaquette quaternions at each site and their transports to neighboring sites. The loop readings are computed by quaternion multiplication. A second calculation forms the target matrices by acting on the quaternion basis, using the actual vector columns and taking a polar decomposition at each site.

For the fundamental readings and the adjoint readings test the Gram formulas and link rotations before rounding and after rounding down at $2^{-44}$. In total there are 2,268 site frames and 15,876 link comparisons. In 8,020 of the latter the intermediate orthogonal matrix has negative determinant. The script tests the repaired rotations against the targets in the consistently oriented gauges. If $\zeta$ is the smaller singular floor of the two endpoint frames, the observed maximum entry error times $\zeta^2$ was below $10^{-10}$ in each case. These are floating-point tests with a fixed seed. No uniform error exponent is inferred from them. In addition, 256 pairs of integer quaternion components check the adjoint inner-product identity exactly.

For the sign step apply fresh site gauge changes, flip arbitrary link lifts four times on each graph and determine the face equations from the measured scalar signs. Solve by exact binary elimination. The face system has rank $|E|-|V|-2$ in each instance. Independently check that the residual changes equal vertex signs and three seam flips by solving a **second** binary system, of rank $|V|+2$. Verify the recovered scalar values for 20,412 plaquettes over 24 trials. The sign test isolates the ambiguity for exact lifts. The analytical tolerance for inexact lifts is in [the reconstruction proof](WILSON_SPATIAL_LOOP_READINGS.md#2-a-deterministic-reconstruction-on-the-quotient).

~~~sh
python3 -B scripts/wilson_loop_frame_checks.py
~~~

The test data are synthetic fields, with no claim about covariance or mixing in a Wilson ensemble. See also [the Lean and sector checks](WILSON_QUOTIENT_CHECKS.md).
