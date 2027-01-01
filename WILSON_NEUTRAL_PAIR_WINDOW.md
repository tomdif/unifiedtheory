# Wilson plaquette correlations on both sides of the cube-root scale

29 December 2026 · Proof for review · [Separated products](WILSON_NEUTRAL_WINDOW_PRODUCTS.md) · [Spectra](WILSON_NEUTRAL_SPECTRAL_WINDOW.md) · [Beyond the window](WILSON_BULK_NEUTRAL_DECAY.md)

## 1. What is obtained

Take the four-dimensional isotropic $SU(2)$ Wilson law with half-trace coefficient $b$, probability Haar and $X_f=b(1-\operatorname{Re}U_f)$. Write $S=\lfloor b^{1/3}\rfloor$ and $r=1+|x|_\infty$ for the distance of face bases plus one. Use either a periodic rectangle of even periods at least $C_* S\log(2b)$, or any periodic Gibbs state on $\mathbb Z^4$ by [the extension of midpoint domination](WILSON_BULK_MIDPOINT.md). In the time-stationary case with the same spatial margins take the limit of even time periods first. Throughout $b$ is sufficiently large.

Let $\Pi$ be the infinite lattice curl projection on oriented faces, using positive plaquettes once per coordinate pair. For $r\le S/10$ the [separated product calculation](WILSON_NEUTRAL_WINDOW_PRODUCTS.md) gives
$$
        \boxed{\displaystyle
    \left|\operatorname{Cov}(X_f,X_h)-\tfrac32\Pi_{fh}^2\right|
                                   \le C b^{-1/2} r^{-13/2}.}       \tag{1}
$$
Lift the displacement to its short representative. The error divided by $r^{-8}$ tends to zero throughout $r=o(b^{1/3})$, including growing separations. This also holds for any fixed number of centered energies with comparable separations, using the corresponding Gaussian cross pairings and scale $r^{-4k}$. The estimate is off the collision diagonals in its continuum interpretation.

For **infinite lattice periodic Gibbs states**, the [large-distance bound](WILSON_BULK_NEUTRAL_DECAY.md) is
$$
     \boxed{\displaystyle
        |\operatorname{Cov}(X_f,X_h)-a_b|
                   \le C\left(r^{-8}+b^{-2}r^{-2}\right)
                       \qquad(r\ge1).}                             \tag{2}
$$
The subtracted quantity $a_b\le C b^{-8/3}$ is the variance of the common invariant component. It vanishes in translation-ergodic states. For differences of orientation averages in a unit four-cell the bound instead is $C(r^{-8}+b^{-4/3}r^{-4})$ with no subtraction. The [prediction remainder](WILSON_PREDICTION_REMAINDER.md) gives a finite-range approximation from below to the covariance as a quadratic form at every coefficient. [The bulk rates](WILSON_BULK_NEUTRAL_RATES.md) quantify the five orientation channels and the exceptional scalar response.

For the original local scalar energy, with the two temporal offsets averaged as in [the transfer calculation](WILSON_NEUTRAL_SPECTRAL_WINDOW.md#1-slice-and-slab-observables), the neutral energy-momentum measure in $n$-step units, multiplied by $n^8$, has the limit
$$
              \frac{3}{512\pi^5}(E^2-|p|^2)^2
                            \mathbf1_{E>|p|}\,dE\,d^3p             \tag{3}
$$
for $1\ll n\ll b^{1/3}$. Convergence holds after every fixed positive exponential time tilt. In the infinite-volume clock, removing the invariant projection gives an [upper bound on the energy weight](WILSON_BULK_NEUTRAL_DECAY.md#4-low-positive-energies-in-an-infinite-volume-clock) through $\epsilon\le1$ of $C(\epsilon^8+b^{-2}\epsilon^2)$ even below the scale of (3).

## 2. How the small covariance becomes visible

An approximation of two local energies in ordinary $L^2$ can easily have an error larger than their covariance. Instead [retain the terminal square](WILSON_NEUTRAL_REPLACEMENT.md) when squaring the corrected force. After centering, this replaces the energy by the square of an annular curvature average inside the expectation given distant links. Its error is $O_p(b^{-1/2}r^{-3}+b^{-1}r^{-1})$ on a patch of size a fixed fraction of $r$. For separated points one first conditions outside disjoint patches. Each of the other conditional expectations is already $O_p(r^{-4})$.

Only after taking those products do we [move the smoothed squares into one gauge](WILSON_CURVATURE_FRAME_COMPARISON.md). The [Gaussian recursion](WILSON_SMOOTH_WINDOW_WARD.md) uses zero divergence of both parts of the corrected link vector. The lattice Gaussian cross covariances are **unchanged** by the smoothing because $\Pi\Delta G_r$ is a compactly supported curl. Centering removes the same-site contractions. These facts yield (1).

The same recursion and path comparison extend the smooth-test Maxwell limit of [the earlier window](WILSON_MAXWELL_WINDOW.md#1-the-field-measured-in-the-original-law) to $n=o(b^{1/3})$. Indeed each sampled smooth test there uses $w_i=n^{-4}f(i/n)$ in the notation of the recursion, so all its joint moments differ from the projected Gaussian moments by $O_f(b^{-1/2}n^{3/2})$. The Fourier limit and local negative Sobolev tightness follow by the same [bounded-row argument](WILSON_MAXWELL_WINDOW.md#4-the-limit-and-its-topology), since multiplying a smooth cutoff by any Fourier character preserves the required uniform bound on the weights. This is a statement about bounded sampled weights, with no comparison for all concentrated unit rows at this larger scale.

For (2), the residual covariance outside a finite-range part is positive because it is the covariance of the predictions. The two signs of reflection and [third divided differences in the clock angle](WILSON_CLOCK_INTERPOLATION.md) control its density. Averages on distant boxes are then estimated by Fourier integration. Reflection in several directions bounds the oscillation about those averages using the correlation at a smaller fixed fraction of the distance. Iteration gives the stated pointwise powers.

## 3. Checks and limitation

* [Local checks](scripts/wilson_neutral_window_checks.py) cover 108 disjoint stencil comparisons, an overlap control, centered Gaussian products and independent checks of the two spectral densities. See the [record](data/wilson_neutral_window_checks.json) and [13 Lean deductions](UnifiedTheory/Audit/WilsonNeutralWindowBounds.lean).
* [Bulk checks](scripts/wilson_bulk_neutral_checks.py) include 288 rational sign and ratio checks, the two-preimage calculation and the distance iteration. See the [record](data/wilson_bulk_neutral_checks.json) and [14 Lean deductions](UnifiedTheory/Audit/WilsonBulkNeutralBounds.lean).

The calculations do not certify the analytic proof. In particular the midpoint extension, uniform chart estimates and the passage through the reflected spaces warrant separate review. Positive spectral weight can approach zero energy while obeying (2) and (3). The physical continuum construction, its normalization and a positive lower edge in every required channel remain open.

