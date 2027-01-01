# Guide to the covariant lower bounds

27 December 2026 · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Matching upper bound](WILSON_MESOSCOPIC_GUIDE.md)

## 1. Scope

There are two different laws. Independent observations of arbitrary predictors have a uniform lower bound, including conditional on those predictors. The homogeneous four-dimensional Wilson law gives a different constant through an interior Gaussian computation. Both give probabilities for simultaneous low Neumann eigenvalues on disjoint boxes with sides proportional to the square root of the precision. The Wilson result applies to a spatial slice as well as to the whole lattice. All energies use one positive bond per direction, no division by the degree, and the fundamental quaternion coefficient $b$.

1. [Almost parallel sections](WILSON_PARALLEL_SUBSPACE.md) handles backgrounds with a changing number of parallel sections and removes a possibly large Gaussian remainder by discarding at most three more dimensions.
2. [Independent observations](WILSON_ISOTROPIC_ROTATION_NOISE.md) handles arbitrary centers and linkwise precisions at most $B$, giving $8(d-1)/B$ to leading order in the lower bound.
3. [Interior Gaussian modes](WILSON_INTERIOR_GAUSSIAN_MODES.md) takes the conditional Wilson integral with near-flat exterior boundary. [The cycle trace](WILSON_CYCLE_COVARIANCE_TRACE.md) gives the sharp leading constant $8(d-1)G_4$ for that test.
4. [Covariant energy density](WILSON_COVARIANT_ENERGY_DENSITY.md) treats the simultaneous probability for the actual laws. At fixed tolerance the exponent per box is of order $B^{d/2}$, with $B=b$ for Wilson.
5. [Conditional gradients](WILSON_GRADIENT_FLOOR.md) gives a gain in a term of the sampled gradient comparison. The observed field bound needs no assumption on the earlier history. Controlling the correction in the opposite direction is still required.

## 2. Checks

* [Rotation tests](scripts/wilson_rotation_noise_tests.py) and [output](data/wilson_rotation_noise_tests.json) cover the three low eigenvalues on finite graphs, rank counts, projection losses and numerical convolution integrals.
* [Cycle tests](scripts/wilson_cycle_trace_tests.py) and [output](data/wilson_cycle_trace_tests.json) cover the open Hodge rows, cycle covariance comparisons, the scalar heat integral and the polynomial moments. The lazy walk return moments in that script are exact fractions. Fourier and matrix comparisons use floating point.
* [Lean algebra](UnifiedTheory/Audit/WilsonParallelChecks.lean) and [axiom queries](scripts/CheckWilsonParallelChecks.lean) check 14 component identities and implications. The probability, conditional Laplace asymptotics, geometry and limiting arguments are in the notes.

The lower bound is useful for adjoint differences in multiscale estimates. Its scale by itself does not give a Yang–Mills mass.
