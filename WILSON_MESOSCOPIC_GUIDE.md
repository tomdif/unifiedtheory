# Guide to the spectrum on growing Wilson boxes

27 December 2026 · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Conditional and lower-tail estimates](WILSON_PARALLEL_GUIDE.md)

## 1. Main result and interpretation

For a spatial slice of an ordinary four-dimensional $SU(2)$ Wilson sample the bottom of the adjoint scalar spectrum is asymptotically $16G_4/b$ in probability when all periods are large compared to $\sqrt b$ and the log spatial volume is $o(b^{3/2})$. This settles the leading coefficient suggested by [Route C, Wave 23 §1.3A](mass_gap_swarm_20261221/route_c_crossover/WAVE23_COVARIANT_NEUMANN_GAP_AND_ZEEMAN_TEST.md) in the specified joint limit. The four-dimensional counterpart uses $24G_4/b$ and log volume $o(b^2)$. Low level counts per scaled volume require only the lower size assumption.

The steps are as follows.

1. [Local curl law](WILSON_LOCAL_CURL_LIMIT.md) identifies the full fixed-patch law by integration by parts and rules out harmonic modes by testing a line of faces.
2. [Projected patch frames](WILSON_PROJECTED_PATCH_FRAMES.md) get the optimal energy in the iterated limit and control the distance to a coordinate path. [Overlapping frames](WILSON_OVERLAPPING_COLOR_FRAMES.md) keep that energy on growing patches by a sum of small derivative errors at successive doublings.
3. [Saturation](WILSON_ADJOINT_SATURATION.md) separates a positive local cost and a derivative cost on the same edges. The trace bound yields a matrix energy law and a vanishing projected derivative.
4. [Form limit](WILSON_MESOSCOPIC_FORM_LIMIT.md) proves compactness in these frames, a lower bound for all sequences of bounded energy and recovery of all continuum tests.
5. [Spectrum](WILSON_MESOSCOPIC_SPECTRUM.md) treats boundary conditions, the bottom on large tori, counts and heat traces. For fixed $L$ the limit of $bK_U$ on a cube of lattice side asymptotic to $L\sqrt b$ has the low levels of three copies of $-\Delta+a$ on $(0,L)^d$.

## 2. Checks and boundary of the claim

* [Frame tests](scripts/wilson_frame_patching_tests.py) and [output](data/wilson_frame_patching_tests.json) exercise the projected frames, gauge transformations, averaging, and difference identities.
* [Spectral tests](scripts/wilson_mesoscopic_spectrum_tests.py) and [output](data/wilson_mesoscopic_spectrum_tests.json) check finite eigenvalue bracketing, heat domination and the affine subtraction inequality for synthetic connections.
* [Lean algebra](UnifiedTheory/Audit/WilsonMesoscopicChecks.lean) and [axiom queries](scripts/CheckWilsonMesoscopicChecks.lean) check 15 identities and implications. The limiting theorems and probabilistic ingredients are mathematical arguments in the notes.

The finite diagnostics are numerical. They do not simulate a continuum limit. The random operator is the scalar covariant Laplacian acting on a color probe in a sampled background. A gauge-field Hessian can have additional spin terms, and the gauge-invariant time evolution acts on a different state space. Neither is covered by the scalar result.
