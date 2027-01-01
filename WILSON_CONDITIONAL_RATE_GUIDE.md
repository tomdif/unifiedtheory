# Guide to conditional heat in a Wilson box

27 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Gauge input](WILSON_STRONG_GAUGE_GUIDE.md)

## 1. What changes at fixed exterior

On the ordinary four-dimensional $SU(2)$ Wilson law, $B=\sqrt b$, take $B\le m\le B^{1+1/10000000}$ and periods greater than $400m$. Fix all links with neither endpoint in the interior $m^4$ vertex cube. Conditional diffusion resamples the remaining links. It preserves the gauge symmetry at the interior vertices. All estimates average over the actual exteriors.

1. [Relative edges](WILSON_RELATIVE_WILSON_EDGES.md) account for the normal boundary terms. [The spatial square](WILSON_RELATIVE_SPIN_SQUARE.md) controls the failure of a full gradient projection near the boundary.
2. [Interior derivative tests](WILSON_INTERIOR_WARD_TESTS.md) use the restricted vertex and link spaces and keep the integration by parts on full conditional fibers.
3. [The conditional quotient](WILSON_CONDITIONAL_BOCHNER_RATE.md) is bounded below by $3\pi^2 b/m^2-C B^{-1/4000000}$ under a relative polynomial moment condition on the gradient.
4. [Heat and the spectral band](WILSON_CONDITIONAL_SPECTRAL_BAND.md) remove that moment hypothesis for bounded invariant input readings. For any fixed $D>0$ and $0<\eta<3\pi^2$, the spectral weight on $[B^{-D},(3\pi^2-\eta)b/m^2]$ falls faster than every inverse power. After time $(m^2/b)(\log B)^2$ the gradient energy has this decay. Positive rates below every fixed polynomial cutoff require a separate argument.

In particular neither the spectral bound nor the heat gradient estimate alone gives a conditional variance estimate. Configuration diffusion time also differs from physical time separation. The mass gap in the continuum remains open here.

## 2. Checks

[Finite checks](scripts/wilson_relative_edge_checks.py) and [output](data/wilson_relative_edge_checks.json) exercise the boundary divergence against random adjoint transports, the cross products at deleted jumps, the flat sine constant, the finite projection defect and both gauge identities on free edges. [The Lean module](UnifiedTheory/Audit/WilsonRelativeBochnerChecks.lean) with [queries](scripts/CheckWilsonRelativeBochnerChecks.lean) covers 15 algebraic deductions including a finite spectral sum comparison. The checks cover only these individual steps. Analytic estimates and the passage to the full probability law are in the notes.

