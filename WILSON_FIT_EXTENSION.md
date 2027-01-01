# Three further iterations from the Wave 62 checkpoint

25 December 2026 EST · Numerical diagnostic · [Driver](scripts/wilson_fit_extension.py) · [Data](data/wilson_fit_extension.json) · [Population limit](WILSON_FIT_LIMIT.md)

## 1. What was run

[Route F Wave 62](mass_gap_swarm_20261221/route_f_formal_comp/WAVE62_E113_OPNORMS_MIDDEG_AND_ITERATED_RG_LAB.md#41-complete-non-abelian-4d-su2-iterated-trajectories-b_0--300-400-600) stopped the $b_0=6$ trajectory at $k=10$. The reported $k_*=13$ was extrapolated by matching to earlier trajectories. Start at its [stored output](mass_gap_swarm_20261221/route_f_formal_comp/wave62_mechanism_discovery_results.json), including the two mean traces, eight couplings and $\beta_{\rm eff}=2.5544\ldots$ rounded here to $2.554$.

Use [the same C kernel](mass_gap_swarm_20261221/route_f_formal_comp/_wave62_iterated_rg_kernel.c#L1022) compiled from source in a temporary directory, initializing the path table before worker threads. The first seed family continues the index scheme of the original, the other two use new offsets. In each of three continuations, each step has 12 new $8^4$ chains with Haar starts, 45 warmup sweeps, the original five center measurements and 25 measurements spaced by two sweeps, with fresh $4^4$ observations. Solve the eight-dimensional system **per chain**. For the next step use the mean fitted coefficients and output plaquette means, as in Wave 62. No original files are changed.

## 2. Measured scalar

| Seed offset | Step 11 | Step 12 | Step 13 |
|---:|---:|---:|---:|
| 640000 | $2.104\pm0.024$ | $1.352\pm0.033$ | $0.290\pm0.018$ |
| 3400000 | $2.124\pm0.031$ | $1.407\pm0.021$ | $0.350\pm0.026$ |
| 4400000 | $2.098\pm0.019$ | $1.410\pm0.024$ | $0.301\pm0.029$ |

All three cross the fitted scalar $1.020$ at step 13. Errors above are sample standard errors over chains conditional on that step's input. They exclude earlier uncertainty, equilibration, finite volume and model projection. In particular all three share the step-10 estimate. The spread of outputs at 13 is appreciable compared with the within-step errors.

| Seed offset | $E\tau_s$ | $E\tau_t$ | Spatial and temporal stiffness at identity from (4) of [the fit calculation](WILSON_FIT_LIMIT.md#2-regular-coordinates-for-a-singular-fit) | Coefficient of time-plane rectangles |
|---:|---:|---:|---:|---:|
| 640000 | $.16387$ | $.04757$ | $.41786,\ .20129$ | $-.000333$ |
| 3400000 | $.16703$ | $.04915$ | $.48080,\ .20097$ | $-.001511$ |
| 4400000 | $.16406$ | $.04714$ | $.44564,\ .18406$ | $-.009018$ |

The stiffness calculation here uses each chain's actual centering constants. The output is an anisotropic local action with extra terms, including a negative coefficient for the rectangles of temporal extent two. Wilson bounds at the displayed scalar do not apply directly. In addition, all steps use resampled actions on a fresh fixed lattice. An analysis of the exact multi-step observation law would have to bound the effect of every such replacement, including the long-distance information lost by the fit.

Reproduce with `python3 -B scripts/wilson_fit_extension.py`. The C library, compiler flags, floating arithmetic and choice of linear algebra can affect the realized chains. The stored result includes a digest of the input C source and all endpoint parameter vectors.

