# CDT as a dynamics for the causal order (2026-11-23)

Question: the free-downset growth law gives an INVERTED dimension
profile (UV ~2.5 -> IR ~1.7; HOW_TO_GET_4D.md).  Is that the dynamics
or the instruments?  Test: sample causal dynamical triangulations,
read off the link-path causal order (x < y iff a future-directed path
of timelike links joins them), run the repo's instruments on it.

Not a derivation of quantum gravity, and not 3+1: this is 1+1
(calibration) and 2+1 (first case with a non-trivial answer).

## Stage 1: 1+1 (exact sampler, no Monte Carlo)

`cdt_causal_order_2d.py`, log `logs_cdt_causal_order_2d.txt`.
Uniform plane trees <-> causal triangulations; 6 geometries of
131,072 vertices; flat light-cone lattice as calibration column.

| instrument                              | CDT         | flat        |
|-----------------------------------------|-------------|-------------|
| d_s, Hasse graph (sigma 48-512)         | 2.01-2.03   | 2.00        |
| d_s, full triangulation (sigma 64-512)  | 2.00-2.02   | 2.00        |
| V(L) log-slope, L = 48-128              | 1.87-2.05   | 1.72-2.21   |
| Myrheim-Meyer d_int, k ~ 4 -> 1024      | 1.52 -> 1.73| 1.62 -> 1.92|

- Spectral dimension reads the known answer (2).
- The Myrheim-Meyer chart reads LOW on lattice-like orders: the flat
  lattice itself reads 1.6-1.9, and CDT sits at ~1.7 up to k ~ 1000.
  A d_eff ~ 1.7 reading does not by itself separate "sub-2D" from
  "2D with strongly fluctuating cones".
- CDT d_int RISES with k; free growth falls.
- k >= 2048 bins (1.95, ~2.2) come from proper times where 40-50% of
  samples were discarded for wrapping the spatial circle; unverified.

## Stage 2: 2+1 (public Monte Carlo, Brunekreef-Goerlich-Loll)

Code: github JorenB/3d-cdt (arXiv:2310.16744), k0 = 3.0, S^2 slices,
periodic time.  `cdt_causal_order_3d.py`, `cdt_dual_spectral_3d.py`.

Thermalisation note (cost three runs): started from the minimal
configuration at N31 = 32k-64k the slice profile FREEZES (no stalk
after 5,200 sweeps of 1e6 moves).  What works: equilibrate at
N31 = 4,000, T = 64 (blob + stalk forms in 2,000 sweeps), then raise
the target volume to 32,000 from that configuration.

Blob run (N31 = 32,000, N3 ~ 104k, N0 ~ 16k, T = 64; 10 configurations
for the order instruments, 4 for the dual graph):

- Volume profile: stalk of 4 vertices/slice, blob ~27 slices,
  cos^2(t/11.6) fit R^2 = 0.944 (the de Sitter shape).
- Dual-graph spectral dimension (the literature instrument):
  1.79 (sigma 4) -> 2.47 (32) -> 2.80 (128) -> 3.01 (256) ->
  3.15-3.18 (512-1024), then finite-size decline.  UV ~2 -> IR ~3:
  the published dimensional flow, reproduced.
- Vertex-graph spectral dimension (Hasse and full): overshoots, peak
  4.1-4.5 at sigma ~ 8-12, falls through 3.06 at sigma = 96, floor-
  limited beyond ~190.  No plateau at 3 at this size.
- Myrheim-Meyer d_int(k): 1.62 (k~4) -> 2.98 (64) -> 3.63 (256) ->
  4.1 (1024-2048).  Rises with scale, overshoots 3.
- V(L) log-slope: 1.3 -> 3.0 (L=5) -> 5+ (L>=8).
- Light cones fill a whole spatial slice by L = 8-10 (9% at L=8,
  67% at L=10), so every bin above a few hundred elements is
  contaminated by the finite slice.

A no-stalk run (T = 32, same volume, `logs_cdt_causal_order_3d_T32.txt`)
gives the same order and vertex-graph numbers to within ~0.1-0.3.

## Reading

1. CDT dynamics flows UP with scale on every instrument, in both
   dimensions; free growth flows down.  With stage 1 this says the
   inverted flow is the growth law, not the estimators.
2. Only the dual-graph walk lands on the right IR dimension (3).  The
   link-path causal order and the vertex graphs overshoot (~4) at the
   sizes reachable here; the order window closes at L ~ 8 because
   cones swallow the slice.  Whether they settle to 3 at larger volume
   is open.
3. The link-path order of a CDT is therefore not yet shown to be a
   faithful causal set: the Myrheim-Meyer chart reads 1.7 where the
   truth is 2 (stage 1) and ~4 where the truth is 3 (stage 2).

## Not done

3+1 (no usable public code found beyond an old LISP implementation);
finite-size scaling in 2+1; other k0; any link from CDT to the repo's
growth law beyond this side-by-side measurement.

## Stage 3: does the 2+1 path integral give back the reduced Einstein action?

`cdt_minisuperspace_3d.py`, log `logs_cdt_minisuperspace_3d.txt`.
One chain of 9,000 sweeps from the thermalised blob (first 500
dropped), slice volumes recorded every sweep, each configuration
aligned on its centre of volume.  Blob-width autocorrelation time
~418 sweeps, so only ~10 independent samples of the slow modes.

A. Mean shape (35 blob slices, 3 parameters each, 10-block errors):

| shape                        | chi^2/dof | R^2    |
|------------------------------|-----------|--------|
| cos^2 (round S^3, Einstein)  | 1.71      | 0.9986 |
| cos^3 (3+1 de Sitter form)   | 5.40      | 0.9962 |
| cos                          | 12.74     | 0.9916 |
| gaussian                     | 21.25     | 0.9877 |
| semicircle                   | 74.56     | 0.9389 |

B. Fluctuations: var(V_{t+1} - V_t) against local volume over a x26
range of volumes: log-log slope 0.924 +- 0.025.  Einstein kinetic
term predicts 1; 0 and 2 are excluded.  The value is 3 sigma short
of 1.  Not checked: integer-slice alignment adds variance where the
profile is steep (the small-volume flanks), which would pull the
slope below 1; var/(sum) is indeed larger on the flanks (4.8 vs 3.5).

Reading: registered reading (ii), partial.  The classical solution is
recovered (cos^2 beats every rival).  The kinetic-term exponent is
close to but not within error of 1.  This reproduces a known CDT
result (Ambjorn-Jurkiewicz-Loll 2001) on our own ensemble; it is not
a derivation of quantum gravity: one coupling, one volume, 2+1 only,
a conformal-mode-only (minisuperspace) check with no test of
transverse degrees of freedom, and no continuum limit taken.

## Stage 4: a 3+1 code written from scratch (`cdt_mc/cdt.cpp`)

No usable public 3+1 code was found, so `cdt_mc/cdt.cpp` is a new
dimension-generic engine (D = 3 or 4).  Every move replaces the star
of a face by a new ball with the same boundary; "bulk" Pachner moves
that create no spatial face plus "suspended" Pachner moves of the
spatial slice reproduce the standard sets ((2,6),(4,4),(2,3) in 2+1;
(2,8),(4,6),(2,4),(3,3) in 3+1).  Action: AJL,
S = -(k0+6 delta) N0 + k4 (N41+N32) + delta (2 N41+N32).
About 5e6 attempted moves per second.

Validation
- Integrity (adjacency, legal types, Euler, Dehn-Sommerville, spatial
  facets paired up/down) after every sweep in tests, both dimensions.
- Move-mix independence at fixed couplings: 3D N0 388.23(13) vs
  388.38(12), N22 813.2(1.1) vs 815.1(1.0); 4D N0 262.75(17) vs
  262.46(17), N32 1880.9(5.2) vs 1872.5(5.1).  (Blind to a constant
  factor per vertex, i.e. to the k0 convention.)
- Against the public 2+1 code at N31 = 4000, T = 64: agreement when
  my k0 = k0_public - ln 2: N22/N31 = 1.2123 (public 1.213), volume
  coupling ~1.37 (public 1.3785).  At equal nominal k0 they differ
  (1.07 vs 1.21).  Cause, from reading their source: their vertex
  add/delete acceptance uses N31/(N31+2) where exact proposal counting
  gives ~N31/N0 ~ 2.  Not confirmed with the authors.

3+1 run (k0 = 2.2, delta = 0.6, N41 = 40,000, N4 ~ 92,000, N0 ~ 6,620,
T = 48; grown from N41 = 4,000 with a 3,000-sweep volume ramp - a fast
ramp inflates the stalk; 6,000 recorded sweeps, 500 dropped):
- k4 ~ 0.32 in this convention (0.92 if delta multiplies only N41).
- Blob ~23 slices, stalk ~12 spatial tetrahedra per slice.
- Mean shape: cos^2 chi^2/dof 1.33, cos^3 (the Einstein prediction)
  2.37, gaussian 11.6, cos 15.2, semicircle 59.1.  cos^3 is NOT
  preferred over cos^2 here; ~8 independent samples, width still
  creeping (4.98 -> 5.12 slices).  Undecided.
- Fluctuations: var(V_{t+1}-V_t) vs local volume, slope 0.925 +- 0.058
  (Einstein kinetic term: 1).
- Dual-graph spectral dimension (5 configurations): 2.01 (sigma 4) ->
  2.55 (32) -> 2.89 (128) -> 3.15 (256) -> 3.39-3.41 (512-768), then
  finite-size decline.  Rises with scale; does not reach 4 at this
  volume.

Open: larger volume (run to N41 = 160,000 started 2026-11-23,
`cdt_mc/runs/v4_big.log`), longer chains to separate cos^3 from cos^2,
other couplings, and the link-path causal-order instruments in 3+1.

### 3+1 at four times the volume (N41 = 160,000, N4 ~ 364,000, N0 ~ 25,900)

`cdt_mc/runs/v4_big.log`, `logs_cdt_dual_spectral_4d_big.txt`,
`logs_cdt_minisuperspace_4d_big.txt`.  Same couplings, T = 48, ramp
2,000 + 2,000 thermal + 6,000 recorded sweeps of 4e6 moves.  Integrity
check passed at the end.

- NOT equilibrated in the slow mode: blob width by quarter 5.68 ->
  6.13 -> 6.40 -> 6.55 slices, autocorrelation ~900 sweeps.  The mean-
  shape test is invalid on this chain (no shape fits; gaussian 2.3,
  cos^3 3.6, cos^2 7.9 in chi^2/dof).
- Fluctuation slope 1.078 +- 0.085 (Einstein kinetic term: 1).
- Dual-graph spectral dimension (3 configurations, 64 walkers each):
  2.02 (sigma 4) -> 2.56 (32) -> 2.81 (128) -> 3.13 (256) -> 3.55 (512)
  -> 3.76 (768) -> 3.94 (1024) -> 4.01 (1536) -> 3.89 (2048), then
  finite-size decline.  The peak moved from 3.41 at N41 = 40,000 to
  4.01 here.  Published value (AJL 2005): 4.02 +- 0.1 at large scale,
  ~2 at short scale.
  Caveats: three configurations from one chain that is still relaxing;
  a peak, not a demonstrated plateau (in 2+1 the same instrument peaked
  slightly above 3, at 3.15-3.18); one volume step only.

A 30,000-sweep continuation (`cdt_mc/runs/v4_big2.log`) was started to
equilibrate the blob for the cos^3-versus-cos^2 test.

### 3+1 continuation chain (30,000 sweeps, `cdt_mc/runs/v4_big2.log`)

`logs_cdt_minisuperspace_4d_big2.txt`.  Integrity check passed.
- Blob width does not settle: by 2,000-sweep block it wanders
  6.9 -> 6.5 -> 7.7 slices; autocorrelation ~4,600 sweeps, so ~3
  independent samples in 30,000 sweeps.  The blob spans 36 of the 48
  slices, leaving ~12 for the stalk: T = 48 is too short for this
  volume.
- Mean shape: cos^2 chi^2/dof 0.69, cos^3 0.73 (indistinguishable);
  gaussian 3.9, cos 6.7, semicircle 25.6.  Errors from only 4 blocks.
- Fluctuation slope 0.981 +- 0.035 (Einstein kinetic term: 1).
The cos^3-versus-cos^2 question is NOT settled by this chain; it needs
larger T and many more independent samples.

## 3+1 shape test on a longer time circle (N41 = 40,000, T = 64, 60,000 sweeps)

Run: `cdt_mc/runs/v4_T64.log` (κ0 = 2.2, Δ = 0.6, κ4 ≈ 0.323; equilibrated at
N41 = 4,000, ramped to 40,000, 6,000 thermalization sweeps, 60,000 recorded).
Analysis: `logs_cdt_minisuperspace_4d_T64.txt`
(`cdt_minisuperspace_3d.py log burn 4 [core]`; the new `core` argument restricts
the shape fit to slices with <V> above that fraction of the peak).

Purpose: the earlier chains (T = 48) could not separate cos³ from cos². Here the
blob spans 23 of 64 slices, with a stalk of 13 per slice on either side.

Statistics: blob-width autocorrelation time ≈ 1,580 sweeps, so ≈ 19 independent
samples in the full chain. An early estimate of 63 sweeps from the first 5,000
sweeps was wrong (too short a window). Width by quarter: 5.60, 5.92, 6.06, 5.87
slices; the first quarter is narrower than the rest.

Mean shape, χ²/dof (3 parameters each):

| fit window                     | cos³ | gaussian | cos² | cos  | semicircle |
|--------------------------------|------|----------|------|------|------------|
| full chain, whole blob (23)    | 1.02 | 2.78     | 5.52 | 38.3 | 104        |
| second half, whole blob        | 0.35 | 3.62     | 2.13 | 24.5 | 78.6       |
| first half, whole blob         | 1.60 | 1.60     | 6.81 | 35.5 | 94.3       |
| full chain, <V> > 0.3 peak (15)| 0.45 | 0.48     | 0.69 | 3.61 | 33.9       |
| full chain, <V> > 0.5 peak (11)| 0.26 | 0.32     | 0.25 | 0.35 | 2.02       |

Fluctuations: log-log slope of var(V_{t+1} − V_t) against local volume
0.950 ± 0.044 (full chain), 0.978 ± 0.056 (second half), 0.940 ± 0.040 (first
half). Einstein kinetic term: 1.

Reading:
- cos³ is the only shape with an acceptable fit on the whole blob, in the full
  chain and in the second half. cos² is rejected on the whole blob (5.5).
- The discrimination comes from the flanks and tails. Restricted to the central
  11 slices, cos³, cos², cos and the gaussian are indistinguishable. So the
  result is "the blob's fall-off toward the stalk follows cos³, not cos²",
  not "the centre is measurably cos³".
- cos³ against the gaussian is the weak point: tied in the first half, cos³
  ahead by 10× in the second half, 2.7× overall, on ≈ 19 samples.
- The fluctuation slope agrees with 1 within about one standard error.

Limits: one coupling point, one volume, ≈ 19 independent samples; alignment is
to the nearest whole slice (smears the mean profile slightly); the first
quarter of the chain has a narrower blob, so thermalization may have been
incomplete there (the second-half fit is the cleaner one). The 3+1 moves still
have no independent cross-check against another code.

## Stage 5: the causal-set instruments on the 3+1 configurations

Script: `cdt_causal_order_4d.py` (3+1 port of `cdt_causal_order_3d.py`; reads
`cdt_mc` configs; uses the exact Myrheim–Meyer inverter
f(d) = Γ(d+1)Γ(d/2) / (2Γ(3d/2)) instead of the tabulated one; references are
sprinkled 4D Minkowski, cube-cone and 4D product order at matched k).
Outputs: `logs_cdt_causal_order_4d_T64.txt` (10 configs, N41 = 40k, T = 64,
N0 ≈ 6,650) and `logs_cdt_causal_order_4d_big.txt` (10 configs, N41 = 160k,
T = 48, N0 ≈ 25,900; only ≈ 3 of these are independent).

Registered reading that came out: (ii) overshoot, with (iii) no scaling window.

| instrument                         | N41 = 40k        | N41 = 160k       |
|------------------------------------|------------------|------------------|
| timelike links per vertex          | 11.6             | 12.0             |
| vertices in the largest slice      | ≈ 530            | ≈ 1,350          |
| cone fills its slice (>50%) by     | L = 5            | L = 6            |
| V(L) local slope, peak             | 6.6 (L 4→5)      | 7.0 (L 4→6)      |
| d_int, uniform pairs, peak         | 4.55 (k ≈ 256)   | 5.19 (k ≈ 512)   |
| d_int, fattest-of-6, peak          | 4.64 (k ≈ 256)   | 5.36 (k ≈ 512)   |
| d_int at the largest k             | 2.88 (k ≈ 2048)  | 3.58 (k ≈ 4096)  |
| d_s, Hasse graph, peak             | 5.99 (σ = 12)    | 6.12 (σ = 12)    |
| d_s, full vertex graph, peak       | 5.36 (σ = 12)    | 5.63 (σ = 12)    |
| d_s, dual graph (earlier sections) | 3.39–3.41        | 3.94–4.01        |

The sprinkled 4D Minkowski reference reads 3.9–4.1 at every k, so the inverter
itself is sound.

Reading:
- No instrument on the vertex order shows a plateau. d_int climbs from ≈ 2 at
  k ≈ 4 through 4 at k ≈ 64, overshoots, then falls once intervals wrap the
  whole spatial slice. Passing through 4 on the way is not a measurement of 4.
- The overshoot grows with volume (peak d_int 4.6 → 5.2–5.4, Hasse d_s
  6.0 → 6.1). It is therefore not a finite-size artefact that shrinks; at these
  sizes the trend is away from 4.
- Same pattern as 2+1 (overshoot to ≈ 4 against a target of 3). The cause is
  the same: a vertex has ≈ 12 timelike links, so a link-path light cone covers
  a slice of ≈ 10³ vertices in 5–6 steps. (An earlier version of this note
  said link-path causality is faster than the geometry's own light cone. That
  was wrong: see the next section.)
- The dual graph (fixed coordination 5) is the only instrument that reads
  ≈ 4, and only at N41 = 160k.

Conclusion: the link-path causal order of a 3+1 CDT configuration is not a
faithful causal set of the geometry at these volumes, so the repo's causal-set
instruments neither confirm nor refute dimension 4 here. This does not test
whether CDT and causal sets agree; it shows this particular translation
(vertices as events, timelike links as the order) does not carry the geometry.

Not tried: a causal order built from the simplices rather than the vertices
(dual-graph order, coordination 5). Sprinkling into the piecewise flat geometry
with true light cones was proposed here as the proper comparison; the next
section shows it cannot open a scaling window either.

Side note: the N41 = 160k vertex profile fits cos² better than cos³
(R² 0.998), consistent with the earlier finding that this ensemble is not
equilibrated in its time extent at T = 48.

## Why true light cones would not help: the slices are 5 links across

Script `cdt_light_cone_4d.py`, output `logs_cdt_light_cone_4d.txt`
(4 configurations per ensemble).

Argument. Timelike links are timelike curves, so the link-path order is
contained in the true causal order of the piecewise flat geometry. The true
light cone is therefore at least as wide as the link cone. Sprinkling points
and using true light cones can only make cones fill a slice sooner.

Outer estimate. For a (4,1) simplex with timelike link² = −αa², the slab height
is h = a√(α + 3/8) and a vertex's timelike neighbours sit at spatial radius
0.61a from its foot. For α ≤ 1 light reaches at most 1.17a per slab, inside
"timelike neighbours plus one spatial link" (≤ 1.61a). This is my estimate,
with α ≤ 1 assumed and hinge curvature ignored.

| measurement                              | N41 = 40k | N41 = 160k |
|------------------------------------------|-----------|------------|
| vertices in the central slice            | 537       | 1,362      |
| mean distance between two slice vertices | 3.11 links| 3.13 links |
| farthest vertex                          | 4.8 (max 6)| 5.2 (max 6)|
| vertices within 1 / 2 / 3 spatial links  | 8 / 124 / 374 | 9 / 259 / 954 |
| inner cone covers > 85% of slice by      | 4 steps   | 4 steps    |
| outer cone covers > 85% of slice by      | 2 steps   | 2 steps    |

Reading:
- A spatial slice is about 5 links across at both volumes. Multiplying the
  slice volume by 2.5 did not change the mean distance (3.11 → 3.13).
- The ball jumps from ≈ 8 vertices at one link to 124–259 at two: the slices
  contain very high-order vertices that connect most of the slice.
- So the true light cone, bracketed between the inner and outer cones, covers
  a slice within 2–4 time steps. No causal order on these configurations,
  however it is built, has room for a scaling window between the lattice
  scale and the size of space.
- A sprinkled causal set would add one thing: inside a single flat simplex it
  reads exactly 4. That would be the flatness of the building block, not an
  emergent dimension.

The sprinkling build was therefore not done. The outer-bound mode of
`cdt_causal_order_4d.py` (`--fat`) exists but its interval measurement was
stopped as too slow to be worth running; only its slice-size line was used.

What this leaves: at these volumes the 3+1 CDT geometry is 4-dimensional only
in its collective behaviour (volume profile, its fluctuations, dual-graph
diffusion at long times). It has no range of scales where a local order
measurement could see 4. Whether the slice diameter starts to grow at much
larger volume is not tested here.
