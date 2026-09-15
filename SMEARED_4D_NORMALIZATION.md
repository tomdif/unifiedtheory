# The smeared 4D action-normalization scan: the gravitational phase is
# FALSIFIED as an admissible quantum phase, at every epsilon (2026-09-15)

Registered follow-up #2 of [`FOUR_D_ACTION_NORMALIZATION.md`](FOUR_D_ACTION_NORMALIZATION.md)
("the smeared-action variant of the scan (eps-dependence of the branching
set; does smearing shrink the window toward a point?)").

Scripts: `smeared_4d_normalization.py`, `smeared_4d_root_quantization.py`,
`smeared_4d_spine_eval.py`.  Logs: the matching `.log` files.
Vocabulary: DEFINITIONS.md.  **No new Lean theorem is claimed.**

## What was registered and why

The bare 4D check passed only BY MEMBERSHIP: 282/315 grid phases branch,
so a randomly chosen phase passes nine times in ten and phi4 = 4/sqrt6 =
1.63299 is barely constrained.  The reason 4D gives windows where 2D gives
a point is that SHARP 4D chain growth is action-free (the 2-chain carries
the same bracket as the point, gap 0), so the root cannot quantize the
phase.  Smearing lifts exactly that zero mode: the minimal-cover gap
becomes 1 - eps != 0 (`smeared_4d_gate.py`).  The registered question was
whether the branching set then contracts to a point, and where.

This unit combines two components that had never been run together: the
Dowker-Glaser smeared 4D weights of `smeared_4d_gate.py` with the
bi-normalized (double-conservation) branching machinery of
`four_d_action_normalization.py`.  Readings (A)-(D) were registered in the
script docstring before the run.

## The result is analytic, not numerical

The root has exactly two children -- 2-chain (mu = 1, gap 1 - eps) and
2-antichain (mu = 1, gap 1).  Double conservation is therefore THREE real
equations in TWO unknowns.  The linear part has determinant sin(eps phi),
so for sin(eps phi) != 0 the solution is unique,

    rho_chain =  sin(phi) / sin(eps phi),
    rho_anti  = -sin((1-eps) phi) / sin(eps phi),

and the Born equation collapses to a scalar condition on phi:

    R(phi, eps) = sin^2(phi) + sin^2((1-eps) phi) - sin^2(eps phi) = 0.

**At eps = 1 this is a TAUTOLOGY** (sin^2 phi + 0 - sin^2 phi = 0 for every
phi).  That is a one-line proof of the structural claim recorded in
`FOUR_D_ACTION_NORMALIZATION.md` -- "the 2D root-quantization mechanism has
NO 4D analogue" -- which was previously stated by inspection.  For eps < 1
the condition is nontrivial and its solution set is DISCRETE.

This is also why a grid scan is the wrong instrument, and the first one run
here reported EXISTS = 0 at every eps < 1 across phi in (0, 40] while the
sharp control gave EXISTS = 2001/2001 and BRANCHES = 77%: a measure-zero
solution set is invisible to grid membership.  Recorded because the
misreading is easy to repeat.

## The admissible set, exactly

Every positivity-admissible root is

    phi = 2 pi k          (rho = (0,1), antichain-deterministic root)
    phi = 2 pi k/(1-eps)  (rho = (1,0), chain-deterministic root),  k >= 1.

Verified by root-finding over (0, 40] at 14 values of eps; no others occur.
These are precisely the ENDPOINTS of the coherent theory's positivity
window (2 pi k, 2 pi k/(1-eps)) -- i.e. the "deterministic-root phases
phi = 2 pi j/(1-eps)" already probed by `physband_n7.py`.  Double
conservation selects the window endpoints and nothing else.

## VERDICT: registered reading (B), CONTRACTION ELSEWHERE

Smearing does close the window -- from 77% of (0,40] in the sharp theory to
a measure-zero set -- but not onto the gravitational phase.

**Every admissible phase is >= 2 pi = 6.28319, for every eps in (0,1).**
phi4 = 1.63299 lies BELOW the entire admissible set, by the factor
pi sqrt6 / 2 = 3.8477.  The inverse question confirms it: the only eps in
(0,1) making phi4 a root is eps* = pi/(2 phi4) = 0.961912, which is the
degenerate identity branch (eps phi = pi/2 makes R vanish for every phi)
and fails positivity, rho_anti = -0.062157.

The mechanical recalibration of reading (B) is phi* = 2 pi, giving
M_disc' = M_P / (2 pi 6^(1/4)) = 1.242e18 GeV against the bare-matching
2.435e18 GeV.  It is reported for the record and is NOT a rescue: the
recalibrated phase is a deterministic root.

## The verdict is covered by an existing Lean-verified theorem

Paper 1's Funding Theorem (`smeared_truncation2_infeasible`, Lean) proves
that no covariant quantum sector exists for cover winding W_0 phi < pi/2.
With W_0 = p_d eps and p_d = C_1 the layer-0 action coefficient (p_d = 1 in
4D; see the convention note below), the gravitational phase gives

    eps = 0.045  ->  A = W_0 phi4 = 0.0735   (21.4x below pi/2)
    eps = 0.050  ->  A = 0.0817              (19.2x below)
    eps = 0.055  ->  A = 0.0898              (17.5x below)
    eps = 0.0625 ->  A = 0.1021              (15.4x below)

so phi4 sits deep inside the sub-quadrant region the Funding Theorem kills.
Two independent routes -- the bi-normalized root condition above and the
coherent-family Funding Theorem -- return the same verdict.

## The constructive half: a broad 4D quantum sector on the spines

The smeared 4D bi-normalized theory is alive and NOT thin on the admissible
spines.  Depth 7, mass = 1.0000 exactly at every entry
(`smeared_4d_spine_eval.log`):

    eps = 0.05,  phi = 2 pi k/(1-eps):
      k=1  phi= 6.61388  effN(7)=   1.000  support(n=7)=  1   r(7)=0.2857
      k=2  phi=13.22776  effN(7)=  10.613  support(n=7)= 28   r(7)=0.3509
      k=3  phi=19.84164  effN(7)=  64.802  support(n=7)=160   r(7)=0.3814
      k=4  phi=26.45552  effN(7)= 129.745  support(n=7)=548   r(7)=0.3942
      k=5  phi=33.06940  effN(7)= 113.621  support(n=7)=942   r(7)=0.3838

This is the 4D analogue of the 2D pi/4 theory, and it appears not to have
been computed before.  Its r(7) = 0.38-0.39 sits next to the 2D pi/4
theory's r(7) = 0.3942 (PI4_FIRST_PREDICTION.md).

Cross-validation: the spines whose winding A = eps phi falls in Paper 1's
first-winding band A in (pi/2, pi) are k = 5..9 at eps = 0.05 (k=5 lands on
A = pi/2 exactly), against Paper 1's independently derived 4D ranges
j = 6-11 / 5-9 / 4-7 at eps = 0.045 / 0.055 / 0.0625.  The broad quantum
sector found here sits in the band Paper 1 derived by a different route.

## Convention note (the item that decides the comparison)

The comparison assumes the smeared bracket carries the same phase per unit
as the sharp bracket, i.e. phi4 = 4/sqrt6 independent of eps.  Settled two
ways:

1. INTERNAL.  Paper 1 writes W_0 = p_d eps.  Backing p_d out of its own
   published integer ranges: p_d = 1 reproduces 4D eps = 0.045 -> j = 6-11
   and eps = 0.055 -> j = 5-9 exactly (eps = 0.0625 gives 4-8 against the
   published 4-7, an endpoint convention), and p_d = C_1 = 2 reproduces the
   2D band-bottom j = 1.  So p_d is the LAYER-0 ACTION COEFFICIENT, not the
   overall prefactor.  Candidates 4/sqrt6 and sqrt(eps) miss every range.
2. EXTERNAL.  Dowker-Glaser (1305.2588) give
   B_k^(4) phi(x) = (4/(sqrt6 l_k^2)) [-phi(x) + eps sum_y f(n,eps) phi(y)],
   eps = (l/l_k)^4, with b_0..b_3 = (4/sqrt6)(1,-9,16,-8).  The eps sits
   only inside the bracket; the prefactor is eps-independent, the scale
   dependence being absorbed into l_k replacing l.

The verdict is therefore NOT convention-dependent.  One genuine subtlety is
recorded: the smeared prefactor carries 1/l_k^2, so an EH matching of the
smeared action calibrates the nonlocality scale l_k rather than l.  The
phase per bracket unit is dimensionless and unaffected.

## Honest scope

- Depth 7 (2450 causets); floating-point per-parent feasibility; max-entropy
  selection.  The root condition and the admissible set are exact and
  depth-independent; the spine effN/support/r figures are depth-7 numbers.
- The root argument is a statement about the ROOT.  It suffices to falsify
  phi4 (the theory has no root there, mass = 0.0000, support = {1:1} at every
  physical eps), but the spine profile at larger k is a computed snapshot,
  not a theorem.
- The Funding Theorem covers the coherent covariant family; the root
  condition here covers the bi-normalized family.  They agree on phi4, but
  neither implies the other.
- p_d = 1 reproduces two of Paper 1's three published 4D ranges exactly and
  the third at the top endpoint.  The residual is an open/closed-interval
  convention, not refit.
- Grid-scan negatives at eps < 1 are NOT evidence of nonexistence; they are
  the instrument failing on a measure-zero set.  The root-finding supersedes
  them.

## What this closes and what it opens

CLOSES: the registered follow-up.  Smearing quantizes the 4D root phase, and
the quantized set excludes the gravitational normalization at every eps.
The "consistency check" of `FOUR_D_ACTION_NORMALIZATION.md` does not survive
smearing; the bare-bracket membership result is scoped to the sharp action.

OPENS: the spine theory.  A 4D bi-normalized quantum sector with no free
phase (once k and eps are fixed) exists and is broad.  Whether it outputs a
depth-stable r, and whether ANY of its spines can be paired with a
gravitational normalization, is the next computation.
