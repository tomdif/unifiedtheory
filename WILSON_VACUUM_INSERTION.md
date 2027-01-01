# Excluding reference partition zeros with an auxiliary insertion

Fix the SU(2) prescription and period index $p$ of the [pinned construction](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM). Lean paths are relative to that directory, with the prefix `FullVolume/` omitted for repeated references to its subdirectories. Use the actual family in the construction of `FullVolume/Finale/Program.lean` (`july`, `clients`), retaining its auxiliary witnesses. Let $\mathcal B_N(s)$ denote the bare coefficient for level-zero target $B+s\,\mathrm{beamWidth}$. Use probability product Haar and the positive price convention of `Wilson/Law.lean`,
$$
 S(U)=\sum_f(1-\tfrac12\operatorname{Re}\operatorname{Tr}U_f),\qquad
 Z_N(b)=\int e^{-b S(U)}\,dU
$$
on the **fine reference cube** of this $N,p$.

**Claim conditional on the pinned source inputs.** There is an $\eta_p>0$ independent of $N$ such that
$$
                 Z_N(\mathcal B_N(s))\ne 0\qquad (|s|<\eta_p).
                 \tag{1}
$$
Thus every bounded measurable, trial-independent fine observable, including a raw plaquette, has holomorphic normalized expectation on this disk. The observable may depend on the cutoff. No uniform bound on these expectations is asserted.

The point is to continue one carefully chosen normalized integral. Its **unnormalized** numerator has positive real part throughout a fixed disk. The identity theorem then detects any common vacuum factor that might be invisible to calibrated sources. This independent route to the first conclusion of [Vacuum response](WILSON_VACUUM_RESPONSE.md) uses the source's intermediate column estimates. We inspected the pinned statements without rebuilding the upstream formalization. The deduction here has not been formalized in Lean.

## 1. Keep one common parameter and stop at a fixed level

Take the `Fan` used in `clients`. Its spin $a$ satisfies $0<a\le1$ and is independent of $N$ (`FullVolume/Tess/BarsP.lean`, `Tess/End.lean`, `buys`). Use `F.film (Muse.verso t)` for real $|t|\le1$, so the original trial coordinate is $s=at/2$. The factor $1/2$ is the single rescaling in `FullVolume/Spiral/Chrome.lean`. Write $b_N(z)=\mathcal B_N(az/2)$ and $Z(z)=Z_N(b_N(z))$. The fine integral is entire in $b$ at each finite cutoff. `bareTrial` and `wins` identify this holomorphic parameterization by the real trial values.

Put $r=R.\mathrm{family}.\mathrm{ref}(0)=R.t(0)$, a fixed level with $r\ge1$. For $N\ge r$ work only between $r$ and $N$. Write $R_m(t)$ for the actual unmarked representation there. The equality with the auxiliary score representations used for the column calculations is exactly the `score.palm` identification in the proof of `FullVolume/Finale/Real.lean`, `liftoff`, using `W.late` and `motionR`. In particular the fine density is the bare density. On real trials
$$
                     \int R_m(t).\mathrm{eval}\,dU=Z(t).
                     \tag{2}
$$
This follows from the selected history and `RG/Push.lean`, `push_integral`. It also follows from `FullVolume/Scalar.lean`, `strips`. Neither side has a volume-dependent change of normalization.

Write $c_r(t)=R_r(t).\mathrm{scalar}$ and $Q(t)=e^{-c_r(t)}Z(t)$. We use
$$
    Q\text{ extends holomorphically to }|z|<1,\qquad
    |Q(z)|\ge c_p>0\quad (|z|\le\delta_p)
    \tag{3}
$$
with $0<\delta_p<1$ independent of $N$. This is the stripped-factor argument in [sequence selection](WILSON_SEQUENCE_SELECTION.md), applied at **$r$**. For clarity, `FullVolume/Stage/Coup.lean`, `coupons`, supplies absolutely summable real power series for the coupling and the completed activity coordinate with respective bounds $16\widehat\beta_r$ and $1$. Restricting to $s=at/2$ preserves these bounds. Here `realm` is the image of `chair` under completion (`FullVolume/Gain/Cannon.lean`, `Gain/Rate.lean`), and `home_observe` recovers the actual activities on real trials. The common layout, masks, threshold and path data are fixed along this curve. At fixed $r,p$ the path action is affine in the coupling and has bounded sup norm, uniformly in $N$, by the fixed-level row and loop budgets (`RG/PathActions.lean`, `principal`, `inChannels`, `ell_dominated`, `atom_dominated`).

The map from `Home` to the sequences of masked regular values and forced values, with sum of sup norms, is bounded by a fixed-level constant. Use the zeroth derivative, sum `Show.budget` over sites, and use nonempty supports and weights at least one (`FullVolume/Table/Tabs.lean`, `Table/Vars.lean`, `RG/Activities.lean`). It therefore extends to the completion. If $k_j$ bound the forced values in sup norm, the absolute gas sum is at most $\prod_j(1+k_j)\le\exp(\sum_j k_j)$. The restrictions on allowed sets are independent of $z$. The regular sum in the exponent converges absolutely as well. These bounds give a holomorphic stripped integral with $\sup_{|z|<1}|Q(z)|\le C_p$. At $t=0$, `Travel.milestones` identifies the central family and `FullVolume/Scalar.lean`, `saved` at $m=r$, gives a uniform positive lower bound. Cauchy's estimate gives (3). This reasoning uses no holomorphic extension of $c_r$.

## 2. A degree-zero insertion before calibration

Use the frame $F=(\mathrm{Labels.frames}\ G).\mathrm{level}\ 0$. Its only basis vector is $e_0$. Indeed every jet variable has weight at least two (`Labels/Polynomial.lean`, `generation`, `limited`), and the basis starts with the unit (`Labels/Basis.lean`, `Labels/Reference.lean`). Thus $F.\mathrm{Coeff}=\mathbb C e_0$, $F.\mathrm{core}=0$, and the leading coordinate $\alpha e_0$ contributes precisely $\alpha R_m.\mathrm{eval}$ in `Source/Insertion.lean`, `Coefficient.density`. The section applied to the core contributes zero.

A `File` is a pair of sequences of regular and forced functions. `book` fixes the regular supports by `mapSeat` and adjoins a primary coordinate (`FullVolume/Mark/Table.lean`). A `Coin` here denotes an actual file on the common level desk with the stated format and **some finite** remainder budget, equipped with the corresponding seminorm (`Mark/Purse.lean`). Write $u$ for its underlying `Coin.uses` when inserting it in `book`. `Mark/Sanctum.lean`, `granted`, supplies format and the bound at *any* primary coordinate on the actual representation. The `Along` relation fixes the budget data and the forced labels (`Mark/Carts.lean`).

The calibrated `Gram.toll` in `Mark/Hinge.lean` would force the seminorm of the remainder on the unit axis to vanish. We never impose that condition. We use `Tool.recoil` on an arbitrary `Coin` and the power series estimates on all such inputs which precede the calibrated graph calculation. No assertion about the linear span of physical cylinders is required.

For real $t$ let
$$
 I_m(t;u)=\operatorname{Re}\int
      \mathrm{book}(0,u).\mathrm{density}(R_m(t))\,dU,
$$
with the origin and the construction's section understood. We claim one step $m+1\to m$ gives a complex scalar $\alpha_m(t)$ and a real-parameter family of actual coarse coins $u_m(t)$ satisfying
$$
 I_{m+1}(t;u_{m+1}(t))=
      (\operatorname{Re}\alpha_m(t)-1)Z(t)+I_m(t;u_m(t)).
      \tag{4}
$$
Furthermore, if $u_{m+1}$ in the completed space has an absolutely summable power series on the unit interval, the same holds for $\alpha_m$ and the completed $u_m$.

### Exact integral in (4)

Use `FullVolume/Panel/Beam.lean`, `castT`, and `FullVolume/Rank/Tracks.lean`, `fair`, to obtain the actual tool with `Tool.Cap`. Apply `Tool.recoil` in `Mark/Sanctum.lean` to axis zero with the arbitrary input $u_{m+1}(t)$. Its `Span.earns.agrees` identifies the density of the output `shot` with `blast` of the density of $\mathrm{book}(e_0,u_{m+1})$ (`Mark/Slate.lean`, `Mark/Latch.lean`). In `Extra/SOURCE_HISTORIES/Play.lean` the factor preceding the push is $\mathrm{block}^{d}=1$. By (2) and preservation of the integral, the real part of the resulting integral equals $Z(t)+I_{m+1}(t;u_{m+1})$.

The function `fullF` in `FullVolume/Spiral/Linen.lean` uses the finite orbit average of this output, with argument $w=e_0$ and the one-entry array of coins. In `Extra/SOURCE_HISTORIES/Rebase.lean` each `chips` coefficient here equals $1/\#\mathrm{Motion}$, since the unit is fixed. By `Planned/ATOM_GUARDED_LAYOUT/Orbit.lean`, `audition_receipt`, each transformed density is the pullback under a signed lattice motion with possible complex conjugation. The motion permutes links and can invert them, preserving product Haar. Taking the real part of the integral handles both choices. The finite pencil adds densities linearly by `Extra/SOURCE_HISTORIES/Pencil.lean`, `pencil_density`. For each motion `earns.future` and `audition_receipt` give a finite remainder bound and format. `pencil_cost` gives the same for the output. This argument uses none of the small-input bounds of `Tool.scout`.

There are two changes of presentation between the actual tool and the fixed desks of `fullF`. Here are the checks needed to use this integral identity with the power series estimates.

* `FullVolume/Spiral/Amber.lean`, `lineV`, identifies the actual plate with `scoreTag (Vot U)`. For the input keeper, the `stowK` equality in the proof of `marshal` (its local `he'`) applies verbatim to an arbitrary coin. The two `cart` maps agree definitionally, and the forced profiles agree by `Rank.Hue.projector` and `granted`. Regular and primary entries are unchanged. The statement of `marshal` itself has a `Gram` hypothesis and is not applied here.
* For the coarse orbit, the motion witness on the desk need not be the actual witness. `FullVolume/Rank/Esteem.lean`, `Hue.audits` and `Hue.drones`, give identical regular entries, supports and primary, and matching forced profiles. To apply these, transport format and finite bounds by `along_format` and `along_bound`. The desk orbit has finite bounds by `Hue.priceU` and `pencil_cost`. Now `Hue.matching` gives equality of the two captured files, since both output keepers are `Keeper.sufficient` with the same `cart`. This repeats the comparison in `Hue.clovenD` with the finite actual bound from `earns.future` and `audition_receipt` in place of its last call to `Tool.scout`. On the actual side `Mark/Carts.lean`, `pays`, gives equality of densities after capture. The equal primary and equal captured file therefore give exactly that density when read against the actual law. In particular no equality of the two unmarked activity functions is assumed.

Write $\alpha_m e_0$ for the primary of this `fullF` output. The captured file is $u_m$ with finite budget by `invest` and `tariffs`. Repacking gives real integral $(\operatorname{Re}\alpha_m)Z+I_m$. Equating with the integral before orbit averaging proves (4).

### One power series disk for all steps

The relevant source types are real Banach-space power series (`FullVolume/Amp/Cot.lean`, `Beam`). The analytic calculation only needs the images of the actual files in the completion. In `FullVolume/Spiral/Quad.lean`, `Veil.Spears`, the conclusion is `Tower.Chart` for every primary argument, here $w=e_0$. The fields `ja` and `sty` in `Spiral/Dome.lean` quantify over **all** arrays $f:F.\mathrm{Index}\to\mathrm{Coin}$, bounding their power series norms by constants times $\|f\|$. The other two fields `aa` and `stream` treat the primary contribution with a constant heading subtracted in `aa`.

For precision, the witnesses for this application can be read off before the graph transform in the following proofs.

1. In `FullVolume/Phases/Liege.lean`, `incomePhase`, use its invocation of `Spiral/Embers.lean`, `willows`, with $d=0$ and the chosen family. Here `Prestige` follows from `Sky` by taking $\Theta$ and the fields `paid`, `spire`, `sav`, exactly as in `FullVolume/Finale/Cycle.lean`, `wagesArc`. The reference condition gives $3\le J(m)$ for every $m\ge r$. The desk at each level is the common `attire`.
2. In `Spiral/Dais.lean`, `linked` uses `gloaming` on the contest curve composed once with `verso`. It supplies the small unmarked series and fixed layout at $m+1$ for each $r\le m<N$. In `Spiral/Brace.lean`, `destination`, the heading, trial records, `ReadsF`, `Well` witnesses and small unmarked series passed to `thrush` precede its use of any input graph bound.
3. Use those arguments in `Spiral/Stone.lean`, `carved`, at its call to `Spears` and in its `Elastic` check via `lineV` and `springSeason`. Neither requires the arbitrary coin to be a calibrated column. The nonnegative constants multiplying the input norms are the same ones checked there.

Now apply `Spiral/Dome.lean`, `splitK`. Its `hd` is the finite format and bound (`Hein`) proved above, and `hx` is the actual captured file equality. Its other varying-input hypothesis is just a `PaidBeam` for each completed input coin. The proof uses `Spiral/Quartz.lean`, `portal` and `stripes`, and `Beam.listen` for the varying argument. This gives the asserted series for the captured coin and primary after adding back the constant heading. In particular the rescaling $s=at/2$ was common to all steps. There is no repeated loss of radius. The series norms may grow with $N$.

## 3. Continue the normalized integral

Start with any fixed fine coin $u_N$ independent of $t$ and sum (4). The series for
$\sigma(t)=\sum_{m=r}^{N-1}(\operatorname{Re}\alpha_m(t)-1)$
extends holomorphically on $|z|<1$ by taking real parts of its coefficients before complexification. It remains to continue $e^{-c_r(t)}I_r(t;u_r(t))$.

Use the same stripped expansion as in (3). At level $r$ the map from a coin to its masked regular and forced entries has bounded sum of sup norms by `remBound` at order zero, with fixed $\sqrt{\mathrm{forcedAllowance}(r)}$. This map extends to the completion, without evaluating any unmasked regular function on unhealthy fields. In `Coefficient.density` the regular part is the stripped unmarked density times the sum of masked entries. For every real trial $t$ the image of the coin under this extension is exactly the masked and forced data of the actual file. The remaining term is the stripped exponential times the sum over admissible $b$ of
$$
                   \sum_{i\in b} f_i \prod_{j\in b\setminus\{i\}} K_j ,
$$
where $f_i$ are the marked forced entries. Its absolute sum is bounded by
$(\sum_i\|f_i\|_\infty)\exp(\sum_j k_j)$. This proves holomorphy of the integrated series. For its real part on real trials, use $(H(z)+\overline{H(\bar z)})/2$ if $H$ denotes the complex integral. Call the resulting holomorphic continuation $J(z)$. On real trials, by (2)–(4),
$$
                \frac{I_N(t;u_N)}{Z(t)}
                =\sigma(t)+\frac{J(t)}{Q(t)}.
                \tag{5}
$$
The right side is holomorphic on $|z|<\delta_p$. In particular the only division used to construct this extension is by the fixed-level **stripped** partition. The possibly nonanalytic scalar cancels on the real interval.

## 4. An insertion whose numerator never vanishes

At each $N$ choose $\epsilon_N>0$ so small that
$$
  2\epsilon_N<\mathrm{threshold}(N)^2,\qquad
  \epsilon_N\sup_{|z|\le\delta_p}|b_N(z)|<\pi/3.
$$
Take a nonnegative smooth bump $\phi_N$ supported compactly in $(0,\epsilon_N)$, positive at an attainable small positive action. One may rotate a single link continuously from the identity, giving such actions. Its positivity set pulls back to a nonempty open set of positive product Haar measure.

Use $\phi_N(S(U))$ as the sole nonzero regular entry, with support the whole fine torus, no forced entries and zero primary. This is an allowed fine coin.

* `mapSeat` admits this support by the equivalence `code` in `Extra/SOURCE_HISTORIES/Merge.lean`. It contains the origin and fails `Nonwrapping` of `Lattice/Support.lean` by taking a point half a period away, rounded down. Thus the projection condition for this entry is vacuous. The other entries are zero.
* The function is gauge invariant, local on the whole torus, smooth and zero at the identity. At fixed cutoff, compactness of the links and bounded direction sets in `RG/Masks.lean` give all required finite left derivative bounds. The single weighted support has finite cost. This verifies `Format` and finite `remBound` even though that cost can be very large.
* By `Gauge/MatrixGroup.lean`, `chord_price`, each squared plaquette chord is twice its nonnegative price. The field is healthy on the whole torus wherever the bump is nonzero. Thus masking leaves the bump unchanged everywhere.

The real integral on the left of (5) before normalization is now the restriction of
$$
            U_N(z)=\int \phi_N(S(U))e^{-b_N(z)S(U)}\,dU.
$$
Its real part is strictly positive throughout the disk by the phase bound. By the identity theorem
$$
             U_N(z)=Z(z)\left(\sigma(z)+J(z)/Q(z)\right).
$$
Consequently $Z$ has no zeros there. Undoing the parameter scaling proves (1) with $\eta_p=a\delta_p/2$ for $N\ge r$. Finitely many earlier cutoffs, if included, are covered by decreasing $\eta_p$ using positivity at the center and continuity. Division then gives the assertion for all bounded fine observables.

This addresses the location of zeros on the tuned reference cube. The constants may deteriorate with $p$. The argument supplies no comparison of derivatives with another volume at the same bare coefficient, no nonzero continuum overlap for a particular observable and no physical spectral gap by itself.
