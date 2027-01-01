# Phase selection and three raw Wilson readings

[Three-reading criterion](WILSON_THREE_READINGS.md) · [Earlier selection argument](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states) · [Heat test](external/yang_mills/HeatGap.lean)

**Source audit.** The upstream library supplies the operator identity for a compressed pair of words, including mixed pairs. Translating both words by the same half-time gives exactly the moments in [`WilsonThreeReadings.raw`](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L66). This identifies a short path to a Lean specialization. No cross-version build was run in this audit. The uniform signed Wilson estimate is still a separate mathematical input.

**Subsequent replay.** The [4.32 joint proof](WILSON_PHASE_TRANSFER.md) implements the direct character argument from this audit, using single words and their translates. The initial inventory below is historical.

## 1. Local source and artifacts

The pinned checkout is `tmp/ym-20261028-upstream` relative to the project. Its Git HEAD is `55ba9fc36293b3f4d52c6b1f813169a0be76ee98`. Paths starting with `YM/` below are relative to [the submission at that revision](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission). I compared the 16 upstream Lean files cited in §§2–4 against the pinned Git blobs, including the slab definitions in `YM/OS/Slabs.lean`. They match.

The submission pins Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Both the matching local toolchain and the pinned mathlib source are present. The main project pins Lean 4.28.0. All seven direct mathlib imports of `WilsonThreeReadings.lean` have object files under the 4.32 submission’s mathlib package. Re-elaboration of the local source under 4.32 remains necessary.

The first inventory on 31 December 2026 around 21:18 EST found 62 `YM` object files and 2,617 mathlib module objects. The counts below follow the source import graph, include the named roots, and use file presence only. They do not certify object freshness or transitive mathlib completeness. The tree was changing during the audit. A second read at 21:21 EST found 88 YM objects, with 32 YM objects still missing for `YM.Ground.Compress` and 329 for `YM.EveryPhase.Vacuum`. The table records the first inventory.

| Upstream roots | YM modules | Missing YM objects | Missing directly imported mathlib objects |
|---|---:|---:|---:|
| `YM.Phase.Mixture` | 32 | 27 | 0 |
| `YM.Ground.Compress` | 63 | 58 | 9 |
| `YM.Ground.Compress` and `YM.Spec.Closed` | 181 | 119 | 14 |
| `YM.EveryPhase.Projection` | 409 | 347 | 33 |
| `YM.EveryPhase.Vacuum` | 417 | 355 | 35 |

The local `tmp/ym-adapter-4.32/objects/Adapter.olean` does not supply the missing chamber and phase modules. The [earlier external verification](data/yang_mills_external_excitation_verification.json) records a different build directory. For a small first specialization, import `YM.Ground.Compress` and work with abstract chambers, a steady spread, a hierarchy and a receiving character. The definition of `receives` suffices, so a dependency on `YM.Phase.Detect` can be avoided.

## 2. The concrete spaces and maps

Fix `F : YM.Spec.Final C f S`, `L : YM.EveryPhase.Almanac F`, and `i : F.α.space.X`. The upstream fields in `YM/Spec/Closed.lean` lines 20–26, 45–47 and 64–73 and `YM/Phase/Mixture.lean` lines 127–148 give the following choices.

| Role | Expression |
|---|---|
| Source chamber and spread | `V := F.α.room`, `P := F.α.unselected` |
| Target chamber | `Y := L.chambers i` |
| Source and target steps | `T := V.flow.E (1/2)`, `T' := Y.flow.E (1/2)` with arguments in `ℝ≥0` |
| Ground subspace and inclusion | `V.D`, `V.D.subtypeL` |
| Concrete unital closed star algebra | `P.algebra` in `V.D →L[ℂ] V.D` |
| Character | `χ := F.α.space.character i` |
| Source hierarchy and spatial stationarity | `F.room.kernel`, `F.phase.phase.still` |
| Character reads the target table | `F.phase.phase.chosen i` |
| Character continuity | `F.phase.phase.decomposition.values i` |

The actual types and closure are `YM.OS.Chamber.D`, `YM.OS.Spread.algebra`, `YM.OS.Spread.Resolution.character` and `YM.OS.Spread.Resolution.receives` in `YM/Phase/Mixture.lean` lines 26–35, 46–57, 65–91. For a local instance of the C*-algebra structure, `YM/EveryPhase/Pack.lean` lines 56–58 uses `haveI : IsClosed (P.algebra : Set V.VacuumOp) := isClosed_closure` and `letI : CStarAlgebra P.algebra := StarSubalgebra.cstarAlgebra P.algebra`. The surrounding lemma is private.

The operator laws `YM.OS.Semigroup.eZero`, `.time`, `.shrinks`, and `.sym` are in `YM/OS/Flow.lean` lines 94–100. The corresponding inner-product identity is `YM.OS.Semigroup.swing` in `YM/OS/Core.lean` line 34. Pointwise contraction follows by `le_opNorm` and `.shrinks`. Use source probes `V.GNS.plant` indexed by `YM.OS.Future C.book YM.timeAxis`. The density proof is `V.GNS.dense`, and `Y.GNS.whole` gives density of the range of finite sums `Y.GNS.stems`. These are `YM.Kernel.Gram.dense`, `.stems`, and `.whole` in `YM/Hilbert/Kolmogorov.lean` lines 34–38 and 97–102.

## 3. Exact polarized entries at each clock

For a future word $v$, let $X_v$ denote `YM.OS.Ground.X P v`, a continuous linear map from `V.D` to `V.H`. The key definitions and lemmas are in [`YM/Ground/Compress.lean`](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Ground/Compress.lean#L89-L143). In particular `YM.OS.Ground.coming` at line 107 identifies $X_v\omega_0$ with the source plant. This identification alone would only test one vector in the ground space.

Use $v_t$ for `YM.OS.travel v t` for $t\ge0$. The missing time-shift rewrite follows directly from public lemmas. Obtain $d$ and $h$ by `YM.OS.Ground.future_reach v`. Apply `YM.OS.Ground.standing` to $v_t$ with `YM.OS.Ground.fills h t`, and to $v$ with $h$. At the level of lists, $v_t$ has underlying word `YM.OS.raised timeAxis t v.val` by definition. Rewrite by `YM.OS.Ground.crossing P h t` and associate compositions. Thus

$$
 X_{v_t}=E_V(t) X_v .
$$

The needed lines are `YM/OS/Schwinger.lean` 89–93, `YM/OS/Slabs.lean` 19–28, and `YM/Ground/Compress.lean` 29–36, 93–106. This works at $t=0$ because `crossing` handles zero separately. The empty slab rule `Spread.blank` requires a strictly positive width.

Define $b_t(v,w)$ as the following algebra element.

```lean
YM.OS.Ground.M P _
  (YM.Word.twoSides (YM.OS.travel v t).property (YM.OS.travel w t).property)
```

The whole reflected concatenation is distinct by `YM.Word.twoSides`, `YM/Euclid/Words.lean` lines 58–64 and 80–87. It includes the reversed conjugate word. The two exact identities are

$$
 b_t(v,w).\mathrm{val}=(E_V(t) X_v)^*(E_V(t)X_w),\qquad
 \chi(b_t(v,w))=\langle E_Y(t)y_v,E_Y(t)y_w\rangle ,
 \qquad y_v=Y.\mathrm{GNS}.\mathrm{plant}(v).
$$

* For the first, use `YM.OS.Ground.slim P F.room.kernel F.phase.phase.still` at $v_t,w_t$, lines 129–143 of `Compress.lean`, followed by the time-shift rewrite. The compression is at the two ends only. Multiplication of individually compressed words would insert an extra ground projection.
* For the second, `YM.Extraction.Retain.pops P F.α.space (F.phase.phase.chosen i)` at the concatenated word gives the target expectation, `YM/Phase/Detect.lean` lines 86–87. Equivalently unfold `YM.OS.Ground.M` and use the symmetric equality from `receives` with the witnesses chosen by `YM.OS.Spread.Resolution.place_exists`. Then use `YM.Table.gram` in `YM/Euclid/Words.lean` line 119, `YM.Kernel.Gram.measure` line 38, and `YM.OS.Chamber.atBirth` in `YM/OS/Dynamics.lean` line 60.

For any finitely supported $c$, take $U=\sum_v c_v X_v$ and $y=\sum_v c_v y_v$. At $j=0,1,2$ use $t=j/2$ and form
$$
 B_j=\sum_{v,w}\overline{c_v}c_w b_{j/2}(v,w)\in P.\mathrm{algebra}.
$$
The scalar order follows Lean’s conjugate-linear first inner-product argument. By the semigroup laws, $E_V(j/2)=T^j$ and $E_Y(j/2)=(T')^j$. Consequently
$$
 B_j.\mathrm{val}=U^*T^{2j}U,\qquad
 \chi(B_j)=\big(\|(T')^j y\|^2:\mathbb C\big).
$$
Here the scalar is the complex embedding of a real squared norm. The same $U$ and the same $c$ occur at all three clocks. Approximate simultaneous ground vector evaluations therefore give [`MatchesThree`](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L312) using the dense range of `Y.GNS.stems`. This already has the correct target. There is no need to approximate the image of the physical attachment separately.

There is also a direct mathematical shortcut if only the loss inequality is desired. The source loss inequality applied to $Ug$ gives nonnegative quadratic form for $A=qB_0-(1+q)B_1+B_2$ on every ground vector $g$. Positivity passes to the closed unital star subalgebra and then to its character. Equivalently, for $R>\|A\|$ the operator inequality $0\le A\le R I$ gives $\|R I-A\|\le R$, hence $|R-\chi(A)|\le R$ by character contractivity. Since $A$ is self-adjoint, $\chi(A)$ is real, giving $\chi(A)\ge0$. The three separate moment identities above are still needed.

## 4. From the chamber to the physical spectral statement

For $Y=L.\mathrm{chambers}\, i$, [`YM.EveryPhase.every L i`](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/EveryPhase/Vacuum.lean#L146-L153) gives `Y.UniqueHeat` for **every** character. The earlier `Almanac.almostEvery` would not justify a conclusion at an individually selected point.

The fixed space required by [`vacuum_bound`](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L348) is for $(T')^2=E_Y(1)$. If $E_Y(1)u=u$, induction gives $E_Y(n)u=u$ for all natural $n$. Restrict `YM.OS.Semigroup.emerges` in `YM/OS/Core.lean` line 38 to these times. Uniqueness of limits gives `Y.flow.orth u = u`, hence ground membership by `Y.D.starProjection_eq_self_iff`. Apply `every` to the resulting subtype vector, take underlying vectors and reverse the equality. This gives exactly $u=a\Omega_Y$.

Apply the bound to $Jx$ with $J=L.J\,i$. The attachment `L.links i` from `YM/EveryPhase/Pack.lean` lines 117–132 has `.acts.scale` and `.acts.start` by `YM.Next.BOUNDARY.Attachment` in `YM/Next/BOUNDARY/Core.lean` lines 156–161 and `YM.Boundary.Action.Intervenes` in `YM/Fields/Spectrum.lean` lines 103–106. Thus $J$ preserves norm and vacuum, and preserves the inner product as a complex linear isometry. By `YM.EveryPhase.bHeat` in `YM/EveryPhase/Projection.lean` lines 94–100,
$$
 \langle x,\mathrm{bHeat}(J,1)x\rangle
 =\langle Jx,E_Y(1)Jx\rangle .
$$
This is exactly the expression in [`UnifiedTheory.Clay.YangMills.ExternalHeatGap.HeatContraction`](external/yang_mills/HeatGap.lean#L62-L65). Its `no_low_energy_of_heat_bound` at lines 66–74 excludes $(0,\epsilon]$ for every $0<\epsilon<-\log q$. Set `i := F.α.atPoint` and transport the final actor statement by `L.baseR`. No compression-semigroup identity for arbitrary isometries is being assumed.

**Remaining work.** The direct proof now bypasses the finite-sum approximation. The unselected route still needs the signed three-reading inequality with one uniform $q<1$, at arbitrarily late fixed physical triples on the retained Wilson extraction. This audit supplies no estimate of that kind.
