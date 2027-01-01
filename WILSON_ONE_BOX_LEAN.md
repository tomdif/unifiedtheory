# One box controls the Wilson gap in every larger volume: Lean proof

24 December 2026 AST · Formalizes [the finite-size criterion](WILSON_SPARSE_PURITY.md) (section 2) · uncommitted

**The mass gap is still open.** This note replaces "for review" by a machine-checked proof for one step: the passage from a single finite box to all larger volumes. The inequality on that box is not proved at weak coupling.

## Statement

Let $G$ be a compact (Hausdorff, second countable) group and $\rho$ a unitary representation with continuous real character. Let $Z(t;a,b,c)$ be the Wilson integral on the periodic $t\times a\times b\times c$ lattice, with weight $\exp(\beta\sum_p \mathrm{Re\,tr}\,\rho(U_p))$, $\beta\ge0$, and normalized Haar measure on every link. For $SU(2)$ this is $\beta_W=2\beta$.

If, for one integer $t\ge1000$ and one $x\ge11$,
$$ 2\log Z(t;2t,2t,2t)-\log Z(2t;2t,2t,2t)\;\le\;2\log(1+e^{-x})-\log(1+e^{-2x}), \tag{OneBox}$$
then for **every** $L\ge 2t$ the Wilson transfer operator on $L^2$ of the $L^3$ spatial torus has a ground state $\Omega$ with eigenvalue $\Lambda>0$, and $\|Tf\|\le e^{-(x-3.01)/t}\Lambda\|f\|$ for all $f\perp\Omega$.

For couplings $\beta_n$ and spacings $a_n$ with $a_nt_n\le R$, the same $x$ gives the lattice gap $a_n(x-3.01)/R$ for all $n$ and all $L\ge2t_n$.

## Files (`UnifiedTheory/Audit/`)

| File | Content |
|---|---|
| `WilsonOneBoxGap.lean` | Induction on side and time, from axis symmetry and the trace formula |
| `WilsonOneBoxTrace.lean` | Eigenbasis of a positive compact operator; closed path integrals equal $\sum_i\lambda_i^{n}$, $n\ge3$ |
| `WilsonOneBoxSlices.lean` | Four-torus Wilson integral, axis exchange, exact factorization into time slices |
| `WilsonOneBoxTransfer.lean` | Positive compact transfer operator on arbitrary rectangular slices; `wilsonTorus` |
| `WilsonOneBoxMassGap.lean` | Final theorems |

Final theorems: `one_box_mass_gap`, `continuum_mass_gap_of_boxes`, `SU2.one_box_mass_gap`, `SU2.strong_coupling_mass_gap`. The last has no hypothesis on a box: for $\beta$ below some positive, unquantified $\beta_0$ the gap holds for all $L\ge2000$. It shows the test is satisfiable and is far weaker than the explicit ranges in [the ledger](WILSON_MASS_GAP_PROGRESS.md).

## Weak coupling: the first passing box

Call $\beta$ *certified* if some box with $t\ge1000$ passes at $x=11$, and let $t_*(\beta)$ be the smallest one. For $SU(2)$ the following are proved without hypotheses.

1. **Certified couplings form an open set** containing $0$ (`certified_nhds`): passing at $t$ gives $x\ge18.99$ at $2t$, which survives a small change of $\beta$.
2. **Every fixed box fails at large $\beta$** (`SU2.onebox_fails_weak`). For each fixed box $Z(2t)/Z(t)^2\le3/4$ once $\beta$ is large (`purity_weak`), while passing needs more than $0.9999$. Proof: write $Z(2t)=\iint k_t(u,v)^2$ and use $k_t(u,v)^2\le k_t(u,u)k_t(v,v)$. If a gauge-invariant reading of $u$ and $v$ differs by $\delta$, then $k_t(u,v)$ is exponentially small in $\beta$. Slices concentrate on flat fields, whose axis holonomies $P,Q$ commute, and commuting $P,Q\in SU(2)$ cannot have $\mathrm{tr}P=\mathrm{tr}Q=\mathrm{tr}PQ=0$. So one of two center flips always moves the readings by a fixed amount.
3. **A sequence with diverging $t_*$ and gap at least $7.99/t_*$** in all volumes $L\ge2t_*$ (`SU2.scaling_gap`). Its couplings increase to the end $\beta_c\le\infty$ of the first certified interval. If certified couplings are unbounded, it can be taken with $\beta_n\to\infty$ (`SU2.weak_coupling_gap`).

**How much this gives.** With $1/t_*$ as the lattice spacing, the physical gap is at least $7.99$ at every cutoff. This does not remove the physical-size condition for free. It moves it into the question of whether $t_*$ is comparable to the correlation length. If $t_*$ were much longer, the limit in these units would be trivial (infinite mass). Failure of the test just below $t_*$ is evidence against that, not a proof: phase coexistence at a first-order point would also make the test fail. The earlier [response test](WILSON_PURITY_RESPONSE.md) and [window](WILSON_RESPONSE_WINDOW.md) control growth of the box in $\beta$ quantitatively and are complementary.

**That question cannot be settled from the structure used here** (`WilsonOneBoxCounterexample.lean`). $Z(t;a,b,c)=2^t+2^a+2^b+2^c-3$ satisfies every axiom of the one-box theorem and has gap $\log2$ in every volume, yet no box ever passes. A proof would need more of the Wilson theory, such as a bound on the density of excited states.

## Setting the unit from the gap itself

The comparison can be avoided. Let $\ell(\beta)$ be the least $\ell$ such that the gap is at least $1/\ell$ in every volume of side at least $\ell$. It is finite exactly when some gap is uniform in all large volumes. A passing box is enough for that, but not necessary.

4. **At fixed volume the $SU(2)$ gap closes at weak coupling** (`SU2.fixed_volume_gap_closes`, no hypotheses). For every $L$ and $m>0$ there is no gap $m$ once $\beta$ is large. Proof: let $\omega$ be the ground state with eigenvalue $\Lambda$ and $F$ one of the three trace readings. A center flip makes $F\omega\perp\omega$, and
$$\Lambda F\omega-T(F\omega)=\int K(x,y)\,(F(x)-F(y))\,\omega(y)\,dy$$
is small because one step hardly moves $F$. The three functions $F\omega$ are not all small, by the commuting-holonomy argument in item 2.
5. **Mass of order one along a cutoff-removing sequence** (`SU2.mass_order_one`). Hypothesis: some volume-uniform gap, of any size, at arbitrarily large $\beta$. Conclusion: there are $\beta_n\to\infty$ and $\ell_n\to\infty$ such that the gap is at least $1/\ell_n$ in all volumes of side at least $\ell_n$, but below $1/(\ell_n-1)$ in some volume of side at least $\ell_n-1$. With spacing $1/\ell_n$, the smallest gap over volumes of side at least about $1$ tends to exactly $1$.

In item 5 the volume with the small gap may be the smallest one allowed, so the infinite-volume mass in those units is only bounded below. Items 6 and 7 remove this limitation by using the infinite-volume mass itself as the unit.

## The infinite-volume lattice mass tends to zero

6. **No gap survives weak coupling in any volume** (`SU2.infinite_volume_mass_zero`, no hypotheses). For every $m>0$ there is a $B$ such that for all $\beta\ge B$ and **all** $L$ the transfer operator on the $L^3$ torus has no gap $m$. Let $m_\infty(\beta)$ be the supremum of the gaps valid in all large volumes, or $0$ if there are none. Then $m_\infty(\beta)\to0$ as $\beta\to\infty$ (`SU2.latticeMass_tendsto_zero`).
7. **Unit mass in infinite volume** (`SU2.unit_mass_in_infinite_volume`). Hypothesis, as in item 5: some volume-uniform gap at arbitrarily large $\beta$. Conclusion: there are $\beta_n\to\infty$ such that, with spacing $a_n=m_\infty(\beta_n)$, one has $a_n>0$ and $a_n\to0$; every physical gap below $1$ holds in all large volumes; every gap above $1$ fails in arbitrarily large volumes.

**Proof of item 6.** Fix the gauge along a tree and smear the scaled curvature $\sqrt\beta F_{12}^a$ against a source $g$ in one time slice. Let $f$ be the sum over $a$ of the squares, and let $f_0,f_1$ be its values in two consecutive slices.

- *Uniform moments.* Inserting a group element in any plaquette of any torus with sides at least three does not increase the partition function (`domination`). So every moment of $\sqrt\beta\,\|U_p-1\|$ is bounded independently of $\beta\ge1$ and of the volume (`plaq_moment`).
- *Ward identity.* Rotating one link gives an exact identity (`ward`). Summed against $G_n\,\mathrm{curl}^*g$, with $G_n$ a truncated lattice propagator, it gives, up to an error $\epsilon$,
$$\langle f\rangle\approx\tfrac32A,\qquad \mathrm{Var}(f_0)\approx\tfrac32A^2,\qquad \mathrm{Cov}(f_0,f_1)\approx\tfrac32B^2 .$$
Here $A$ is the lattice Maxwell energy of the source and $B$ its pairing with the source one step later. The error is a term that vanishes as $n\to\infty$ plus $C_n/\sqrt\beta$, and no constant depends on the volume (`slice_moments`).
- *Slowly varying source.* $g$ can be chosen with $B/A$ as close to $1$ as wanted (`Forms.source`, `Forms.enB_ge`).
- *Contradiction.* A gap $m$ forces $\mathrm{Cov}(f_0,f_1)\le e^{-m}\mathrm{Var}(f_0)$ on long tori (`pair_gap`). The finitely many small $L$ are covered by item 4.

**What item 6 does not say.** It is an upper bound on the mass in lattice units, as any continuum limit at $\beta\to\infty$ requires. It gives no lower bound and no rate, and $m_\infty(\beta)$ could be exactly zero. The method does not use that $SU(2)$ is non-abelian in an essential way: it compares with free Maxwell fields. So it is not evidence for a gap.

| File | Content |
|---|---|
| `WilsonOneBoxKernel.lean` | Multi-step kernels, Cauchy–Schwarz, abstract symmetry bound on the purity |
| `WilsonOneBoxWeak.lean` | $SU(2)$ flat slices, center flips, compactness, failure of fixed boxes |
| `WilsonOneBoxScaling.lean` | Open certified set, first passing box, scaling sequence (general $G$ given item 2) |
| `WilsonOneBoxLimit.lean` | `SU2.scaling_gap`, `SU2.weak_coupling_gap` |
| `WilsonOneBoxCounterexample.lean` | A gapped symmetric torus function for which no box passes |
| `WilsonOneBoxClosing.lean` | Closing of the gap at fixed volume |
| `WilsonOneBoxMass.lean` | `SU2.mass_order_one` |
| `WilsonOneBoxPlaquette.lean` | Uniform domination for every plaquette of every torus with sides at least three |
| `WilsonOneBoxSliceGap.lean` | A gap bounds one-step covariances of slice functions |
| `WilsonOneBoxForms.lean` | Lattice Maxwell operator on finitely supported sources; slowly varying source |
| `WilsonOneBoxMoments.lean` | Volume-uniform plaquette moments, $O(\beta^{-1/2})$ calculus |
| `WilsonOneBoxGauge.lean` | Tree gauge, link moments, curvature against curl |
| `WilsonOneBoxWard.lean` | One-link Ward identity and its linearization |
| `WilsonOneBoxMaxwell.lean` | Ward identity summed against a propagator |
| `WilsonOneBoxWick.lean` | Two- and four-point functions of the smeared curvature |
| `WilsonOneBoxInfinite.lean` | Items 6 and 7 |

## Checks

- Axioms: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, `axiom` or `native_decide` in the 94 repository modules involved, and no compiled file older than its source.
- `lake build UnifiedTheory.Audit.WilsonOneBoxGap` passes. The other twenty were compiled directly, in dependency order, with the pinned Lean 4.28.0, because Lake currently marks over 200 Mathlib dependencies of the existing `WilsonSlabPositivity` as stale and would rebuild them.
- [`scripts/wilson_one_box_z2.py`](scripts/wilson_one_box_z2.py): the slice formulas for $G=\mathbb Z_2$ agree with brute-force sums on $3^2$ and $2^3$ tori; axis exchange holds on unequal 2D and 3D tori.
- [`scripts/wilson_fixed_volume_gap_z2.py`](scripts/wilson_fixed_volume_gap_z2.py): on a $2^2$ spatial torus with $G=\mathbb Z_2$ the gap falls from $1.0$ at $\beta=0.5$ to $4.5\times10^{-7}$ at $\beta=4$.
- [`scripts/wilson_one_box_free_field.py`](scripts/wilson_one_box_free_field.py): on exact free fields the test fails for the massless field and for $mt\le14$, holds at $mt=16,20,30,50$, and never gives a bound above the true mass.

## What is left

1. **A volume-uniform gap at arbitrarily large $\beta$.** (OneBox) at any size implies it, and by item 7 no control of the size is needed. A rough estimate puts the first success at $t\approx1.5/\sqrt\sigma$, a spatial side of about $3/\sqrt\sigma$ (about 1.4 fm). This is the main dynamical difficulty. Items 4 to 7 remove the need for a scaling rate, but do not help prove that the gap exists.
2. Existence, nontriviality and Euclidean symmetry of a continuum limit. These are not addressed.

A test for proposed proofs of item 1: the theorem holds for every compact $G$, including $U(1)$, whose four-dimensional weak-coupling phase is massless. An argument for (OneBox) at weak coupling that never uses that $G$ is non-abelian must therefore be wrong. The box must also have physical size: [slow center sectors](WILSON_CENTER_SLOW.md) give a left side of at least $\log 8$ on smaller boxes.
