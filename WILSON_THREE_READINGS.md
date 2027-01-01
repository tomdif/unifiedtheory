# Can the existing Yang–Mills construction supply a mass gap?

31 December 2026 · [Lean source](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean) · [Replay and exact control](scripts/check_wilson_three_readings.py) · [Earlier phase analysis](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states)

**The mass gap remains open.** The [Yang–Mills group's assessment](https://github.com/yang-mills-group/YM) supports using the separate October construction for existence. It leaves a gap and uniqueness of the infinite-volume limit unresolved. The December gravitational singularity work suggests extracting a rate from readings, but supplies no estimate for the Wilson measure.

## The new test

Let $T$ be a symmetric contraction on a complex Hilbert space. In the physical application take $T=e^{-H/2}$, with a half unit of **physical time**. For a family of vectors $v_i$ whose complex linear span is dense, set

$$
 C_i(n)=\|T^n v_i\|^2,\qquad D_i(n)=C_i(n)-C_i(n+1).
$$

Choose a single $0<q<1$. For each $i$ ask for arbitrarily large integers $n$ at which

$$
 \boxed{ C_i(n+1)-C_i(n+2)\le q\,[C_i(n)-C_i(n+1)] }.
$$

This uses three uncentered readings of a single word at a time. The times may depend on the word. Every stationary contribution cancels. The [equivalence in Lean](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L258) is with

$$
 \|T x\|^2\le q\|x\|^2\quad(x\perp\ker(I-T^2)).
$$

For this heat operator the spectral theorem then excludes energies in $(0,-\log q)$. The result permits any multiplicity at zero. A separate simple-vacuum result is needed in the physical phase. This is an equivalence for the tested operator. Its application from the unselected chamber to the selected theory is a sufficient condition.

## Why single probes suffice

Write $L(x)=\|x\|^2-\|Tx\|^2$. Contractivity applied to $T^2x-qx$ gives

$$
 2q L(Tx)\le q^2 L(x)+L(T^2x).
$$

Thus $L(T^n x)/q^n$ has nondecreasing successive differences. For each tested vector, arbitrarily late nonpositive slopes imply all slopes are nonpositive. The parallelogram identity gives $L(x+y)\le2(L(x)+L(y))$, so every finite combination has a bounded scaled sequence. A convex sequence bounded above cannot have a positive slope. Continuity gives $L(Tx)\le qL(x)$ on the full space. This removes the need to test mixed correlations separately.

For $y=(I-T^2)x$ the exact identity

$$
 q\|y\|^2-\|Ty\|^2
 =(1-q)\big[qL(x)-L(Tx)\big]+L(T^2x-qx)
$$

has a nonnegative right side. The closure of the range of $I-T^2$ is the orthogonal complement of its kernel. This proves the forward direction. Conversely decompose off the fixed component and use the squared norm of $T^2x-qx$ to recover the loss inequality. The [obstruction theorem](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L271) shows that failure at a proposed $q$ forces **one fixed probe** to violate the comparison at every sufficiently late triple.

## What must be proved on the lattice

[RegulatorTest](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L282) requires, for every word $i$ and threshold $N$, a fixed $n\ge N$ such that at every positive tolerance $\epsilon$ the same triple inequality holds with additive error $\epsilon$ cofinally along the filter. This is equivalent to the bound under the stated convergence of all fixed readings. In a Wilson application use the ordered limit for one retained extraction, with the same coupling as the construction. At spacing $1/D$ the readings differ by $D$ lattice ticks. A clock chosen near the middle of a thermal circle and moving to infinity with the regulator cannot count as the fixed $n$.

For a finite positive transfer sum $C(n)=\sum_a w_a r_a^n$, the [signed defect](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L383) is

$$
 D(n+1)-qD(n)=\sum_a w_a r_a^n(1-r_a)(r_a-q).
$$

Here $w_a\ge0$ and $r_a\ge0$. Only transitions with $q<r_a<1$ can increase the defect. In a thermal eigenbasis $r_a$ can be a ratio of two eigenvalues raised to $D$ ticks. They need not be excited eigenvalues relative to the vacuum. Terms with $r_a>1$ enter with a favorable sign. [The finite-list result](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L410) allows the number of terms to vary. If the three readings are approximated within $\delta$ and the weighted positive part in that band is at most $\delta$, the comparison holds with error $5\delta$. Bounding the positive part alone is sufficient and can be stronger than controlling the signed sum.

**Unproved analytic input.** Establish the signed comparison cofinally at arbitrarily late fixed physical triples for a total family of separated Wilson probes, with one common $q<1$. In a transfer proof the list normalization, ordering of limits and comparison to actual Wilson integrals also need justification. No spectral weight estimate in the indicated band has been obtained here.

## Moving to the selected phase

**Joint replay completed.** The [direct character proof](WILSON_PHASE_TRANSFER.md) now works with the upstream `YM.Spec.Final` record and actual ordered smearing. It bypasses the simultaneous approximation route described below. The uniform comparison remains open.

[The selected-space theorem](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L337) and [packet exclusion](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean#L363) assume that the first three moments of a dense set of target vectors can be simultaneously approximated by source vectors. This suffices because $L(Tx)\le q L(x)$ involves only moments at $0,1,2$. After transfer the range argument applies in the target. The simple-vacuum hypothesis then excludes nonzero orthogonal packets with a one-unit return greater than $q$ times their squared norm. For $0<E<-\log q$, a packet in $(0,E]$ has return at least $e^{-E}$ times that norm.

Here is a mathematical way to supply the approximation using the [previously identified compression formulas](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states). This specialization has **not** been replayed against the external Lean library.

1. For a finite phase word combination, take the associated map $U$ from the unselected ground space into the unselected chamber. The three compressed operators $B_j=U^*T^{2j}U$, $j=0,1,2$, are in the unital norm-closed ground-space star algebra. The phase character $\chi$ gives the desired three real values $c_j=\chi(B_j)$.
2. Put $A=\sum_{j=0}^2(B_j-c_j I)^*(B_j-c_j I)$. Since $\chi(A)=0$, $A$ cannot be bounded below by $\epsilon I$ for any $\epsilon>0$. Otherwise $I-A/\|A\|$ has norm strictly below one, and the geometric series gives an inverse of $A$ in the algebra, contradicting the character.
3. Choose unit ground vectors $g_k$ with $\langle g_k,A g_k\rangle\to0$. Then $\|T^j U g_k\|^2\to c_j$ simultaneously. Finite phase words are dense. Approximation by them and a diagonal choice extend the three-moment approximation to the physical image using the isometry and the integer heat identities. The selected zero-energy space still needs its upstream uniqueness theorem.

The pinned external package uses Lean 4.32.0. The local general argument uses Lean 4.28.0. The [new audit](scripts/check_wilson_phase_transfer.py) ports the general criterion into the external environment and checks the direct transfer on the same extraction. It has not identified the earlier [scalar hierarchy](WILSON_REFLECTED_EXTENSION.md) with the accepted Wightman theory.

## A finite window can look gapped

Take $q=1/2$ and

$$
 C(n)=4^{-n}+\frac{4^{-(N+2)}}{n+1}.
$$

This is the moment sequence of a unit atom at $1/4$ plus a small multiple of uniform measure on $[0,1]$. Under $r=e^{-E}$ that measure reaches every positive energy interval next to zero, with no atom at zero energy. There is no gap. For $n\le N$ the fast term contributes $-3\cdot4^{-n}/16$ to the defect. The positive contribution of the other term is at most $4^{-(N+2)}$. Thus every one of these tests passes. Eventually the polynomial term wins. With $N=500$, exact rational arithmetic gives the first failure at $n=511$. This is a control example, not a Wilson model.

## Verification

Run `python3 -B -W error scripts/check_wilson_three_readings.py` from the project root. It checks the exact controls and replays 30 named Lean results, including the three-reading equivalence, its regulator version, the selected-space implication and the finite-list bound. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. These are separate from the previous six-module audit.
