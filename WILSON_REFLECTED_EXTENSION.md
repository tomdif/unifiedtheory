# Reconstructing a gap from two reflected measurements per label

31 December 2026 · [Lean proof](UnifiedTheory/Clay/YangMills/WilsonReflectedExtension.lean) · [Replay](scripts/check_wilson_thermal_os_gap.py) · [Earlier cube argument](WILSON_THERMAL_OS_GAP.md) · [Two-mark estimates](WILSON_THERMAL_MARKS.md)

**The Yang–Mills problem remains open.** The [new theorem](UnifiedTheory/Clay/YangMills/WilsonReflectedExtension.lean#L396) gives a conditional spectral gap for a translation-invariant, reflection-positive hierarchy built from limits of finite Wilson integrals. The choice of physical insertions and their estimates are inputs. The theorem does not force a continuum limit, physical units, a particular coupling trajectory, gauge-invariant local insertions, Euclidean covariance, locality or a non-Gaussian field theory. Those properties require separate work.

## Why change the reconstruction?

For the defining $SU(2)$ proposal with $a^{-4}$ normalization and arbitrary additive identity subtraction, the [second moment obstruction](UnifiedTheory/Clay/YangMills/WilsonPhysicalSecondMoment.lean#L194) proves divergence on a fixed test when $a\downarrow0$, $\beta\to\infty$ and eventually $\beta\le b\log(1/a)$ for some fixed $b>0$. This rules out the old common bound on the raw hierarchy along such a family. It does not address every renormalization.

The new input consists of continuous observables $F_k(i)$ on a boundary and one half of a periodic Wilson lattice. The positive-time label $i$ can represent a whole product. Renormalization within a half must be part of the choice of $F_k$. The finite law gives a reflected Gram matrix $K_k(i,j)$. Reflection positivity for that matrix follows from [the site-reflection proof](UnifiedTheory/Clay/YangMills/ReflectedWilsonKernel.lean).

[Compatibility](UnifiedTheory/Clay/YangMills/WilsonReflectedExtension.lean#L105) is an actual remaining estimate. At each order present a test $f$ as a finite linear combination of reflected tensors, translation differences and order-zero tests. Apply the same coefficients to the entries $K_k(i,j)$, zero for translation differences, and the integrals of the order-zero tests. The resulting scalar $A_k$ must satisfy

$$
  |A_k|\le p(f)+\varepsilon
$$

eventually for each fixed presentation and each positive tolerance, with a common continuous seminorm $p$ at that order. In particular, presentations of zero must tend to zero. Bounds on individual entries alone do not suffice. Even the vacuum column includes tests involving multiple fields in a single half, so uncorrected contact divergences cannot simply be ignored.

[The construction](UnifiedTheory/Clay/YangMills/WilsonReflectedExtension.lean#L119) uses the same regulator ultrafilter for all readings. Domination implies that the limiting functional descends to the represented subspace. Hahn–Banach extends it continuously to all Schwartz tests. The specified relations give normalization and translations. Positivity passes through finite Gram sums. There is no claim of uniqueness of this extension in the theorem or convergence of arbitrary raw lattice moments to it.

## What two measurements say

Let $D_i(n)$ be the squared norm at Euclidean time $n$ of the centered state associated with $i$. It is the limit of the reflected reading with time separation $2n$ after subtraction of the squared vacuum overlap. Self-adjoint time evolution and Cauchy–Schwarz imply

$$
  D_i(n+1)^2\le D_i(n)D_i(n+2).
$$

For $q=\exp(-2m)$ with $m>0$, suppose that for each label $i$ there exist integers $b\ge0$ and $h\ge1$ with

$$
  D_i(b+h)\le q^h D_i(b).
$$

These times may depend on $i$. If $D_i(1)>qD_i(0)$, log-convexity propagates the strict reverse inequality to every successive step, contradicting the observed decrease. [The Lean argument](UnifiedTheory/Clay/YangMills/WilsonReflectedExtension.lean#L175) never divides by a potentially zero sample. Applying the initial estimate to every time translate now gives $D_i(n)\le q^n D_i(0)$. A contraction bound fills the intervals between integer times.

The quantifier over **all** labels including their shifts is essential. A rapid decrease for one state can coexist with slow excitations elsewhere. An additional lower bound for one centered reading at zero ensures a nontrivial orthogonal sector. The [spectral target](UnifiedTheory/Clay/YangMills/SpectralGap.lean#L32) includes a unique normalized vacuum up to phase, positive energy, an open interval in the real resolvent and a finite positive spectral point.

## Passing the finite test

[PairTest](UnifiedTheory/Clay/YangMills/WilsonReflectedExtension.lean#L321) asks for a thermal slice comparison per label. The earlier slice correlation must be at most the earlier Wilson reading up to a vanishing error. The later Wilson reading must be at most the later slice correlation up to a vanishing error. Projecting onto transitions from the leading state to excited states lowers the earlier slice correlation. The later projection error tends to zero by the [shorter two-mark bound](UnifiedTheory/Clay/YangMills/WilsonThermalMarks.lean#L186). Every retained eigenvalue contracts by the required factor via [the rectangle trace estimate](UnifiedTheory/Clay/YangMills/WilsonImprovedCube.lean#L279). That proves the required decrease without assuming a gap of the limiting Hamiltonian.

For $L_j=\log Z(2^jN,2^jN,2^jN,2^jN)$ at the same bare parameters, the earlier cube bound implies a directional bound on $2\log Z(2N,2N,2N,N)-L_1$. Tracking that directional loss through four successive side changes improves the constants. Each row also requires the scale, positive transfer traces, tail ordering and terminal trace identity in [Receipt](UnifiedTheory/Clay/YangMills/WilsonImprovedCube.lean#L265).

| Upper bound on $L_0-L_1/16$ | Factor in the rectangle recursion | Conditional lower bound on $m$ |
| --- | --- | --- |
| $1/700$ | $0.997$ | $-\log(0.997)/R\approx 0.003005/R$ |
| $1/800$ | $0.835$ | $-\log(0.835)/R\approx 0.180324/R$ |
| $1/1500$ | $0.39$ | $-\log(0.39)/R\approx 0.941609/R$ |

Here $R$ is a fixed upper physical scale in the witness. At the original pressure threshold [rate_fast](UnifiedTheory/Clay/YangMills/WilsonImprovedCube.lean#L213) proves the new rate exceeds eight times the earlier $\log(1500/1339)/R$. This compares sufficient inequalities. No numerical physical gap is inferred. The [original family conversion](UnifiedTheory/Clay/YangMills/WilsonImprovedCube.lean#L320) also works with the earlier hypotheses.

## Verification and remaining work

Run `python3 -B -W error scripts/check_wilson_thermal_os_gap.py` from the project root after building the project's OS dependencies. Lean 4.28.0 checked 130 named theorems in six modules. The transitive axiom lists used only `propext`, `Classical.choice` and `Quot.sound`.

For a physical application one must choose a refining sequence and actual local observables, verify compatibility with any needed counterterms, establish the rectangle and two-mark estimates and a surviving signal for those same observables, and identify the resulting fields and their symmetries. A formal gap under these hypotheses alone does not solve the Clay problem. The [neutral covariance proposal](WILSON_NEUTRAL_CLOCK_REVIEW.md) is a separate analytic direction, outside the 130-theorem audit.
