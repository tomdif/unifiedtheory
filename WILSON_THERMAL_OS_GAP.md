# A finite cube test for a gap in the reconstructed Hamiltonian

31 December 2026 · [Thermal proof](UnifiedTheory/Clay/YangMills/WilsonThermalOSGap.lean) · [Cube proof](UnifiedTheory/Clay/YangMills/WilsonThermalCubeGap.lean) · [Earlier pressure recursion](UnifiedTheory/Clay/YangMills/WilsonCubePressureDoubling.lean) · [Replay](scripts/check_wilson_thermal_os_gap.py)

**The result is conditional.** The theorem [gap_from_small_cube](UnifiedTheory/Clay/YangMills/WilsonThermalCubeGap.lean#L535) gives a sufficient condition for a positive spectral gap in the project's full Schwartz Osterwalder–Schrader reconstruction. The hypotheses have not been established for four-dimensional continuum Yang–Mills.

**Later results.** The [rectangle argument and reflected reconstruction](WILSON_REFLECTED_EXTENSION.md) raise the rate at the same pressure threshold to $-\log(0.39)/R$. The [two-mark comparison](WILSON_THERMAL_MARKS.md) and a compatibility estimate on reflected tensors permit a separate reconstruction without imposing a common bound on the raw lattice hierarchy. The formulas below describe the original cube result.

## What the theorem proves

Write $L_j=\log Z(2^j N,2^j N,2^j N,2^j N)$ for ordinary log partitions at the same bare parameters within one regulator. The numerical test at the smallest pair is

$$
  L_0-\tfrac1{16}L_1\le\tfrac1{1500}.
$$

One needs such a pair at **each sufficiently late regulator on a single refining family**, with a common physical upper length $R>0$. The number of lattice ticks $N$ may change. Under the other hypotheses below the lower bound is

$$
  m_R=\frac{\log(1500/1339)}{R}\simeq\frac{0.11354204}{R}.
$$

The conclusion includes an actual weak limit along the project's regulator ultrafilter, the four translation identities, reflection positivity, and a self-adjoint nonnegative Hamiltonian. The normalized vacuum spans the zero-energy space. Every real $\lambda$ in $(0,m_R)$ has a bounded two-sided resolvent in the graph sense. At least one finite positive real energy lies outside the resolvent. These are exactly [the project's spectral requirements](UnifiedTheory/Clay/YangMills/SpectralGap.lean). They do not by themselves identify a full Yang–Mills field theory.

## Which inputs are still needed

1. Choose the Wilson action, renormalized observables, spacings tending to zero and physical periods tending to infinity. Prove regulator-uniform bounds by continuous Schwartz seminorms at all orders.
2. Realize the [grid](UnifiedTheory/Clay/YangMills/WilsonThermalCubeGap.lean#L267) by the actual partition integrals. Supply cyclic permutation symmetry and the positive transfer trace factorization at three successive dyadic clock lengths. Prove the small-cube inequality above. The theorem accepts abstract values with these identities. Lean does not infer their identity with a Wilson integral from the name of a structure.
3. For the terminal geometry, identify the full inverse purity with that of a leading spectral section plus a summable omitted tail. For the retained section supply the [marked data](UnifiedTheory/Clay/YangMills/WilsonThermalCubeGap.lean#L477) using common clocks and power sums for all labels. Prove convergence of the errors against the **actual finite Wilson correlations** at half-separations $0,1,2$ and a uniform bound on a repeated four-insertion sum for each fixed label. The constants may depend on the label. These estimates include control of truncation and clock rounding.
4. Prove that one actual centered reflected correlation at half-separation zero stays above a fixed positive number. Without this provision the limit could contain only the vacuum.
5. For the Millennium problem, establish the further field-theoretic axioms and Yang–Mills identification for the intended groups. The local reconstruction in this proof uses a hierarchy of scalar observables. A separate formalization with a different physical interface requires an identification theorem.

The bounds in items 1–4 must hold on the same trajectory. The project has a separate [sharper numerical criterion](WILSON_COUPLED_CORNERS.md). Its constants and propagation argument are independent of the conservative dyadic estimate here.

## How the cube calculation works

For a positive transfer list with the largest eigenvalue scaled to one, set $z(k)=\sum_i\lambda_i^k$. The function called *loss* in Lean is the logarithm of inverse purity,

$$
 H(k)=\log\frac{z(k)^2}{z(2k)}.
$$

Multiplying all eigenvalues by a common positive scalar cancels from this expression. The two adjacent losses use $z(k), z(2k), z(4k)$. Their bounds follow from $1\le z(4k)\le z(2k)\le z(k)$ and $z(2k)\le 1+(z(k)-1)^2$. The construction *summableTriple* proves these inequalities for summable excited weights, including countably many. Cyclic symmetry and $H(k)\ge0$ give all four directional comparisons. Applying the existing four-direction recursion to $w_j=L_j-L_{j+1}/16$ gives

$$
  1339\,w_J\le (1339/1500)^{2^J}.
$$

At the terminal rectangle, the halved clock has length $2k$ in physical units and $2k\le R\,2^J$. Each retained eigenvalue is for two units of time. The doubled rectangle is the cube at level $J+1$. The loss at this clock is bounded by $16w_J$. The lemma *truncation_loss* shows that omitting a sorted summable tail can only decrease this loss. If the retained powers have sum $A$ and squared sum $B$, and the omitted powers have corresponding sums $s,t$, sorting gives $tA\le sB$. Thus $A^2/B\le(A+s)^2/(B+t)$.

Consequently the retained part satisfies $z(k)^2\le(1+q^k)z(2k)$ with $q=e^{-2m_R}$. As $z(2k)\le z(k)$, the excited trace at $k$ is at most $q^k$. The same bound with exponent $2r$ holds at the longer thermal clock $2r\ge k$. This does not assume an eigenvalue gap as a premise.

## From thermal measurements to a spectral interval

At fixed cutoff the label's complex matrix $u$ has thermal mean zero, $\sum_i\lambda_i^{2r}u_{ii}=0$, and $\lambda_0=1$. For the selected positive spectrum set

$$
 C(n)=\sum_{i,h}\lambda_i^{2r}|u_{ih}|^2(\lambda_h/\lambda_i)^n,\qquad
 M=\sum_{i>0}\lambda_i^{2r}\Big(\sum_h|u_{ih}|^2\Big)^2.
$$

The four-insertion estimate controls $M$ by the diagonal terms of the repeated Gram sum. Write $E(n)$ for the part of $C(n)$ with $i>0$ and $\tau=z(2r)-1$. Thermal centering and Cauchy–Schwarz give

$$
 |u_{00}|^2\le\tau C(0),\qquad E(0)^2\le\tau M,
 \qquad E(1)^2\le E(0)C(2).
$$

The last inequality also covers $\lambda_h/\lambda_i>1$. The vacuum row away from its first entry contributes at most $q C(0)$ at $n=1$. Combining these inequalities gives

$$
 C(1)\le(q^{2r}+q)C(0)+\sqrt{\sqrt{q^{2r}M}\,C(2)}.
$$

The seminorm bound and matching at $n=2$ bound $C(2)$. Passing to the limit yields the factor $q$ for each centered canonical state at one step. Shifting a label again gives an admissible label. Iteration therefore bounds its entire integer orbit. Contraction controls the interval between consecutive integers, and the project's [diagonal decay theorem](UnifiedTheory/Clay/YangMills/OSPhysicalDecay.lean) extends the estimate to the completed space at rate $m_R$. No qualitative clustering assumption is used.

## Replaying the checks

Run from the project root with the pinned Lean toolchain and the OS dependencies built.

```sh
python3 -B -W error scripts/check_wilson_thermal_os_gap.py
python3 -B -W error scripts/check_wilson_radial_observation.py --lean
```

On 31 December 2026, Lean 4.28.0 checked 130 theorems across six modules. These comprise 29 thermal results, 30 cube results, 6 earlier pressure results, 22 improved cube results, 28 two-mark results and 15 reflected reconstruction results. The first command elaborates the six proof bodies together and inspects each theorem's transitive axiom list. It permits only *propext*, *Classical.choice* and *Quot.sound*. The second command checks the separate audit series, including [PhysicalFloor](UnifiedTheory/Audit/WilsonPhysicalFloor.lean) and [FejerSweep](UnifiedTheory/Audit/WilsonFejerSweep.lean). These checks verify deductions under their stated hypotheses. They do not evaluate the numerical Wilson partition functions.
