# A restricted two-sphere test for the neutral Wilson gap

29 December 2026 (New York) · Conditional implications for review · [Exchange geometry](WILSON_EXCHANGE_DIRECTIONS.md) · [Obstruction](WILSON_EXCHANGE_OVERLAP.md) · [Bridge](WILSON_BRIDGE_STIFFNESS.md) · [Finite checks](scripts/wilson_exchange_direction_checks.py) · [Selected deductions](UnifiedTheory/Audit/WilsonExchangeDirectionBounds.lean)

## 1. One crossing and its copy

Use the two adjacent spatial fields $(X,Y)$ in common frames, with the pin data $I$ and [the actual two-sided density](WILSON_MIDPOINT_TRANSFER.md#1-two-different-end-weights-are-allowed). Take two independent copies of the **whole pair**, given $I$. Apply [the exchange coordinates](WILSON_EXCHANGE_DIRECTIONS.md) to this doubled system of spatial links. Thus there is a copy sum on each lower link and another on each upper link. The arithmetic midpoint $M=(X+Y)/2$ within one crossing is a different quantity from the copy sums. For an invariant real reading $H(M,I)$ put
$$
 A_H=\frac{H(M^{(1)},I)-H(M^{(2)},I)}{\sqrt2},\qquad
         \mathcal D(A_H)=\mathbb E\sum_i|\nabla_{n_i} A_H|^2 .
$$
The sum uses the two-spheres for both lower and upper fields. The crossing density is invariant under simultaneous gauges on $X,Y$ given $I$. Thus equations (2) and (3) of the exchange calculation give, with $g_e=\nabla_{M_e}H$,
$$
 \begin{aligned}
 \mathbb E A_H^2 &=\mathbb E\operatorname{Var}(H\mid I),\\
 6\mathcal D(A_H)
 &=\mathbb E\sum_e\left(
       |g_e|^2-\frac{(X_e\cdot g_e)^2+(Y_e\cdot g_e)^2}{2}\right)
   \le \mathbb E|\nabla_M H|^2 .                                  \tag{1}
 \end{aligned}
$$
Indeed the two original round gradients are the two tangent projections of $g_e/2$. This gives the precise normalization even if the pins break time reversal.

Suppose $\mathbb E A_H^2\le\kappa^{-1}\mathcal D(A_H)+\epsilon$ for all allowed $|H|\le1$ with bounded derivatives. Then the squared one-step contraction for the [prediction estimate](WILSON_MIDPOINT_TRANSFER.md#2-the-two-projections-and-the-sharp-constant) is at most $(1+3\kappa/b)^{-2}$, with additive loss equal to one minus that factor times $\epsilon$. In the stationary common-frame crossing without pins, a homogeneous estimate on these tests therefore gives energy at least $\log(1+3\kappa/b)$ in lattice units. At $D$ ticks per unit a lower bound $\kappa\ge(b/3)(e^{m/D}-1)$ would yield energy at least $m$ in physical units for that finite system. This is a sufficient test. The angular bound at such a scale is open.

## 2. A physical length with pins

In [the bridge setting](WILSON_BRIDGE_STIFFNESS.md#1-one-time-sampled-inside-a-strip), let $n=\ell D$ be the fine length of one third of the strip, $P$ the physical side, $I=(X_0,X_{3n})$ and $J$ uniform in $\{n,\ldots,2n-1\}$. Use $I,J$ as the shared data in §1. The copies are otherwise independent. For a nonnegative bounded Riemann-integrable $a$ let
$$
  \Delta_{P,D}=\sup_{H}
       \left\{\mathbb E[a(J/n)A_H^2]-\frac{6n}{b}\mathcal D(A_H)\right\},   \tag{2}
$$
where $H$ is bounded by one, smooth with bounded midpoint derivatives, invariant in the common frame and independently invariant on the pins. By (1) this dominates the original bridge defect. Consequently under **all** the local, repair, limiting and reconstruction inputs of the [bridge implication](WILSON_BRIDGE_STIFFNESS.md), the estimate
$$
   \limsup_{P\to\infty}\limsup_{D\to\infty}\Delta_{P,D}=0,\qquad
               A=\int_1^2 a(t)\,dt>\log4                            \tag{3}
$$
would give $m_{\rm sel}\ge\ell^{-1}\operatorname{arcosh}(e^{A/2}/2)$. For example use $a=1.4$, which asks for angular strength $1.4b/(6n)$ with the vanishing integrated error in (2). Only the weighted predictions specified in §2 of that bridge argument need to be tested. This implication does not establish the hypotheses on the chosen refining family.

## 3. Why an unrestricted odd estimate fails

The test $A_H$ in (1) is odd under exchange, but the larger class of all odd functions of the data and the directions is inadmissible for (2). In fact [typical conditioned fields](WILSON_EXCHANGE_OVERLAP.md) admit nearly binary odd functions of variance approaching one with exponentially small angular energy in the spatial period at all sufficiently large $b$. A sign stays at distance at least $1/\sqrt3$ from the difference space by [the three-copy identity](WILSON_EXCHANGE_DIRECTIONS.md#3-an-odd-variational-space-with-a-restriction-on-the-test). Allowing a variable amplitude leaves a genuine issue.

The [aligned example](WILSON_ALIGNED_EXCHANGE_PLANE.md) separately shows why it would be too strong to ask for the bound at *every* pin and sum, even on a local invariant difference. The averaged inequality in (2) is still meaningful. An [even formulation](WILSON_UNSIGNED_EXCHANGE.md) separates control of the magnitude from the problem of how much the sums alone disclose.

