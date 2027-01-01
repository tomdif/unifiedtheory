# A local reflection test for the measured exit actions

25 December 2026 EST · Proof for review · [Rational replay](scripts/wilson_signed_exit.py) · [Scalar checks](UnifiedTheory/Audit/WilsonSignedExit.lean) · [Three extra iterations](WILSON_FIT_EXTENSION.md)

## 1. Which operator?

[Wave 63 §2](mass_gap_swarm_20261221/route_f_formal_comp/WAVE63_RG_EXIT_GAP_JACOBIAN_AND_FIBER_LAB.md#2-exp-1a--direct-63-terminal-gap-check-at-1d-rg-exit-actions-12-chains-times-1500-meas) reports exit gaps of about $7.5$ and $8.2$ from $b_0=3,4$. Those numbers cannot be used as lower bounds on a transfer mass gap.

* [The Python driver](mass_gap_swarm_20261221/route_f_formal_comp/wave63_mechanism_discovery_lab.py#L258) retains six of the eight coefficients, dropping the bent loops and the centered pair. [The two-slice kernel](mass_gap_swarm_20261221/route_f_formal_comp/_wave63_exit_and_n2_kernel.c#L180) also retains just the short-time orientation of the temporal rectangles. Its boundary weights are open.
* [The estimated ratio](mass_gap_swarm_20261221/route_f_formal_comp/wave63_mechanism_discovery_lab.py#L276) is a plaquette covariance divided by a variance. Even in the stationary setting with a positive self-adjoint transfer, it would give a Rayleigh quotient **at most** the top nonconstant eigenvalue ratio. Minus the logarithm gives the opposite direction from a gap lower bound. For example a normalized positive transfer with two excited eigenvalues $1-\epsilon$ and $.0003$ has a test vector supported on the latter with ratio $.0003$ for arbitrarily small $\epsilon>0$. The open boundaries introduce a further difference. A negative estimate within noise gives no lower bound.
* In the full eight-coefficient fits there is a strict violation of time-site reflection positivity (RP). We prove this below even for **gauge-invariant** half-space observables. It applies to the five recorded actions as exact numerical inputs, independently of their error bars as estimators. It also applies to the six-coefficient version if both rectangle orientations are restored.

The direct Wilson law and every exact [time-plane observation](WILSON_SPATIAL_POLE.md#1-rule-and-result) have time-site RP. Indeed given both boundary time planes on an even torus, the two Wilson halves are conditionally independent mirror copies. The observed plane links depend only on that plane and independent pin noise. After including the noise on the planes in the conditioning, the two observed halves have the same property. Iterate or use the conditional expectation of a half-test at the preceding level. This argument works at every fixed depth with deterministic pin strengths on compatible tori.

## 2. A single pair

Take even temporal period at least six and spatial periods at least six. Fix the time-zero reflection and one spatial link $e$ on its plane. Let $A,B$ be the corresponding spatial links at times $+1,-1$ transported back to the two endpoints of $e$ using the adjacent temporal links. Thus $A,B,U_e$ are unit quaternions with the same two gauge endpoints. Conditional on all other original links, $(A,B)$ are Haar coordinates. Under the fitted law $Q$ their density is proportional to
$$
        \exp\{W_+(A)+W_-(B)-h A\cdot B\},
        \qquad -h=\beta_{R,t}<0.                                   \tag{1}
$$
Here $W_\pm$ use only links in their own closed halves, and are reflections of one another. Indeed the only time-diameter-two loop through $+1$ reaching $-1$ is the rectangle with long time direction through those exact spatial links. Its trace is $A\cdot B$. A bend occupies at most two neighboring time layers. A perpendicular pair of spatial plaquettes occupies at most two neighboring layers, and a perpendicular pair of temporal plaquettes has a spatial translation. Every other term meeting a chosen link can be put into its own $W$. The same observation applies at the opposite reflection plane, which a loop beginning at $+1$ can reach but cannot cross for the periods specified.

Take $F_+=e^{-W_+(A)}(A\cdot U_e)$, with $F_-=\theta F_+$ its reflection. Only terms through the selected link are included in $W_+$, so this is bounded and gauge invariant. The test cancels both local fields in (1), leaving a strictly negative integral. Explicitly,
$$
   \frac{E_Q F_+F_-}{E_Q e^{-W_+-W_-}}
             =-\frac{I_2(h)}{4 I_1(h)} <0 .                          \tag{2}
$$
The uniform sphere integral at fixed $A$ tilts $B$ towards $-A$ and $E_{\rm Haar}(A\cdot U_e)^2=1/4$. One may also use oddness and the strict monotonicity of the exponential for the sign. This argument needs only $h>0$.

There is a sharp lower bound in log-density oscillation. Suppose another law has log density relative to $Q$ equal to a sum of reflected half terms, a term independent of $A,B$, and a remainder of oscillation strictly below $2h$ in $A,B$, uniformly in the other links. Assume bounded half terms. Cancel the half terms along with $W_\pm$ and use as test the difference of equal Haar caps about $U_e,-U_e$. In the two same-sign cap products the exponent from $-hA\cdot B$ is at most $-h+o(1)$, and in the two opposite-sign cap products it is at least $h-o(1)$. For sufficiently small caps the negative terms dominate, still contradicting RP. Removing the crossing interaction itself costs oscillation $2h$. The same argument on $m$ parallel edges of the cut gives the necessary oscillation $2mh$ for the simultaneous remainder, using both caps in product and changing all signs together.


Conversely for this family, giving the long-time rectangles their own coefficient $c\ge0$ suffices for site RP. All remaining terms split into closed halves, with plane-only terms divided equally. The crossing factors at both cut planes are positive kernels by
$$
           e^{c A\cdot B}=\sum_{n\ge0}\frac{c^n}{n!}
                               \langle A^{\otimes n},B^{\otimes n}\rangle.
$$
Expand the finite product and integrate the two halves against Haar to obtain a sum of squares for each fixed pair of boundary planes. This proves sufficiency even if the short-time rectangles and the bends have either sign. Setting just the long-time coefficient to zero is therefore a minimal repair in the preceding local oscillation sense. Site RP alone does not give a gap.

## 3. A quantitative local test

A test with controlled size gives a lower bound on the difference of probability laws. Use $P$ for any law with time-site RP on gauge-invariant tests and let $Q$ be as above. Write $s,t,a,b,u,-h,l,d$ for the eight fitted coefficients in the order spatial and temporal fundamental, adjoint, rectangles, bends and centered product. For any centers in $[-1,1]$ the one-link log weight $W_+$ has a linear field of magnitude at most
$$
      H=4|s|+2|t|+12|u|+5h+72|l|+48|d|,
$$
and the remaining term has oscillation at most $L=(4/3)(4|a|+2|b|)$. There are six incident faces, each with four parallel neighbors whose centered traces have absolute value at most two. Neither member of such a pair shares a link with the other. There are twelve spatial rectangles and six temporal rectangles, of which one was separated in (1). The same holds in the other half.

The following are sufficient for the numerical bounds,
$$
          H\le65/16,\qquad L\le .12,\qquad 0<h\le.01.                \tag{3}
$$
Consider the one-link laws $\mu_\pm$ proportional to $e^{W_\pm}$ before including the crossing. Their four-dimensional real covariance matrices have $\Sigma_\pm\ge vI$, $v=.06$. To see this, a linear tilt of magnitude $r$ on $S^3$ has partition function
$$
 Z(r)=\sum_{n\ge0}\frac{r^{2n}}{4^n n!(n+1)!}.
$$
Its two covariance eigenvalues are $(Z''Z-Z'^2)/Z^2$ and $(Z'/r)Z/Z^2$. Both numerators have nonnegative even coefficients. For the first use the double integral of $(x_1-y_1)^2 e^{r(x_1+y_1)}/2$. The [rational verifier](scripts/wilson_signed_exit.py) truncates numerators at degree 36 on the left of each interval $[j/128,(j+1)/128]$, $0\le j<520$. It evaluates the denominator at the right endpoint with a geometric tail. This gives a lower bound $.07116$ before the adjoint term. The variational description of variance as an infimum over constant centers allows a factor $e^{-L}\ge1-L$ for the remaining tilt.

Use
$$
 f_+(A)= v U_e^t \Sigma_+^{-1}(A-E_{\mu_+} A),\qquad
 f_-(B)=\theta f_+,\qquad X=f_+ f_- .
$$
The vector and covariance transform orthogonally at the two endpoints, so $f_+$ is an invariant half-test. Conditionally on the other links let $E_0$ integrate against $\mu_+\otimes\mu_-$. Then
$$
 |f_\pm|\le2,\qquad E_0 f_\pm=0,\qquad E_0 f_\pm^2\le v,\qquad
 E_0 X(A\cdot B)=v^2.
$$
For the last assertion the first vector moment in each half is $v U_e$. Taylor expansion of the crossing and $E_0|X|\le v$ give
$$
 E_0 Xe^{-h A\cdot B}\le-hv^2+\tfrac12 h^2 e^h v .
$$
Its denominator is at most $e^h$. Under (3), for each configuration of all other links this yields
$$
 E_Q(X\mid{\rm rest})\le-.89 h v^2,\qquad
 E_Q(X^2\mid{\rm rest})\le e^{2h} v^2 .                              \tag{4}
$$
Here $e^h\le1.02$, $e^{-h}\ge .99$. In particular $E_P X\ge0$ gives
$$
          \|P-Q\|_{\rm TV}\ge .89 h v^2/8 .                          \tag{5}
$$
This requires only the marginals on the bounded stencil used to evaluate $X$.

## 4. Entropy cost

Suppose $P$ has the same RP property about every time plane. Let $T$ be the temporal period and $V$ the spatial volume. Use $\lfloor T/5\rfloor$ planes with cyclic distances at least five. On each plane choose links of one spatial orientation with bases separated by spatial graph distance at least three, at least $V/25$ of them by greedy packing. Any two spatial links of that orientation involved in one term have basepoint separation at most two in space. Thus, given all other links, the selected pairs of targets are independent under $Q$, and each test uses no other target. They number $M\ge VT/225$.

For $\lambda=.8h$ the bound $|X|\le4$ and (4) give
$$
 E_Q(e^{\lambda X}\mid{\rm rest})
 \le 1-.8(.89)h^2v^2+.32h^2e^{4\lambda+2h}v^2
 \le \exp(-.36 h^2 v^2),
$$
using $e^{.052}\le1.06$. Multiply conditionally. The relative entropy inequality with the test $\lambda\sum X$ gives
$$
                 D(P\Vert Q)\ge .36 h^2 v^2 M.                     \tag{6}
$$
There is no RP assumption on any conditional law of $P$. Only the unconditional expectation of each half-test product enters. To derive the entropy inequality directly, tilt $Q$ by the exponential of the test and use nonnegativity of the relative entropy to the tilted measure.

## 5. Five instances

The inputs are the stored decimal values in [Wave 62](mass_gap_swarm_20261221/route_f_formal_comp/wave62_mechanism_discovery_results.json) for the first two rows and [the three continuations](data/wilson_fit_extension.json) for the rest. Bounds in the last two columns are rounded down, the $H,L$ columns up.

| $b_0$ and seed where applicable | $H$ | $L$ | $h$ approximately | Lower bound (5) | Lower bound (6) per selected pair |
|---|---:|---:|---:|---:|---:|
| $3$ | $3.928$ | $.038$ | $.001773$ | $7.10\,10^{-7}$ | $4.07\,10^{-9}$ |
| $4$ | $4.022$ | $.116$ | $.004147$ | $1.66\,10^{-6}$ | $2.22\,10^{-8}$ |
| $6$, 640000 | $3.828$ | $.075$ | $.000333$ | $1.33\,10^{-7}$ | $1.44\,10^{-10}$ |
| $6$, 3400000 | $3.828$ | $.070$ | $.001511$ | $6.05\,10^{-7}$ | $2.96\,10^{-9}$ |
| $6$, 4400000 | $3.873$ | $.087$ | $.009018$ | $3.61\,10^{-6}$ | $1.05\,10^{-7}$ |

These are small lower bounds. The error cannot be set to zero or treated as a uniform $o(VT)$ entropy cost for the transplanted fits. The sign test leaves open exponential clustering of the signed actions, and a comparison through a controlled interaction norm might still work. A positive gap for the original Wilson measure requires estimates on the true observation law and the information between observations.

[The nine Lean declarations](scripts/CheckWilsonSignedExit.lean) check scalar implications. The conditional identities, locality argument, rational tilt calculation and application to the stored coefficients are separate.

