# Transporting zero momentum on a tube with a fixed screw

28 December 2026 · Proof for review under the rectangular extraction hypotheses · [Integer labels](WILSON_SCREW_LABELS.md) · [Determinant factorization](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator) · [Spectral application](WILSON_SCREW_SPECTRAL_TEST.md)

Fix a rational seam displacement $\theta\in\mathbb T^2$, using the periods and units of [the label argument](WILSON_SCREW_LABELS.md). Vary the longitudinal length $s$ with transverse lengths one. Use **ordinary** bulk and planar subtractions throughout. Let $\eta_2^\theta(s)$ denote the second largest absolute log exponent per clock in the neutral, translation invariant space, multiplicities counted. This includes the leading state in the count. A missing eigenvalue is assigned $-\infty$. Use upper mesh limits.

For rational $0<a<x<y$ the following holds:
$$
 \boxed{\displaystyle
     \eta_2^\theta(x)\le (1-d) h(a)+d\,\eta_2^\theta(y),\qquad
                          d=\frac{x-a}{y-a}.
 }                                                                  \tag{1}
$$
Here $h$ belongs to the ordinary rectangular family. The same inequality applies at any fixed rank. In particular an upper bound for the **absolute** second exponent at one shape is enough in an application to shorter tubes. A gap measured down from the screw vacuum can supply such an upper bound since the screw vacuum exponent is at most $h(y)$.

## 1. Unmarked and projected powers

At ordinary clock $t$ the unmarked power on the screw torus, read in the $y$ direction, is the rectangular transfer at spatial sides $(1,1,t)$ with closing translation $\theta$. In particular its holomorphic continuation in $s$ to the right half-plane satisfies
$$
                   |Z_\theta(t,z)|\le \exp D(\Re z,t).
                                                                    \tag{2}
$$
The real upper bound holds also on the regulator. Taking arbitrarily long clock at fixed regulator gives the vacuum comparison. For (2) use the spectral powers in the $y$ reading and the common mesh extraction at fixed ratios. At real $s$ the original power sums are nonnegative sums over levels. With the absolute exponents used here an upper bound at a smaller time suffices for local finiteness and tail control, even if the whole sum tends to zero.

For a fixed integer $m$ first project onto neutrality and invariance under the translations through $1/m$ of each of the three **period vectors**, using compatible ticks. For the projected powers we claim holomorphy and
$$
          |Z_{\theta,m}(t,z)|
            \le \max_{q\mid m}\exp D(\Re z/q,qt).                   \tag{3}
$$
All real auxiliary ratios here are admissible. The projection is a finite group average on physical states. The center flips commute with translations there, since translating a flat sign cochain preserves its holonomies.

Here are details for one term. In coordinates $(x,y,z_\perp)$, with $x$ time, the two active generators are
$$
       P=(t,(p/q)s,(p/q)\theta+b),\qquad S=(0,s,\theta),
$$
where $p/q$ is reduced and $b$ is a fixed rational transverse vector from the other two translations. Take generators $qP-pS$ and $A P+D S$ with $Ap+Dq=1$. In the $y$ reading the former is the spatial period $(qt,0,qb)$, and the latter has clock $s/q$ with a fixed closing by $(At,\theta/q+A b)$ in the remaining coordinates. This is an exact primitive basis change. All data except the clock are fixed in that reading.

For completeness consider electric signs. A temporal seam with a flat spatial sign cochain is a closed plaquette sign field whose flux on any pair of the purely spatial periods is trivial. In the new basis any flux purely in the new spatial wall is between the $qt$ generator and a transverse cycle. Represent it by static signs on the $x$ joining stack, using transverse seam cochains. The ordinary classification by six period fluxes applies on these tori with a shifted identification. Indeed their cubical complexes are translation quotients of the contractible grid, topologically tori with the displayed primitive generators. Two closed sign fields with the same six evaluations differ by the coboundary of a link cochain, removed by multiplying links by its signs.

The positive $y$ transfer with these fixed spatial signs uses positive spatial weights and the ordinary positive temporal kernel. The closing translation may move the stacks. Its pullback preserves the spatial fluxes, so compose it with a link sign change identifying the moved stacks with the fixed ones. The resulting unitary preserves the spatial weights and commutes with the temporal kernel since that kernel uses the same substitution on both adjacent walls. The remaining choices of mixed flux with the $y$ generator are implemented by the three flat seam flips at this closing. To see sufficiency, after the spatial curvature is fixed, composing any one lift by a flat cochain gives every possible triple of additional holonomies at the final join. The flux classification just given then identifies the desired sign field.

Drop the resulting unitary for the absolute trace bound at complex $z$. At real positive clock in the resulting majorant, read the spatial $qt$ period as time. Its translation $qb$ and fixed transverse electric flips are now a unitary closing of the ordinary trace with other sides $(1,1,\Re z/q)$. Dropping this closing proves (3) at compatible ticks for the positive majorant. For intermediate real parts bracket by neighboring integer clocks by log convexity. Uniform compact bounds and the common rational-grid extraction as in [the projected determinant argument](WILSON_INVARIANT_TUBES.md#2-lattice-projections-and-the-complex-variable) give (2)–(3). The real powers in the complementary projection are nonnegative as well, and its continuation is the difference of the other two. All subtractions used here are linear in $s$ for fixed $t$.

## 2. A bound independent of both denominators

At each fixed positive auxiliary clock $\tau$, form the [short-clock determinants](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md#1-the-short-clock-regularized-determinant) using $t=j\tau$ for integers $j\ge2$. For real spatial length the power sums needed for the product formula are obtained by the original time reading, including zero or missing lists. For nonrational real lengths one can take a sequence of rational lengths tending to the chosen point. Compact bounds on earlier powers give convergent subsequences of the ordered exponentials, padding by zero. Their higher sums converge by the same earlier bound and agree with the holomorphic slices by continuity. This suffices for the real determinant product at every real point.

The estimates (2)–(3) are locally at most exponential in $j$, as needed for the slit argument extending each determinant to the entire determinant variable. The unmarked determinant factors into the two projected determinants by the defining series and continuation. By (2), for $\Re z\ge a$ every reciprocal zero of the unmarked determinant has modulus at most $e^{\tau h(a)}$. This follows from convergence of the defining exponential series inside $|w|<e^{-\tau h(a)}$ by the ordinary earlier power bound. Thus every projected reciprocal zero has this same bound. In particular the comparison does not use $q h(a/q)$ or a lower bound on the screw partition.

The [sector and ordered-root argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md#2-a-sector-bound-on-every-zero) now gives (1) on the projected lists. It uses the just established reciprocal-zero bound for every auxiliary $\tau$, real power positivity and the analytic determinant. If a finite rank is missing the same rank is missing throughout by the rank conclusion there.

Finally choose a common large $m$ at $y$ for any prescribed finite lower cutoff on the exponent. By [the label bound](WILSON_SCREW_LABELS.md), only zero momentum can have all three integer labels divisible by $m$ above this cutoff. At $x$ the actual zero sector is contained in the projected list. More explicitly, take a subsequence realizing the upper limit at $x$, choose a finite cutoff $-C$ at $y$, and apply the projected inequality with right exponent at most $\max(-C,\eta_2^\theta(y))$ in the limit. Further extraction does not affect the chosen limit at $x$. Send $C$ to infinity. This proves (1) including the missing-rank convention.

