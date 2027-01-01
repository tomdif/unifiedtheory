# Why a binary prediction test on the coarse strips suffices

28 December 2026 · Conditional argument for review · [Strip events](WILSON_ALTERNATE_STRIP_EVENTS.md) · [Alternating projections](WILSON_CONSTANT_SWEEP.md) · [Quarter turn](WILSON_QUARTER_TURN_TEST.md)

## 1. The true even and odd cuts

Use [the hypotheses and sizes of the binary test](WILSON_ALTERNATE_STRIP_EVENTS.md#1-a-probability-estimate-with-fixed-relative-loss). Suppose (1) there holds on the true or labeled strips. Write $\mathcal X,\mathcal Y$ for the even and odd sublists of the complete fine cuts at times $\lfloor is/q\rfloor$. Since $16\mid q$, the four measured times $0,s/4,s/2,3s/4$ are exact and all even. Use the TV comparison by the two separate channels from the two strip lists as in [the sparse test](WILSON_FIXED_LEVEL_HEAT.md#2-from-inputs-to-fine-cuts). Equivalently, just for the two lists one can use [V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels), taking its separation parameter a sufficiently large multiple of $\log(2P)$ inside the unused gaps. Increase $C_0$ for TV error $\delta\le P^{-160}$. In the latter proof the factor for a whole cube or for the sum of all measured sites is polynomial in $P$. The additional input for [the diameter information budget](WILSON_TURNING_DIAMETERS.md) remains in force.

For $|f(\mathcal X)|\le1$ the strip estimate (3) after separate channels and the bounded prediction loss comparison give
$$
  \operatorname{Var}(f)\le L\,\mathbb E\operatorname{Var}(f\mid\mathcal Y)
                             +\epsilon',\qquad
     L=32\tau^{-2},\qquad \epsilon'=32P^{-132}+4(1+L)\delta.        \tag{1}
$$
All variables in (1) now refer to the actual fine marginal.

## 2. Locality of the alternating projections

Let $P_{\rm e},P_{\rm o}$ be conditional expectations onto the even and odd sublists of that marginal. On the space of even readings set $R=P_{\rm e}P_{\rm o}P_{\rm e}$. This is a positive semidefinite self-adjoint Markov contraction, and
$$
          \langle f,(1-R)f\rangle
                            =\mathbb E\operatorname{Var}(f\mid\mathcal Y).
$$
The mean is preserved, as is the bound one. Since $R^2\le R$, iteration of (1) gives
$$
               \operatorname{Var}(R^j f)
                      \le (1-1/L)^j\operatorname{Var}(f)+\epsilon'.  \tag{2}
$$
No spectral assertion for general unbounded readings is used.

For either pairing in [the quarter-turn proof](WILSON_QUARTER_TURN_TEST.md#1-the-two-tests) let $f,g$ be the two readings on the two disjoint sets of even positions. Their initial separation in cut indices is $q/4$. Integrating out one parity in the first function enlarges its support by at most one index step. This is because the original transfer product induces a nearest-neighbor density on the full cut list and, conditional on a parity, all cuts of the opposite parity are independent bridges between their two neighbors. The same conditional independence implies that inserting this conditional integration in the first function preserves the pairing with $g$ whenever their active positions are disjoint. Indeed, conditional on the retained parity, the free positions used by the two functions are disjoint.

Take $j=q/16-1$. Then $4j<q/4$. Inserting the projections in $R^{2j}f$ requires at most $4j$ effective parity changes, so the supports stay disjoint throughout. The means are unchanged and self-adjointness gives
$$
   |\operatorname{Cov}(f,g)|
      =|\operatorname{Cov}(R^{2j}f,g)|
      =|\operatorname{Cov}(R^j f,R^j g)|
      \le e^{-j/L}+\epsilon'
      \le P^{-128}.                                                \tag{3}
$$
Here $j/L\ge256\log(2P)-1/L$, and $P$ is sufficiently large for the fixed $\tau$. Both pairings meet the required bounds. This proves the claimed implication.

The physical spectral gap would follow from a bound on this one supply of event probabilities, subject to all the stated construction and comparison hypotheses. The time Markov property used above is only for the fine cut marginal. No such property is assumed for the two groups of coarse strips.

## 3. A precise obstruction if the gap conclusion fails

Fix an admissible large $P$ and fixed $\tau$ under the same hypotheses. For an individual fine cube where $Y(s)>.0049/(B_0P^2)^3$, (1) of [the binary test](WILSON_ALTERNATE_STRIP_EVENTS.md) must fail once the mesh is sufficiently fine. Thus on that cube there exist two events $E,F$ on alternating strips with
$$
         P^{-132}\le\Pr(E)\le1/2,\qquad
         \Pr(E\mathbin{\triangle} F)<\tau\Pr(E).
$$
The assertion holds also for the indicated label arrays. This is conditional on the large-trace case and the other inputs. The conversion of the one-cube estimate to a statement about a selected continuum spectrum has the quantifiers of [the physical conclusion](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). In particular a failure of the physical conclusion need not give large trace on every mesh.
