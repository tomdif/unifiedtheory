# A mean-square test on a single random pair of links

29 December 2026 · Conditional Wilson gap criterion for review · [Heat identity](WILSON_TWO_HEAT_TIMES.md) · [Gauge averaging](WILSON_FOUR_LINK_SCORES.md) · [Half shifts](WILSON_HALF_SHIFT_AMPLIFICATION.md)

## 1. Finite geometry and numbers

Use ordinary $SU(2)$ Wilson with one fixed bare coefficient throughout each comparison. Take a torus of **time length $N$ and three spatial lengths $2N$**, in ticks, with $N$ even and at least four. Let $X,X'$ be the two full spatial cuts at time zero and $N/2$. Either use $A=X,C=X'$ directly or suppose that from two records $A,C$ one can generate a pair of cuts by separate channels with independent private randomness, whose joint law differs from $(X,X')$ by total variation at most $10^{-10}$. Total variation is the supremum over events.

Let $M_A,M_C$ be the link counts of the two input records, with joint positive continuous density. Use the single target
$$
    \mathscr R^2=M_A M_C\,
      \mathbb E\left[e^{24(s+t)}
            \big\|\nabla_i\nabla_j\log p_{s,t}(Y)\big\|^2\right].     \tag{1}
$$
Choose a uniform random link on each side and independent heat times of rate 24, and actually add that much heat independently to every link on its respective side before evaluating at $Y$. All the other output links are retained. Equivalently use the [four posterior draws](WILSON_TWO_HEAT_TIMES.md#3-a-four-copy-formula) when the representation applies. This is an expectation over all observations and latent data. No extremum over probes or conditioning on worst pin values occurs.

**Sufficient tests.** Each row gives a lower bound $G/(2N)$ per lattice tick on the full transfer gap for every spatial rectangle with sides at least $2N$, at the same coefficient.

| Required upper bound on $\mathscr R$ | Upper bound on $I(A;C)$ | Upper bound on excited trace $U_N$ | $G$ |
|---:|---:|---:|---:|
| $4.8$ | $.08$ | $.08698$ | $.03290$ |
| $4.7$ | $22.09/288$ | $.08000$ | $1.05626$ |
| $4.4$ | $19.36/288$ | $.07000$ | $1.73719$ |

Here $U_N=\operatorname{Tr}(T/\ell)^N-1$ on the spatial cube of side $2N$ with $\ell$ the Perron value. For actual full cuts $M_A=M_C=24N^3$. The first threshold is precisely a root mean square at most $1/(5N^3)$ on the normalized tensor $Z$ of [the heat identity](WILSON_TWO_HEAT_TIMES.md#1-an-exact-mean-square-with-no-optimal-predictor-to-choose).

**The numerical premise on the refining Wilson fields remains open.** An order $N^{-3}$ bound without a suitable constant would not establish it. The average over heat times cannot be replaced by its limit at large times.

## 2. Proof

From (1) of [the heat identity](WILSON_TWO_HEAT_TIMES.md#1-an-exact-mean-square-with-no-optimal-predictor-to-choose), $I(A;C)=\mathscr R^2/288$. For a joint probability and the product of its marginals the square-root affinity is at least $\exp(-I/2)$ by Jensen. It increases under separate channels by conditional Cauchy–Schwarz. A change of total variation at most $\epsilon$ in the joint law changes that affinity by at most $3\sqrt{2\epsilon}$ since the joint square root and both marginal square roots change in $L^2$ by at most $\sqrt{2\epsilon}$ each.

For the exact opposite cuts the square-root joint kernel is $(T/\ell)^{N/2}/\sqrt{1+U_N}$ by the transfer formula. Its pairing between the two square-root marginal unit vectors is at most the operator norm, giving
$$
     (1+U_N)^{-1/2}\ge
             \exp(-\mathscr R^2/576)-3\sqrt{2\epsilon}.              \tag{2}
$$
See [the antipodal comparison](WILSON_ANTIPODAL_INFORMATION.md#1-two-sided-estimates). Bound the last subtracted term by $1/20000$ and $e^{-x}$ below by $1-x+x^2/2-x^3/6$ to verify the third column. Apply the [ordinary half-period theorem](WILSON_HALF_SHIFT_AMPLIFICATION.md#1-one-ordinary-trace-at-one-length) with $s_0=2N,\ a_0=N$ to obtain the last column.

## 3. Two fixed-width records in the mesh limit

For one application take $N=P d$ with fixed large admissible even physical length $P$ and $d$ ticks per unit tending to infinity. Use the actual sampled history to level zero at the working bare coefficient on this **rectangle**. Require the [separate conditional sampling estimate](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels) with tags on this family, or directly the separate-channel total variation estimate above. In particular retain the applicability and scheduling assumptions, including if an ambient family tunes its own bare coupling. At level zero take all four outgoing links at every site of time distance at most $r$ from time zero, and the corresponding record at $P/2$, with $r=\lceil c\log(2P)\rceil$ and $P>4r+4$. Under the stated uniform sampling estimates one takes $c$ sufficiently large and then $P$ sufficiently large as in [the cube comparison](WILSON_CUBE_CHANNELS.md#2-transferring-the-bound-through-the-history).

Here $M_A=M_C=32(2r+1)P^3$. For the first row it suffices that
$$
          \left(\mathbb E\|Z\|^2\right)^{1/2}
                       \le\frac{.15}{(2r+1)P^3}.                  \tag{3}
$$
The law is the true sampled marginal. Under gauge covariance and the final independent emission and bounded log-gradient assumptions, [the local score representation](WILSON_FOUR_LINK_SCORES.md#1-latent-likelihoods) makes the four-copy integrand bounded uniformly in $P$ and depth. Its conditional distribution still depends on the entire two records. The record sizes are fixed through refinement.

For a common row at all sufficiently fine cutoffs, the finite bound means a lower rate $G/(2P)$ in physical units. To pass to a selected physical mass retain the [same-coefficient and reconstruction inputs](WILSON_ENTROPY_SEED.md#8-applying-the-criterion) and their transfer to the states of interest. The trace conclusion of the half-period theorem also gives exponentially small thermal tails on sufficiently large ambient cubes. A strict upper limit under a row suffices without specifying a convergence rate in the mesh.

The identity converts the full information question to the mean square of local **conditional** scores, with an exact normalization and no maximization. It does not convert it to an ordinary two-plaquette correlation estimate. [The calibration](WILSON_SCORE_CALIBRATION.md) gives a case where the latter misses all the dependence.

[Checks](scripts/wilson_two_heat_checks.py) · [Record](data/wilson_two_heat_checks.json) · [Lean](UnifiedTheory/Audit/WilsonTwoHeatBounds.lean)

