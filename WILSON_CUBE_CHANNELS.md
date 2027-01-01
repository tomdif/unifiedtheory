# How much of a one-link heat bath is slow after revealing part of one slab?

27 December 2026 (New York) · Conditional argument for review · [Cube criterion](WILSON_ONE_CUBE_SEED.md) · [Previous link test](WILSON_LINK_REVEAL.md) · [Propagation identity](WILSON_SPARSE_DYNAMICS.md) · [Companion channel test C781](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/orbit_coarse.md)

## 1. Test on the actual law

Fix the level-zero parameter and calendar. Write $Y=U_0$ for the actual level-zero random field with law $\nu$ from the Wilson four-cube of side $n=P D_N$ ticks, with $P$ a large admissible even integer. Use the [inverse sampling assumptions including V14 with tags and V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels) and the last noise bounds [C782](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/orbit_coarse.md#1-locality-in-an-averaged-sense). Use $M\ge1$ independent of $P,N$ bounding above each one-link conditional density and its reciprocal against probability Haar. This follows from C782 also for partial conditioning, by averaging. The upper bound may be very large. We need no coarse reflection positivity or logarithmic Sobolev inequality.

On the level-zero cube use two slabs $A,C$ about times $0,P/2$ of radius $c_0\log(2P)$, enlarged to include incident links. The constant $c_0$ is sufficiently large and independent of $P,N$. Choose **any order** on the links in $A$. For $j\in A$ let $J_j$ be those strictly before $j$. Write $P_i$ for conditional expectation given all links except $i$, $D_i=1-P_i$, and put
$$
 \begin{aligned}
     L_J&=\sum_{i\notin J}D_i,\qquad S^J_t=e^{-tL_J},
                   &E_J&=\mathbb E[\,\cdot\mid Y_J],\\
     f_j(Y)(v)&=\frac{d\mathcal L(Y_j\mid Y_{j^c})}{dv}(v),
                   & \mathcal H&=L^2(SU(2),dv).
 \end{aligned}
$$
Here $j^c$ means all other links. The generators are for single-link conditional resampling at rate one per **free** link. The pinned record is always distributed according to its true marginal. Functions such as $f_j$ live in $L^2(\nu;\mathcal H)$ and operators act on the field variable. The null projection of $L_J$ is $E_J$, by equivalence to product Haar at each finite size and the identity $\langle f,L_J f\rangle=\sum_{i\notin J}\|D_i f\|_2^2$.

There is a finite $K$ depending only on the fixed data such that, for $\ell=\log(2P)$ and $\lambda=K\ell^8/P^2$,
$$
  \boxed{\quad
       1-\exp[-Y_n(n)/2]
        \ \le\ \frac{M}{2}
             \sum_{j\in A}\|\mathbf1_{(0,\lambda]}(L_{J_j}) f_j\|_2^2
                       +O(P^{-20}) .\quad}                          \tag{1}
$$
$Y_n(n)=\log\operatorname{Tr}Q_n^n$ is the **fine** thermal log trace in Perron units, including all sectors. Constants in the error are independent of depth and the order. In (1) one may replace each squared norm by
$$
    \mathbb E\langle f_j(Y(0)),f_j(Y(2t))\rangle_{\mathcal H}
                         -\|E_{J_j}f_j\|_2^2,
            \qquad t=cP^2/\ell^7                                  \tag{2}
$$
for sufficiently small fixed $c>0$. The process for term $j$ is stationary with generator $-L_{J_j}$. This alternative uses no spectral cutoff. Formula (1) and the version with (2) are separate upper bounds.

For example, use $Y_n(n/2)\le L=C_*P^2$ under the rough trace hypotheses in the [cube proof](WILSON_ONE_CUBE_SEED.md#1-one-small-number-on-the-symmetric-geometry). The following **open estimate** suffices
$$
       \sum_{j\in A}\|\mathbf1_{(0,\lambda]}(L_{J_j}) f_j\|_2^2
                         \le \frac{.004}{M C_*^3 P^6}.             \tag{3}
$$
The same threshold works with (2). For sufficiently large $P$, (1) then gives $Y_n(n)\le .0049/L^3$. Only one such fixed $P$ is needed, with the right uniformity in the fine cutoff and reference volume. There is no requirement on modes orthogonal to the one displayed density at each step. This differs from [C781](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/orbit_coarse.md), which uses dissipation relative to the entropy of a channel with no fixed pins.

## 2. Transferring the bound through the history

Use V17 with physical separation parameter a sufficiently large multiple of $\ell$. Its complete-slice version gives TV error $\epsilon\le P^{-60}$ between the law of the fine opposite cuts and the output of two separate channels fed by $Y_A,Y_C$. For measures $p,q$ write $a(p,q)=\int\sqrt{dp\,dq}$. The change of the affinity of a joint law with its product of marginals is at most $3\sqrt{2\epsilon}$ under this TV perturbation, by the triangle inequality on square roots, including the two marginal factors. The affinity increases under separate channels by conditional Cauchy–Schwarz. By [the opposite-cut inequality (1)](WILSON_ANTIPODAL_INFORMATION.md#1-two-sided-estimates) and Jensen,
$$
         e^{-Y_n(n)/2}\ \ge\ e^{-I(Y_A;Y_C)/2}-3\sqrt{2\epsilon}.
                                                                    \tag{4}
$$
In particular we do not need a continuity bound for the entropy of a fine cut, or an estimate on the number of fine links in terms of $P$.

For $J=J_j$ put $g_j=E_{J\cup C} f_j-E_J f_j$. These conditional means are exactly the two one-link densities in the chain rule. The inequality $\log u\le u-1$ and the lower density bound give
$$
       I(Y_A;Y_C)=\sum_{j\in A} I(Y_j;Y_C\mid Y_{J_j})
                            \le M\sum_{j\in A}\|g_j\|_2^2 .         \tag{5}
$$
In particular $E_Jg_j=0$, $\|g_j\|_\infty\le 2M$ in Hilbert norm, and $\langle f_j,g_j\rangle=\|g_j\|_2^2$. The full group-valued test avoids a loss from discretizing the one-link observation.

## 3. Exponential locality on average

For $i\ne k$ let $d_4(i,k)$ be the maximum of the four circular basepoint distances. Let $\rho_{ik}$ be the maximal correlation between $Y_i,Y_k$ conditional on all remaining links. Then there are constants $b_1,b_2>0$ such that
$$
     \mathbb E\rho_{ik}\le b_1 e^{-b_2 d_4(i,k)},\qquad
     \|f_j-E_{B_R(j)\setminus\{j\}}f_j\|_2
                               \le b_1 e^{-b_2 R} .                \tag{6}
$$
Here $B_R(j)$ uses $d_4$ and $1\le R\le P/8$. To check the second estimate, apply the argument of [C783–784](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/orbit_coarse.md#1-locality-in-an-averaged-sense) with updated set **one link**. The ratio between the conditional densities at a replacement value and the original value is the mean, given all observations, of the ratio of the corresponding noise factors. With observations restricted to the ball the formula is unchanged with the smaller conditioning. By V14 on the fixed neighborhood of the last input needed by the noise, the expected TV difference of those posteriors is at most $C(1+R)^4 e^{-c'R}$. In detail the approximating kernel reads inside the ball for large $R$, so conditional averaging gives the same error for the restricted posterior, and the two errors add. The noise ratios are uniformly bounded above and below. This controls the expected supremum of the difference of the log ratios, hence of log densities by normalization. Use bounded densities and reduce the exponential rate for the stated $L^2$ estimate. At depth zero use the nearest plaquette law directly.

For the first estimate let $W$ be the remaining record outside $\{i,k\}$. The squared conditional correlation is bounded by the squared Hilbert–Schmidt norm of the centered conditional density relative to its two marginals. Consequently
$$
      \mathbb E\rho_{ik}^2
         \le M\,\mathbb E\|f_i-E_W f_i\|_{\mathcal H}^2 .
$$
Indeed one integrates the squared difference of the conditional densities of $Y_i$ given $(W,Y_k)$ and $W$, divided by the latter, against Haar and the conditional law of $Y_k$. Here $E_W$ denotes conditioning on the record $W$. Choose $R$ a small fixed fraction of $d_4(i,k)$ rounded down, and use optimality of conditional expectation and the second estimate. Bounded distances are harmless. No estimate uniform in the other links follows from (6).

## 4. Propagation with any fixed subset omitted from the generator

Here is the step allowing the **averaged** input (6). Let $F$ have pointwise Hilbert norm at most $M$, reading free links only at times in $U$ and possibly all pinned links. Set $h_s=S^J_s F$, $w_i=\exp(\theta d(i,U))$, $\theta=256\ell/P$, with $d$ circular **time** distance, and
$$
                   W(s)=\sum_{i\notin J} w_i^2\|D_i h_s\|_2^2 .
$$
By the [projection identity in §2](WILSON_SPARSE_DYNAMICS.md#2-weighted-propagation), using only free indices,
$$
      W'(s)\le -\sum_{i,k\notin J}(w_i-w_k)^2
                              \Re\langle D_i h_s,D_k h_s\rangle .   \tag{7}
$$
The identity holds coordinatewise in the Hilbert space. The bound on each negative cross term before integration, conditional on all links other than the two, is one half of $\rho_{ik}$ times the sum of the two conditional squared norms. This is the two-projection comparison in that link, valid also for Hilbert-valued functions by summation.

Split the ordered pairs at $d_4=R=\lceil C_1\ell\rceil$. At short distances use $\rho\le1$ and $|w_i-w_k|\le w_i(e^{\theta R}-1)$ and the same bound from $k$. The maximum row has $O(R^4)$ terms. At long distances the Markov contraction in Hilbert supremum norm bounds each conditional squared norm by $4M^2$. Use (6) and $w_i^2\le e^{\theta P}$. Thus for sufficiently large fixed $C_1$,
$$
 W'(s)\le C_2\ell^8 P^{-2} W(s)
                +C P^8 M^2 e^{\theta P-b_2R}
           \le C_2\ell^8 P^{-2}W(s)+P^{-80}.                       \tag{8}
$$
The order of choices is important. The exponent 256 is fixed before $C_1$, and then $c$ in (2) is chosen so $c C_2\le1$. Hence $W(s)\le C P^5$ through time $t$, since $W(0)\le 4M^2P^4$. This use of boundedness for distant terms does not apply to arbitrary $L^2$ tests.

Take $F=E_{B_R(j)\setminus\{j\}}f_j$ with $C_1$ large enough also for error $\|F-f_j\|_2\le P^{-60}$ in (6). For large $P$ the times of $C$ have distance at least $P/3$ from $U$. Every free derivative of $g_j$ outside $C$ vanishes, since $J$ is pinned. Therefore
$$
 \begin{aligned}
  |\langle f_j-S_t^J f_j,g_j\rangle|
    &\le 2P^{-60}\|g_j\|_2+
       \int_0^t W(s)^{1/2} e^{-\theta P/3}
                      \left(\sum_{i\in C}\|D_i g_j\|_2^2\right)^{1/2}ds\\
    &\le O(P^{-55})\,\|g_j\|_2 .
 \end{aligned}                                                     \tag{9}
$$
The exponent has ample room even using $|C|\le4P^4$.

## 5. The spectral implication

Divide (9) using (5), with a zero norm treated separately. This gives
$$
       \|g_j\|_2\le \|(S^J_t-E_J)f_j\|_2 + O(P^{-55}).
$$
The square of the first norm is (2). The contribution to it above $\lambda$ is at most $M^2 e^{-2t\lambda}\le M^2 P^{-60}$ for $cK\ge30$. Square, sum over at most $4P^4$ links, and use (4)–(5) with $1-e^{-x}\le x$ to prove (1) and its variant.

There is a scalar conditional Poincaré version. For each $j$ average over the true values $w$ of $Y_{J_j}$. If except on a set of marginal probability $\eta_j$ the conditional gap on the free coordinates is **strictly greater** than $\lambda$, then the corresponding squared norm in (1) is at most $M^2\eta_j$. Indeed the semigroup acts separately on each fiber, hence so do its spectral projections by bounded Borel calculus. Each remaining fiber costs at most $M^2$. It suffices that $\sum_j\eta_j\le .004/(M^3 C_*^3 P^6)$. The threshold $\lambda=K\ell^8/P^2$ can tend to zero even though the conclusion uses a strictly positive physical gap.

## 6. Scope and coefficient matching

The estimate on this cube is at its given coupling. For the physical consequence use the hypotheses of [the cube criterion §5](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion), in particular the trace comparison and selected reconstruction there. For every sufficiently large reference volume and sufficiently deep refinement use the **actual reference bare coefficient** on the auxiliary $P$ cube. The inverse sampling estimates, $M$ and the constants above must be uniform for this choice. One route to transferring a directed calendar to the auxiliary cube is [Y32](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/matching/stability.md#5-consequences-for-the-choice-of-bare-parameter) conditional on [its matching hypotheses](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/matching/inputs.md). There is no substitution of a nearby coefficient in a total partition function.

Under these assumptions a sufficiently large fixed $P$ meeting (3) gives selected physical gap at least $1/(60P)$. Equivalently, if that conclusion fails then at each sufficiently large admissible fixed $P$ there must be failures of (3) arbitrarily far along the reference and refinement limits. For a fixed order at least one term at a failure exceeds $.004/(M C_*^3 P^6 |A|)$, with $|A|=O(P^3\log P)$. This pins down both an observable and a rate range in which a failure must be seen. No smallness of that spectral weight for Wilson is established here.
