# A split transfer with a momentum-zero gap and very small reflected trace

29 December 2026 · Abstract model for review · [Line construction](WILSON_AFFINE_ARMS.md) · [One reflected closing](WILSON_SINGLE_KLEIN_CLOSING.md) · [Channel bound](WILSON_KLEIN_AFFINITY.md) · [Checks](scripts/wilson_affine_arm_checks.py) · [Scalar Lean](UnifiedTheory/Audit/WilsonAffineArmBounds.lean)

## 1. The additional issue with translations

A very slow negative-parity state at **zero** momentum would already be excluded by the first spectral test in the second link. Here the negative parity is carried solely by moving states. The construction uses a wall position translated on a periodic grid. One can impose a second independent transverse direction with square symmetry. At every fixed parameter the limiting partition functions exist at all positive clocks, the ordinary traces have finite log cost, the reflected traces stay positive, and all momentum labels below any fixed energy stabilize. In the large-parameter comparison the reflected trace can nevertheless be much smaller than the required lower bound.

Use the matrices $F,R,L$ and scalars $a,b$ of the first link. Add a wall register $z\in\mathbb Z/M$ with $M$ even and $M\ge4$. Let $U$ translate it by half a period. Take $D$ ticks per unit and $d>0$. On this register let $H$ be the one-step heat kernel with eigenvalues
$$
       h_k=\exp[-d\,\omega_M(k)/D],\qquad
       \omega_M(k)= (M/\pi)^2\sin^2(\pi k/M).
$$
It is real symmetric, stochastic and strictly positive, since it is a positive-time simple continuous-time nearest-neighbor walk on the connected cycle (the multiplier of $2-S-S^*$ is $M^2/(4\pi^2)$ for the unit translation $S$). Define
$$
       T=\frac{H\otimes F + H U\otimes F R}{2(a+b)},\qquad
       \mathcal R=1\otimes R,\qquad \zeta=(a-b)/(a+b).
                                                                    \tag{1}
$$
Both $F$ and $FR$ have the nonnegative split representations, using respectively increasing and decreasing lines. Thus at every pair of wall values the arm kernel is a sum of identical nonnegative factors on the two arms. All entries of $T$ are strictly positive since $F+FR=(g+Rg)(g+Rg)^{\mathsf T}$. A wall history may include the choice of factor. The half-period sign acts on the **Fourier modes** and never requires a signed path weight.

At character $k$ the arm matrix in the numerator is $h_k F(1+(-1)^k R)$. The sole nonzero eigenvalue in that character, and its parity, are
$$
 \boxed{\quad
    \lambda_k=h_k\begin{cases}1& k\ \text{even},\\ \zeta&k\ \text{odd},\end{cases}
         \qquad \mathcal R_k=(-1)^k. \quad}                         \tag{2}
$$
In particular $T$ is positive semidefinite, normalized to its unique vacuum. Momentum zero has no other positive level. All the ordinary and reflected traces with any real grid translation are nonnegative at every positive integer clock, directly from the entries. Two independent copies with common parameters, simultaneous arm exchange, independent translations and interchange of the copies give the square-symmetric version. Their split formula is obtained by tensoring the two on each arm. One can take any additional electric action trivial. In particular this construction involves no cancellation between electric characters.

## 2. Limits, including a Gaussian estimate

Let $M\to\infty$ through even values as $D\to\infty$ and take $\log N\ge D^2$ for the arm discretization. For integer clocks $m/D\to t>0$, an additional wall translation through a fraction tending to $\alpha$ gives the limits
$$
   Z(t,\alpha)=\sum_{k\in\mathbb Z}e^{-dt k^2}e^{2\pi i k\alpha},
         \qquad J(t,\alpha)=Z(t,\alpha+1/2).                        \tag{3}
$$
Indeed $1-\zeta=O(1/\log N)$ and $\omega_M(k)\ge 4 k^2/\pi^2$ for centered indices. This gives domination and the asserted stabilization on bounded energy windows whose endpoints avoid the limiting levels. The physical energies are $dk^2$. The limit in two directions is the product with one factor per direction.

At zero displacement put $x=dt$. The ordinary trace is at most $1+\sqrt{\pi/x}$ by comparison with the Gaussian integral. For $0<x\le1$, Fourier expansion of the periodized Gaussian gives
$$
   J(t,0)=\sqrt{\pi/x}\sum_{j\in\mathbb Z}e^{-\pi^2(j+1/2)^2/x}
             \le 3\sqrt{\pi/x}\, e^{-\pi^2/(4x)} .                  \tag{4}
$$
Here $j(j+1)\ge2j$ for $j\ge0$. In particular positive-clock traces remain strictly positive at each fixed $d$.

For example let $Q\to\infty$, let $B$ be dyadically rounded up from $Q^5$, take $T_*=\lceil QB\rceil$, $A=QB$, and choose $d=A^{-3}$ before taking the mesh limit for each $Q$. At $t=3T_*$ one then has
$$
     \log J(t,0)\le -c A^2,\qquad
     \log Z(u,0)=O(\log Q)\quad(u\ge1/8).
$$
The same orders hold in two directions, where the logs double. These are precisely the sizes that separate the extra reflected lower test from a polynomial log-trace budget when the weak zero-momentum threshold is constant. The comparison concerns **one spatial shape**. It cannot be used to infer failure on compatible Wilson rectangles.

## 3. Which information is missing?

At the finite regulator the one-step split in (1) permits conditioning on both the wall coordinates and the hidden nonnegative factor at each step, with free constant end vectors. The two arm histories are then independent copies given this record. The affinity proof in the third link applies with this full record. In particular for even $m=2l$ the mean conditional one-arm information $I$ between times $0,l$ obeys
$$
   \operatorname{Tr}(\mathcal R T^{2l})
                   \ \ge\ \limsup_{h\to\infty}\exp[-4\mathbb E_h I] .
$$
Here $h$ denotes free padding and the inequality follows by conditional affinity, Jensen and the convergence to stationary marginals at fixed mesh. Consequently the necessary conditional information at the parameters of §2 is of order **at least** $A^2$, whereas the ordinary two-cut information is at most $O(\log Q)$ after refinement. One may take $m$ even and $m/D\to3T_*$. Knowledge of the common factors can change the amount of transmitted information by a very large amount even after excluding momentum-zero excitations.

In a Wilson application one should use more of the geometry, such as a bound for the actual records in a fixed neighborhood or an argument comparing different spatial shapes. The model has no longitudinal local plaquette law, no nontrivial representation of the translations moving the reflection walls, and no crossing identity for a second time direction. Its wall register and hidden factors are not Wilson holonomies. It settles the narrower question about the abstract transfer assumptions only.
