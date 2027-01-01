# A quantitative shortage test for light states in a mixture of vacua

26 December 2026 · Conditional proof for review · [Momentum cells](WILSON_OCCUPIED_MOMENTA.md) · [Invariant conditioning](WILSON_INVARIANT_VACUA.md) · [Addition for two copies](WILSON_SEPARATED_SPECTRA.md)

## 1. The test

Keep the Wilson transfer definitions of [the occupation test §1](WILSON_OCCUPIED_MOMENTA.md#1-a-spectral-exclusion-test). Explicitly, on cubes of side $s=PD$ ticks with $D$ ticks per physical unit and positive transfer eigenvalues $\lambda_j$ in a momentum basis $m_j$, put
$$
   p_j=\lambda_j^s/\sum_i\lambda_i^s,\quad
   E_{ij}=D\log(\lambda_j/\lambda_i),\qquad
   k_{ij}=2\pi(m_i-m_j)_{\rm principal}/P .
$$
Take the mesh limit first at fixed integer $P$, then $P\to\infty$. The principal difference is modulo $s$, not modulo $P$. In each cell of the mesh $k_q=2\pi q/P$ in $[-\pi,\pi)^3$ count the distinct $E_{ij}\in I=(u,v)$ having $k_{ij}=k_q$. Here $0<u<v<\pi$. Restriction to the same electric sector as $j$ is allowed if the readings preserve it. Denote this count by $N_{jq}$. Fix the annulus $B=\{\alpha<|k|<\beta\}$, $0\le\alpha<\beta<v$, and a fixed finite integer $M\ge0$. Put
$$
       h_j=\frac{\#\{q:k_q\in B,\ N_{jq}\le M\}}{\#\{q:k_q\in B\}},
       \qquad m_B=\sqrt{v^2-\beta^2}.
$$
Use
$$
       m_*=\begin{cases}
         m_B & M=0\ \text{and }u<\alpha,\\
         m_B/2 & \text{otherwise}.
       \end{cases}
$$
Let $Q$ be the projection of the continuum theory on **nonzero** energy-momentum in the future cone with invariant mass $<m_*$. It includes all nonzero null spectrum. Let $h(L)$ denote the zero-energy projection of a Euclidean word, as in the second link above. This differs from the finite column fraction $h_j$.

**Theorem, under the assumptions below.** For every fixed $\eta>0$,
$$
 \boxed{\displaystyle
  \liminf_{P\to\infty}\liminf_{D\to\infty}\Pr_p(h_j<\eta)
       \ \ge\ \sup_F
       \frac{\|Q[F]\|^4}{\|h((\theta F)F)\|^2} .}                     \tag{1}
$$
Here $F$ runs over finite positive-time word combinations with nonzero norm. The denominator is at least $\|[F]\|^4$ by the vacuum component, and the supremum is positive whenever $Q\ne0$. For a simple vacuum and $Q\ne0$ it is one, by density.

Thus if the left side can be made arbitrarily small by reducing $\eta$, there is a spectral gap of at least $m_*$ above the entire zero-energy space. For example it suffices along a common ordered extraction that almost all columns have $h_j$ bounded below by a fixed positive constant. When the vacuum is simple, even a positive upper limit of $\mathbb E_p h_j$ suffices. There is no a priori bound on $h_j$ along the refining Wilson trajectory in this proof. Zero-energy uniqueness and nontriviality are separate requirements.

**Assumptions.** Use the point-word, Euclidean rotation, reflection, positive energy and dense reconstruction hypotheses of [the invariant conditioning argument](WILSON_INVARIANT_VACUA.md), with bosonic words. Assume the convergence of ordinary readings and reflected composites there, including cross terms and integer translates. Use the one-reference pressure and reflected bounded-approximation assumptions of [the occupation test §2](WILSON_OCCUPIED_MOMENTA.md#2-hypotheses-on-the-extraction), including convergence of the ordinary pairings, **omitting** the vacuum clustering assumption. Allow the auxiliary placement averages as in [the adjacent reading construction](WILSON_ADJACENT_READINGS.md). Their limit is last, after $D$ and $P$. The counts and any masks of columns and cells below are independent of the chosen readings and the auxiliary limit. These hypotheses apply along the extraction under test. We do not assume that a single transfer eigenvector converges to the vacuum.

## 2. What a moving empty set excludes

First use any open patch $B'$ in the physical momentum zone and open interval $I'\subset I$, and a family $0\le\chi_j(k)\le1$ constant on mesh cells. Require that $\chi_j$ be supported on cells with centers in $B'$ where there is **no** transition in $I'$. Mesh cells are of side $2\pi/P$, with wraparound. The measure $dk$ on the momentum torus is normalized Haar. We use patches with closure inside the zone and boundary of measure zero.

Apply [invariant conditioning (9)](WILSON_INVARIANT_VACUA.md#4-families-indexed-by-a-second-momentum) to the weights $\int a(k)\chi_j(k)\,dk$. On a common subsequence we obtain positive contractions $D(k)$ almost everywhere, commuting with translations and boosts, zero off $\overline{B'}$. In formulas for operators the letter $D$ with an argument denotes these contractions, while the integer $D$ without an argument is the mesh resolution. Set $D_\chi=\int D(k)\,dk$. It obeys the composite identity [of the addition theorem (1)](WILSON_SEPARATED_SPECTRA.md#1-an-addition-rule-with-several-vacua). We show that
$$
   D_\chi\,\mathcal P
      \left\{p\ne0:\sqrt{\mu(p)^2+|k|^2}\in I'
                       \text{ for every }k\in\overline{B'}\right\}=0.   \tag{2}
$$
Here $\mathcal P$ is the joint projection measure and the set is restricted to the future cone. This is a restriction on the **conditioned** spectrum.

### 2.1 Keeping the cell mask in the limit

Choose $\phi$ continuous, positive on $I'$ and zero outside $I'$. Take any positive word combination with vector $f=[F]$. Use the seven spatial differences per direction of [the four-point estimate](WILSON_MOMENTUM_PARALLELOGRAM.md) in its lattice reading. Their continuum multiplier has squared modulus
$$
            W(k)=\prod_{a=1}^3|(1-e^{ik_a})/2|^{14}.
$$
With $A$ the resulting insertion in a slab of width $w$ ticks, the nonnegative cell profile is
$$
        g_j(k)=P^3\sum_{i:k_{ij}=k_q}
                   |A_{ij}|^2\lambda_j^{-2w}\phi(E_{ij})
                               \quad(k\text{ in cell }q).
$$
By construction $\int\chi_j g_j=0$ at every cutoff. The following is the use of the spatial estimate in the absence of vacuum clustering. For $\mathcal F_R$ convolution with the product Fejér kernel $F_R$ of total integral one,
$$
          \lim_{R\to\infty}\limsup_{\rm ordered}
                \mathbb E_p\|g_j-\mathcal F_R g_j\|_1=0 .              \tag{3}
$$
The inner limits here include any auxiliary averages taken last.

For clarity, first fold modulo $P$ and use $e^{-lE}$ instead of $\phi$ with $l$ a fixed nonnegative integer. For uniformly bounded readings the discrete Fourier coefficients have uniformly tight squared tails in thermal mean by [the spatial tail theorem](WILSON_MOMENTUM_PARALLELOGRAM.md#1-the-statement). A finite truncation consists of mesh characters approaching ordinary characters uniformly, with bounded mean squares for the coefficients. Parseval and the $L^2$ contraction give (3) in that case. For reflected approximations use the mean $L^1$ comparison
$\|A-A'\|_l(\|A\|_l+\|A'\|_l)$ of [the occupation argument (4)](WILSON_OCCUPIED_MOMENTA.md#3-convergence-in-the-individual-cells) before and after convolution. Approximate $\phi(-\log z)$ on $[0,2]$ by polynomials, extending by zero at zero. For $z=e^{-E}>2$ the thermal tail of a polynomial of degree $b$ is bounded by $C2^{-a}\|A\|_{a+b}^2$ for each integer $a>0$. The limiting norms are bounded independently of $a$ by positive energy. Remove the nonprincipal aliases with $E<v$ by [the pressure momentum estimate](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes), first for bounded readings and then by the same $L^1$ comparison. This proves (3) without concentration of any individual Fourier coefficient.

For fixed $R$ use continuous test functions $a(k)$ given by the finitely many characters in $F_R$. The weighted limits of the fixed Fourier coefficients with time factor $e^{-lE}$ are
$$
   \big\langle f,\big(\int a(k)D(k)\,dk\big)
                   e^{-lH+i\mathbf P\cdot x} W(\mathbf P) f\big\rangle .
$$
Indeed the coefficient is the diagonal of the reflected composite with a translated second word, with only mesh sinc factors tending to one. Use the same extraction for all these shifts. Complex $a$ follows by linearity. The polynomial and alias estimates just given remain valid with bounded weights. Positive energy and the cone make the limiting momentum for $\phi$ lie in the fundamental zone. Thus by (3) and the vanishing at each cutoff,
$$
   \lim_{R\to\infty} \int
     \langle f,D(k)\phi(H) W(\mathbf P) F_R(\mathbf P-k) f\rangle\,dk
                          =0 .                                        \tag{4}
$$
The integrand is nonnegative. The operator under this quadratic form after integration lies between zero and $\|\phi\|_\infty I$, since $D(k)\le I$ commutes with the translations and the kernel integrates to one. Hence (4) holds for every vector by density. Using just weak convergence of the average cell density in place of (3) would not justify (4).


### 2.2 Averaging boosts

In (4) replace $f$ by its boost and rotation transforms and average over the connected Lorentz group with a strictly positive smooth probability density relative to Haar measure. One can use products of the unitaries from [the rotation argument](WILSON_INVARIANT_VACUA.md#2-the-rotations-on-the-unprojected-vectors), chosen measurably in local charts. The value depends only on the transformation of the joint generators, since $D(k)$ commutes with each unitary. The uniform bound after integration in $k$ permits dominated convergence in this average.

Use the finite positive measure
$$
                 dk\,d\nu_{k,f}(p)=dk\,\langle f,D(k)\mathcal P(dp) f\rangle .
$$
It is well defined by weak measurability and commutation. By Tonelli and Fatou the lower limit of the Lorentz average of
$$
            \phi((\Lambda p)_0) W((\Lambda p)_{\rm sp})
                  F_R((\Lambda p)_{\rm sp}-k)                         \tag{5}
$$
must vanish almost everywhere for this measure. But for $p\ne0$ and $k$ away from the coordinate planes with $\sqrt{\mu(p)^2+|k|^2}\in I'$, that lower limit is strictly positive. The orbit reaches the point with that spatial coordinate, including the case of a nonzero null orbit. The three infinitesimal boosts at the image have spatial derivatives $(\Lambda p)_0 e_a$ of rank three. Hence on a compact neighborhood in a local product chart the pushforward of the averaged measure dominates a positive multiple of Lebesgue measure in a ball about $k$. The other factors are bounded below by positive constants on a smaller ball. The Fejér kernel concentrates its unit mass there. The excluded planes have zero measure even after weighting, by $D(k)\le I$. This proves (2), in fact the corresponding vanishing on the set of pairs just specified.

## 3. A bounded number of values

Return to $h_j$ of §1. Write $D_h$ for the limit operator associated to these weights on any common extraction. It is a positive contraction. We prove
$$
                              D_h Q=0.                                \tag{6}
$$
For $M=0$ and $u<\alpha$, take $B'=B$, $I'=I$ and the empty cell indicator in (2). Its integral is $h_j$ times the volume of the cells centered in $B$, tending to $|B|>0$ in the normalized measure. This gives (6) at $m_B$.

For the general case, fix $0<\mu_0<m_B/2$. At each spatial point $k$ in $\overline B$ choose $M+1$ disjoint open energy intervals with closures inside
$$
                 \big(\max(u,\sqrt{4\mu_0^2+|k|^2}),\,v\big).
$$
For each interval choose an energy in its interior and hence a mass $b_l>2\mu_0$ at $k$. In a sufficiently small ball about $k$, each $b_l$ still gives energy in the corresponding interval on the closed ball, even for masses in an open neighborhood of $b_l$. Take a finite such cover of $\overline B$. For each ball and each of its intervals use the empty cell indicator of §2. A cell counted by $h_j$ is covered and in at least one of these indicators, since the intervals are disjoint. Therefore, by positivity of the column forms,
$$
                    |B|D_h\le \sum_{\rm balls,\ intervals} D_\chi.   \tag{7}
$$
One may extract simultaneously for these finitely many indicators and a countable sequence of $\mu_0$ increasing to $m_B/2$.

By (2), each operator on the right has conditioned spectral support missing an **open mass neighborhood** of its $b_l$. If its support contained any nonzero point of mass less than $\mu_0$, the [two-copy addition theorem](WILSON_SEPARATED_SPECTRA.md#1-an-addition-rule-with-several-vacua) would put the entire shell of mass $b_l$ into that support. This contradicts the exclusion. Each term therefore annihilates the light projection below $\mu_0$. Apply (7) and then increase $\mu_0$ to obtain (6). No simultaneous choice of one empty interval for all deficient cells is needed.

## 4. From conditional support to a probability

For a fixed $\eta>0$ take an ordered extraction realizing the lower limit on the left of (1). Extract the weighted forms also for $a_j=\mathbf1_{\{h_j<\eta\}}$ and call this operator $D_<$. The elementary comparison $h_j\ge\eta(1-a_j)$ and the positive column pairings give
$$
                D_h\ge\eta(I-D_<),\qquad 0\le D_<\le I .
$$
By (6), $D_<$ acts as the identity on the range of $Q$, so $D_<\ge Q$. Use the bound on the conditioned composite in [the projected word proof (8)](WILSON_INVARIANT_VACUA.md#3-arbitrary-weights-on-transfer-columns):
$$
    \|Q[F]\|^2\le\langle [F],D_<[F]\rangle
          \le \big(\lim\Pr_p(h_j<\eta)\big)^{1/2}
                                            \|h((\theta F)F)\| .
$$
Squaring and taking the supremum proves (1). All further extractions preserve the selected probability limit. Equivalently one can take the successive limits by selecting subsequences of each bounded array on a common countable family at each stage, then diagonally for the fixed tolerances and shifts. Neither $h_j$ nor its threshold event depends on the final auxiliary approximation.

The theorem is a necessary occupation condition for light spectrum, and a sufficient test for its absence. It does not derive the shortage from a Wilson action estimate. In particular (1) allows a gapless component to coexist with columns having many deficient cells when zero energy is degenerate.

