# Momentum cells that a light spectrum would have to occupy

26 December 2026 · Conditional proof for review · [Four-point tail estimate](WILSON_MOMENTUM_PARALLELOGRAM.md) · [Finite tests](scripts/wilson_occupied_momenta.py) · [Record](data/wilson_occupied_momenta.json) · [Lean algebra](UnifiedTheory/Audit/WilsonOccupiedMomenta.lean)

## 1. A spectral exclusion test

Consider refining $SU(2)$ Wilson cubes with side $s=PD$ ticks, $D$ ticks per physical unit, $s\in4\mathbb N$. Take the mesh limit at each fixed positive integer $P$ before taking $P\to\infty$. Write $K$ for the transfer divided by its Perron eigenvalue, $\lambda_j>0$ for its eigenvalues, and $m_j\in(\mathbb Z/s)^3$ for the simultaneous translation labels. Use all electric sectors. A **column** $j$ is sampled with probability $p_j=\lambda_j^s/\operatorname{Tr}K^s$. We work with signed physical differences
$$
 E_{ij}=D\log(\lambda_j/\lambda_i),\qquad
 k_{ij}=\frac{2\pi}{P}\,(m_i-m_j)_{\rm principal}\in[-\pi D,\pi D)^3 .
$$
Only positive transfer eigenvalues are used. The momenta on the fundamental physical mesh in $[-\pi,\pi)^3$ are $k_q=2\pi q/P$ for the centered representatives of $(\mathbb Z/P)^3$.

Take $0<u<v<\pi$ and a nonempty spherical annulus
$$
        B=\{k:\alpha<|k|_2<\beta\},\qquad u<\alpha<\beta<v .
$$
Let $N_{jq}$ count the **distinct** values $E_{ij}\in(u,v)$ with $k_{ij}=k_q$. In the case of neutral readings in §2 we may also require $i$ to be in the same electric sector as $j$. Define the deficient fraction at a fixed integer $M\ge0$ by
$$
     d_M(P,D)=\frac{1}{\#\{q:k_q\in B\}}
           \sum_{q:k_q\in B}\sum_j p_j\,\mathbf1_{\{N_{jq}\le M\}}.     \tag{1}
$$

**Theorem, under §2.** Let $H$ be the reconstructed Hamiltonian above the vacuum and $m_B=\sqrt{v^2-\beta^2}$.

* If the ordered upper limit of $d_0$ is positive, then $\mathbf1_{(0,m_B)}(H)=0$.
* Under the additional local vacuum assumptions in §5, if the ordered upper limit of $d_M$ is positive for **any fixed finite $M$**, then $\mathbf1_{(0,m_B/2)}(H)=0$. In this second test one can allow any $0\le\alpha<\beta<v$.

In particular a gapless local vacuum theory under these hypotheses would require arbitrarily many distinct energy differences in almost every cell of each such band in thermal mean. Both the locations of the deficient cells and the sets of columns can change with the cutoff and the box. One need not identify which transfer columns approximate the vacuum. If zero energy is simple these are mass gaps, provided the theory is nontrivial. These are sufficient tests. **We do not have a positive lower bound on (1) on a refining Yang–Mills trajectory.**

## 2. Hypotheses on the extraction

Use the one-reference pressure assumption of [the spatial tail theorem](WILSON_MOMENTUM_PARALLELOGRAM.md), including uniformity for the actual coefficients used. Assume a separable reconstructed space with strongly continuous translations, positive energy, and Lorentz covariance of their joint spectral resolution. We use units in which the light speed is one. Denote the spatial momentum operator by $\mathbf P$. Take a countable total family of positive-time vectors $f$ represented by local readings. It suffices to be total off the vacuum. To specify the convergence needed here put
$$
     G=\prod_{a=1}^3((1-U_a)/2)^7 F,\qquad
     g=\prod_{a=1}^3((1-e^{i\mathbf P_a})/2)^7 f .
$$
Here $U_a$ translates the lattice by $D$ ticks. Additional approximations are allowed, indexed by $n$ tending to infinity **after** the ordered limits. Then $F=F_{n,P,D}$. Statements of convergence with $n$ mean the limit as $n\to\infty$ of ordered upper limits of the errors. Use a common padded slab for the insertions under comparison. Put $A=A(G)$ and, for nonnegative integers $l$,
$$
 \|A\|_l^2=\sum_{ij}p_j |A_{ij}|^2\lambda_j^{-2w}e^{-l E_{ij}},
 \quad B_x=A^* K^{lD} T_x A T_x^*,\quad d=2w+lD,\quad
 r_j(l,x)=\lambda_j^{-d}(B_x)_{jj},                                  \tag{2}
$$
with $w$ in ticks and $T_x$ translation by $Dx$ ticks. The integer clocks and shifts below are fixed in the limits. Assume the following.

1. For each $l,x$ the thermal mean of $r_j(l,x)$ converges to $c_l(x)=\langle g,e^{-lH+i\mathbf P\cdot x}g\rangle$. In particular the norms in (2) stay bounded at each $l$.
2. The reflected product of the pair clusters in time. More precisely, for each $l,x$, as the integer $T\to\infty$ the upper limit in $n,P,D$ of
   $$
           \frac{\operatorname{Tr}(B_x^* K^{TD} B_x K^{s-2d-TD})}
                       {\operatorname{Tr}K^s}
   $$
   is at most $|c_l(x)|^2$. This holds, for instance, from convergence of these separated products and vacuum clustering. No decay rate is needed.
3. For every fixed $l$ and tolerance $\epsilon>0$ there is a family of bounded local $F'$ at the same cutoffs, in a fixed physical box, with a common finite sup bound and corresponding $A'$ for the differenced reading, such that $\|A-A'\|_l$ has upper limit at most $\epsilon$. The sup bound may depend on $\epsilon,l,f$. The case of uniformly bounded local $F$ needs no approximation. This is a reflected approximation, allowing arbitrarily large ordinary variances.

[The adjacent-level argument](WILSON_ADJACENT_READINGS.md) gives one set of sufficient inputs for these field hypotheses, including how to handle convergence available only at generic positions.

Use the same basis throughout. If the actual $A$ preserve electric sectors we can restrict (1) as stated. Gauge invariant words made of contractible local loops have this property, since each center sheet can be moved clear of their support by gauge transformations on the periodic box. One may also use the unrestricted test throughout.

## 3. Convergence in the individual cells

Partition the momentum torus into cells of side $2\pi/P$ centered on $k_q$, with wraparound and normalized Haar measure $dk/(2\pi)^3$. Denote expectation in this measure by an integral. For $k$ in the cell of $q$ put
$$
 g_{j,l}^{\rm fold}(k)=P^3
 \sum_{i:\,m_i-m_j=q\bmod P}|A_{ij}|^2\lambda_j^{-2w}e^{-lE_{ij}}.
$$
The functions have nonnegative values and integral $r_j(l,0)$. We claim there is an integrable deterministic density $g_l$ with
$$
       \mathbb E_p\|g_{j,l}^{\rm fold}-g_l\|_{L^1}\longrightarrow0,
                  \qquad \int e^{ik\cdot x}g_l(k)\,dk_{\rm Haar}=c_l(x).
                                                                        \tag{3}
$$

First keep the diagonal in the four-copy trace in hypothesis 2. This gives the upper bound on $\mathbb E_p|r_j(l,x)|^2$ by that trace for **each** fixed $T$, by summing the nonnegative spectral terms also for non-Hermitian $B_x$. Hypothesis 1 and then $T\to\infty$ give convergence to $c_l(x)$ in thermal mean square. This argument is the complex version of [thermal conditioning](WILSON_THERMAL_COLUMNS.md#5-conditioning-on-a-positive-fraction-of-thermal-states).

For uniformly bounded readings the [spatial tail bound (2)](WILSON_MOMENTUM_PARALLELOGRAM.md#1-the-statement) applies. Cell functions constant with values $e^{-ik_q\cdot x}$ form the discrete orthonormal basis for mesh functions. At each fixed $x$ they converge uniformly to the corresponding character. The discrete coefficients of $g_{j,l}^{\rm fold}$ are $r_j(l,x)$. Parseval, tightness of their squared tail and convergence on every finite set prove (3), even in mean square.

For the general case, the two cell functions of $A,A'$ at the same cutoff satisfy
$$
 \mathbb E_p\|g_{j,l}^{\rm fold}(A)-g_{j,l}^{\rm fold}(A')\|_1
       \le\|A-A'\|_l(\|A\|_l+\|A'\|_l).                              \tag{4}
$$
This follows from the difference of squared moduli and weighted Cauchy-Schwarz. By the tail theorem for $A'$, its profiles are uniformly approximable in thermal mean $L^2$ by fixed finite frequency truncations with random coefficients. This assertion needs no clustering for $A'$. For clarity, convolve the cell functions on the **continuous** momentum torus with the product of three Fejér kernels of order $R$. These convolutions are contractions in $L^1$ and $L^2$. On any fixed finite frequency truncation of the discrete Fourier series they approach the identity in thermal mean $L^2$, first taking the mesh and volume limits and then $R\to\infty$, by the bounded second moments and the uniform convergence of the cell characters. The tail estimate gives the same approximation for the full bounded profiles. Apply (4) before and after convolution and then let $\epsilon$ tend to zero. Thus
$$
      \lim_{R\to\infty}\limsup_{n,P,D}
        \mathbb E_p\|g_{j,l}^{\rm fold}-\mathcal F_R g_{j,l}^{\rm fold}\|_1=0 .
$$
For fixed $R$ the convolved functions converge in thermal mean $L^1$ to the Fejér polynomial of the $c_l(x)$. Indeed integration over the cell contributes only a product of sinc factors tending to one for each fixed frequency. The deterministic polynomials are Cauchy in $L^1$ by the displayed approximation. This proves (3).

Let $\phi$ be continuous with compact support in $0<E<v<\pi$. Replace $e^{-lE}$ by $\phi(E)$ in the cell functions, now retaining only the **unfolded** condition $k_{ij}=k_q$. Then
$$
 \boxed{\displaystyle
 \mathbb E_p\|g_{j,\phi}^{\rm exact}-g_\phi\|_1\longrightarrow0,}          \tag{5}
$$
where $g_\phi$ is the density of the continuum joint spectral measure of $g$, weighted by $\phi(E)$ and projected onto spatial momentum.

Here are two details concerning (5).

* In folded profiles first approximate $\phi(-\log z)$, extended by zero at $z=0$, by a polynomial in $z$ on $[0,2]$. The total mean error there is bounded by the uniform error times $\|A\|_0^2$. For $z=e^{-E}>2$ a polynomial of degree $b$ is bounded by $C z^b$, and its integrated contribution is at most $C2^{-a}\|A\|_{a+b}^2$ for every positive integer $a$. In the limits the latter norm squared is at most $\|g\|^2$ for every fixed $a+b$ by positive energy. This controls the entire negative-energy tail. By (3) the resulting deterministic polynomial densities are Cauchy in $L^1$, and their Fourier coefficients identify the folded continuum measure by the spectral theorem. Positive energy and Lorentz covariance imply joint support in the forward cone, since any spacelike point could be boosted to negative energy. Thus for this $\phi$ the continuum support lies strictly inside the fundamental spatial zone.
* A nonprincipal alias at finite cutoff has at least one momentum component of modulus $\ge\pi$. For a bounded $F'$ the [momentum upper bound (1)](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes) makes the thermal mass of these aliases with $E\le v$ tend to zero. For complex marks use the estimate on real and imaginary parts and the squared triangle bound. For $F$ use (4) at $l=0$ with the discarded indicator and $|\phi|$ inserted, costing an additional factor $\|\phi\|_\infty$. Taking $\epsilon\to0$ proves (5).

## 4. Lorentz covariance makes the occupation positive almost everywhere

Here is the positive-measure step. Let $\mathcal E$ be the joint spectral projection of the reconstructed translations and $\Sigma$ its support. Write the invariant mass of $p=(p_0,\mathbf p)$ in the forward cone as $\mu(p)=\sqrt{p_0^2-|\mathbf p|^2}$. Suppose $\Sigma$ has a nonzero point of mass $\mu$ and that a spatial patch $B'$ satisfies
$$
       \sqrt{\mu^2+|k|^2}\in I\subset(0,\pi) \qquad(k\in B')             \tag{6}
$$
for an open interval $I$. Then for any positive Lebesgue measure subset $A_0\subset B'$ there is a nonzero projection onto $E\in I,\ k\in A_0$.

To see this, first restrict $A_0$ to a positive measure part with a uniform margin in (6). The margin persists on a neighborhood of the chosen nonzero spectral point, avoiding the origin. Take a nonzero vector with spectral measure supported there. For each $p$ there the map from the connected Lorentz group to the spatial part of $\Lambda p$ covers the massive shell in spatial coordinates, or all nonzero spatial momenta in the null case. Its differential has rank three. Indeed at the image point the three infinitesimal boosts have spatial derivatives $p'_0 e_i$ with $p'_0>0$. By local coordinates the inverse image of the restricted positive-measure set has positive Haar measure. Integrating the positive spectral mass over boosts gives a positive result by Tonelli, and covariance gives the claimed nonzero projection. A strictly positive integrable weight on the group can be used throughout.

Take a continuous $\phi$ positive on $I$, vanishing off its closure inside $(0,\pi)$. The densities $g_\phi$ of (5) for the countable family in §2 have **positive sum almost everywhere on $B'$**. Otherwise the preceding projection on a set of positive measure would kill every $g$, contrary to totality of the original $f$'s. Indeed the spatial difference factor is nonzero except on the coordinate planes modulo $2\pi$, a null set which can be removed first. Positivity here means the union of the positive sets, so no summability of the family is required.

Let $B'$ have boundary of measure zero and positive volume. Except on a set of arbitrarily small volume in $B'$, finitely many of the densities have sum at least a fixed $\eta>0$, by countability. If a cell in column $j$ has no transition in $I$, all its corresponding finite profiles are zero there, since $\phi$ vanishes also at the endpoints. Thus the expected volume of such cells inside that good set is at most $1/\eta$ times the sum of their errors in (5). The volume of the cells straddling the boundary tends to zero for the bounded patches used here. Let the approximation parameters tend to their limits, then let the exceptional volume decrease to zero. This proves zero limiting mean fraction of missing cells. The holes in (1) are independent of the reading and the auxiliary approximation parameter, which is essential for the order of this argument.

If $\mathbf1_{(0,m_B)}(H)\ne0$, there is a nonzero spectral point with $0<p_0<m_B$. It has $\mu\le p_0<m_B$. Then (6) holds throughout $B$ for $I=(u,v)$, since $u<\alpha$ and $\mu^2+\beta^2<v^2$. This proves the first assertion of §1.

## 5. Many distinct values in each cell

Assume additionally a translation invariant unit vacuum $\Omega$, unique up to phase, and a dense set of vectors $A\Omega$ generated by bounded local operators closed under finite linear combinations and adjoints, with translation covariance and spacelike commutativity. These are assumptions on the continuum theory. We give the spectral argument for completeness.

**Addition of spectra.** Under these hypotheses $\Sigma+\Sigma\subset\Sigma$. First, a spatially translation invariant vector orthogonal to $\Omega$ would have spectral support on $(E,0)$, $E>0$. Distinct boosts of this ray in one direction are disjoint away from zero. Strong continuity rules out orthogonality of the vector to every nontrivial boost of itself. Thus spatial Cesàro averaging gives the vacuum projection by the mean ergodic theorem.

For bounded local $A,B$ let $\psi_y=A\,\alpha_y(B)\Omega$ with $y$ purely spatial and $\alpha$ translation of operators. At fixed spacetime $x$ and sufficiently large $|y|$, locality gives
$$
 \langle\psi_y,U(x)\psi_y\rangle
   =\langle\Omega,A^*\alpha_x(A)\,\alpha_y(B^*\alpha_x(B))\Omega\rangle.
$$
The spatial average over expanding cubes tends to the product of the two individual vacuum matrix coefficients. The bounds are uniform in $x,y$ by the operator norms. Integrate against the Fourier transform of any smooth compactly supported function off $\Sigma$. The left integral is zero, so by dominated convergence the convolution of the two individual spectral measures is supported on $\Sigma$. For any two points of $\Sigma$, find local vectors charging arbitrary neighborhoods of them by density. The convolution charges the corresponding sum neighborhood. Closedness implies addition.

Suppose now $\mathbf1_{(0,m_B/2)}(H)\ne0$. Take a nonzero joint point of mass $\mu<m_B/2$. Lorentz covariance and addition show that $\Sigma$ contains every future timelike shell of mass $M'>2\mu$. In its rest frame use the two opposite momenta with energies $M'/2$ and spatial magnitude $\sqrt{(M'/2)^2-\mu^2}$. This works also for $\mu=0$.

For any point $k$ in the closure of $B$, the interval
$$
      \big(\max(u,\sqrt{4\mu^2+|k|^2}),v\big)
$$
is nonempty. Choose $M+1$ distinct energies in it, surround them by disjoint open intervals with closures inside $(u,v)$, and take the corresponding $M+1$ invariant masses. Condition (6) holds separately for all these choices on a small ball about $k$. Cover the compact closure by finitely many such balls. For each ball the argument of §4 shows that, in thermal mean, all but a vanishing fraction of its mesh cells in $B$ have a transition in **each** of its $M+1$ intervals. Use a finite union bound. These transitions have distinct energies, proving the second assertion.

## 6. Scope

The criterion allows missing cells to be scattered or correlated with the initial state. For example, for $I=(1,2)$ and $5/4<|k|_2<3/2$, positive limiting mean deficiency at $M=0$ would exclude $0<E<\sqrt7/2$. A bounded multiplicity on a set of positive limiting fraction would exclude $0<E<\sqrt7/4$ with the additional hypotheses of §5. These values are in the chosen physical units. No such deficiency is inferred from the fixed-coupling estimates, from the upper momentum cone alone or from finite simulation. To use a different fundamental momentum range one can formulate the same argument with a different fixed physical sampling unit on compatible meshes.

The [checks](scripts/wilson_occupied_momenta.py) test the weighted approximation, the effect of missing cells, and the multiple-interval count. The [Lean deductions](UnifiedTheory/Audit/WilsonOccupiedMomenta.lean) cover finite comparisons. The field and spectral hypotheses, the thermal limits and the required deficiency remain separate questions.

