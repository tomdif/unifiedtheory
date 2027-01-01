# A coupling of thermal columns to conditional box spectra

26 December 2026 · Proof for review · [Conditional boxes](WILSON_CONDITIONAL_BOXES.md) · [Four-point tail bound](WILSON_MOMENTUM_PARALLELOGRAM.md) · [Earlier form estimate](WILSON_INVARIANT_VACUA.md#3-arbitrary-weights-on-transfer-columns)

## 1. Result

Use bounded local readings on the refining ordinary Wilson cubes, with all the hypotheses and countable extractions of the first link. In the notation of [the cell test](WILSON_OCCUPIED_MOMENTA.md#1-a-spectral-exclusion-test), let $p_j$ be the thermal probability, $s=PD$ the number of ticks on a side, $\lambda_j>0$ the transfer eigenvalue in Perron units, and $m_j$ the simultaneous integer momentum label. Use
$$
   E_{ij}=D\log(\lambda_j/\lambda_i),\qquad
   k_{ij}=(2\pi/P)(m_i-m_j)_{\rm principal},\qquad k_q=2\pi q/P
$$
with principal differences modulo $s$ and $q$ centered modulo $P$. Use normalized Haar measure $dk$ on $\mathbb T^3=[-\pi,\pi)^3$. For a bounded positive-time reading $F$, let $A$ be its insertion in a padded slab of $w$ ticks starting at the reflection plane. Require that $w/D$ stay bounded for each reading, and that free ticks decouple transfer null vectors. One may always translate a reading slightly further into positive time. Padding on the far side cancels.

For a nonnegative continuous $\phi$ compactly supported in $(0,\pi)$ let
$$
     g_{j,F,\phi}(k)=P^3\sum_{i:k_{ij}=k_q}
                   |A_{ij}|^2\lambda_j^{-2w}\phi(E_{ij})
                    \qquad(k\text{ in the cell centered at }k_q).     \tag{1}
$$
The cells have side $2\pi/P$ with wraparound. There is **no spatial differencing** in (1). For any countable list of such profiles, their joint law over $j$ is subsequentially compact in the product of the strong $L^1(dk)$ spaces in the ordered limits. Include any countable list of auxiliary bounded column statistics, for example the fractions of deficient cells.

Write $z$ for a resulting random column record, with profile coordinates $g_{z,F,\phi}$. On a further common extraction there is a probability coupling of $z$ with the invariant field of the limiting box law such that
$$
 \boxed{\displaystyle
      g_{z,F,\phi}(k)
              =\mathbb E\!\left[f_{F,\phi}^\omega(k)\mid z\right],
 \qquad
       f_{F,\phi}^\omega(k)\,dk=\int\phi(E)\,d\nu_F^\omega(E,k).}      \tag{2}
$$
The identity holds in $L^1$ almost surely, simultaneously on the list. The two marginals of the coupling are the given limits. In particular
$$
     g_{z,F,\phi}(k)=0\quad\Longrightarrow\quad
                 f_{F,\phi}^\omega(k)=0                              \tag{3}
$$
for almost every coupled pair and almost every $k$. This applies to the zero set of a **random** profile. Neither concentration on a single spectrum nor independence of the auxiliary statistics is required.

The support of $\phi$ and the full cone put the conditional measures strictly inside the zone. Their spatial densities exist by [the angular continuation result](WILSON_ANGULAR_CONTINUATIONS.md). One can take measurable versions by limits of cell averages on a fixed dyadic grid. Densities with respect to $dk$ here absorb the factor $(2\pi)^3$.

## 2. Compactness in the individual cells

For simplicity scale $|F|\le1$. For fixed $\phi$ the integrals of (1) have uniformly bounded second moments. In fact, without $\phi$ and keeping **all** momenta, the column mass
$$
          b_j=\lambda_j^{-2w}(A^* A)_{jj}
$$
is the normalized slab diagonal of the composite $(\overline{R_0 F})F$. Keeping the diagonal of a reflected trace of that composite gives $\mathbb E_p b_j^2\le1$ whenever two such slabs fit, as detailed in §3. In particular there is uniform integrability of the $L^1$ norms, for the profiles here and also after bounded spatial differences.

First replace $F$ by $G=\prod_{a=1}^3((1-U_a)/2)^7F$ with unit spatial translations. For folded momenta (differences modulo $P$) and delay multiplier $e^{-lE}$, $l$ a fixed nonnegative integer, the [four-point theorem (2)](WILSON_MOMENTUM_PARALLELOGRAM.md#1-the-statement) makes the discrete squared Fourier tails uniformly small in thermal mean. The coefficients have bounded second moments at each fixed mode by the reflected-composite estimate with the delay. The cell characters of each fixed mode converge uniformly to the ordinary characters. Thus with $\mathcal F_N$ the normalized product Fejér convolution on the continuous torus,
$$
       \lim_{N\to\infty}\limsup_{\rm ordered}
              \mathbb E_p\|g_{j,G,\phi}-\mathcal F_N g_{j,G,\phi}\|_1=0.
                                                                         \tag{4}
$$
Indeed first truncate the discrete expansion, then use the contraction and convergence of $\mathcal F_N$ on fixed modes. To pass from delay multipliers to $\phi$, approximate $\phi(-\log y)$ on $0\le y\le2$ by a polynomial, extending by zero at zero. On $y>2$ a fixed polynomial of degree $d$ is bounded by $C 2^{-a} y^{a+d}$ for arbitrary integers $a>0$. Its mean integrated tail thus costs at most $C2^{-a}$ by the bounded reflected pairing at each fixed delay $a+d$ once the period is sufficiently large. Nonprincipal aliases at $E\in\operatorname{supp}\phi$ have at least one component of modulus at least $\pi$. Their mean mass vanishes by [the momentum bound (1)](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes). This proves (4) for the exact cells.

To undo the differences put $W(k)=\prod_a |(1-e^{ik_a})/2|^{14}$. We have $g_{j,G,\phi}(k)=W(k_q)g_{j,F,\phi}(k)$ exactly. The averaged measures $\mathbb E_p[g_{j,F,\phi}(k)]\,dk$ converge weakly to the unconditioned $\phi$ marginal by the reflected transfer limit and the vanishing cell widths. This marginal is absolutely continuous. Thus
$$
    \lim_{\epsilon\downarrow0}\limsup_{\rm ordered}
           \mathbb E_p \int_{\{W\le2\epsilon\}}g_{j,F,\phi}(k)\,dk=0 ,
$$
since the zero planes have zero volume. Multiplication of $g_{j,G,\phi}$ by $1/\max(W,\epsilon)$ therefore recovers $g_{j,F,\phi}$ with arbitrarily small mean $L^1$ error in these limits, using uniform continuity of $W$ at fixed $\epsilon$.

Here and below the iterated small errors have the usual subsequential interpretation. On any diagonal meeting the ordered estimates, the Fejér polynomials have tight laws at fixed $N$ by finite dimensionality and bounded first moments. Equation (4) implies subsequential compactness of the profile laws in $L^1$. For example extract converging laws for countably many approximants with mean errors tending to zero. Their laws are Cauchy in bounded Lipschitz distance by the triangle inequality. Equivalently use the Prokhorov distance, since a coupling with mean error $\epsilon$ gives distance at most $\sqrt\epsilon$. Completeness on a Polish space gives the limiting law and the same approximation proves convergence to it. Continuous multiplication by $1/\max(W,\epsilon)$ and the last estimate give the same conclusion for (1). Apply the argument jointly to finite lists and then to a countable product, with a summable weighted sum of truncated metrics. Auxiliary statistics in compact intervals preserve tightness. This step is why a regularly alternating pattern of holes cannot disappear merely by weak averaging of the momentum cells.

## 3. The probability coupling

For any fixed bounded local cylinder $L$, placed in a slab of $d$ ticks, define the translation-invariant diagonal
$$
                \ell_j(L)=\lambda_j^{-d}A(L)_{jj}.
$$
Free padding and spatial conjugation have no effect. For a reflected square $L=\overline{R_0 C}\,C$ of a positive-side reading this is nonnegative, by multiplication of the facing insertion matrices. For arbitrary $L$ and each fixed positive integer delay $T$, keeping the diagonal gives
$$
  \mathbb E_p |\ell_j(L)|^2
    \le\frac{\operatorname{Tr} A(L)^*K^{TD} A(L)K^{s-2d-TD}}
                   {\operatorname{Tr}K^s}
    \le\|L\|_\infty^2 .                                             \tag{5}
$$
Here $\|L\|_\infty$ may use the common cutoff bound. Place the same $L$ strictly in positive time with common integer padding if needed. The middle expression is its ordinary reflected pairing. Take ordered limits, then send $T$ to infinity. By the weak limit of integer shifts and the reflection property in [the box argument §2](WILSON_CONDITIONAL_BOXES.md#2-the-limiting-probability-law),
$$
           \limsup_{\rm ordered}\mathbb E_p|\ell_j(L)|^2
                              \le\|\Pi L\|_2^2 .                     \tag{6}
$$

Realize the Polish record space as a Borel subset of a compact metric space $X$ by an embedding, for example via bounded distances to a countable dense list. Write $z_j$ for the cutoff record in that space. Extract limits of $\mathbb E_p[a(z_j)\ell_j(L)]$ on countable dense continuous tests and the countable cylinder algebra. The bounds extend to all $a\in C(X)$. By (6) each limiting functional in $L$ factors through $\Pi L$, with norm at most $\|a\|_\infty$, since projected cylinders are dense in $L^2(\mathcal I)$. Thus it has the form
$$
               \mathbb E[(T a)(\omega)\Pi L(\omega)] .               \tag{7}
$$
The map $T$ is linear, $T1=1$, and $0\le T a\le1$ for $0\le a\le1$. For the latter assertion approximate the indicator of an invariant event in $L^2$ by uniformly bounded cylinders translated into the positive time half-space. Their reflections approximate the same indicator. The reflected squares converge to the indicator in $L^2$. On every such square the finite weighted functional is real and between zero and the unweighted functional. Passing through (7) proves the assertion by arbitrary invariant events. This justifies positivity despite the possibility of complex entries of $\ell_j(L)$.

On a countable dense rational algebra of continuous real tests the unital, linear, order and uniform bound statements hold outside one null set. Extend pointwise by continuity and use representation of positive functionals to obtain a probability kernel on $X$ given the invariant field. Integration gives the limiting record law by (7) with $L=1$. It therefore gives full measure to the original record space almost surely. This is the claimed coupling. We may speak of a random $\omega$ carrying the original box law, with the conditional distribution of $z$ given $\omega$ depending only on $\mathcal I$.

## 4. Identifying the profiles

For any $x\in\mathbb Z^3$, consider the integral of $e^{ik\cdot x}g_{j,F,\phi}(k)$. First fold and replace $\phi$ by $e^{-lE}$ for an integer $l\ge1$. Up to the product of cell sinc factors tending to one, the resulting integral is
$$
             \ell_j\big(\overline{R_0 F}\,\tau_{l,x}F\big).           \tag{8}
$$
This follows by inserting the joint transfer and translation eigenbasis at the facing cut. Hence its limit tested against any continuous $a(z_j)$ on $X$ is the coupled expectation of $a(z)$ times the right side of [the conditional transform (1)](WILSON_CONDITIONAL_BOXES.md#1-result-for-bounded-readings) at $(l,x)$.

Use the polynomial approximation in §2, with **zero constant term**, possible by subtracting the value of the approximant at zero at the cost of twice the uniform error. The omitted high-$y$ tails and aliases still have vanishing errors with bounded $a$. The conditional measures have nonnegative energy and bounded mean mass, so the same uniform approximation works there. This proves the claimed weighted limit for the exact profile in (1). On the record side the integral against $e^{ik\cdot x}$ is continuous in the strong $L^1$ topology and uniformly integrable by §2. Joint convergence in the original Polish space therefore gives
$$
 \mathbb E\!\left[a(z)\int e^{ik\cdot x} g_{z,F,\phi}(k)\,dk\right]
   = \mathbb E\!\left[a(z)\int e^{ik\cdot x} f_{F,\phi}^\omega(k)\,dk\right] .
$$
Continuous tests on $X$ determine finite signed measures on its Borel subsets. The characters determine integrable functions. This proves (2) simultaneously on the countable list. Equivalently condition on $(z,k)$ with $k$ independent uniform in the torus. Testing on the measurable zero set of $g_z$ gives (3).

The coupling permits information about column selections, including limits with irregular dependence on the cell, to be used in the invariant components. It does not exhibit a shortage of energies or identify a transfer eigenvector converging to a vacuum.
