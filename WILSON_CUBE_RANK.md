# A test on cubes with a bounded count in one symmetry class

24 December 2026 AST · Conditional proof for review · [Transfer labels](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_labels.md) · [Diagonal shifts](WILSON_DYADIC_MOMENTUM.md) · [Full rectangular criterion](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) · [Checks](scripts/wilson_cube_rank.py) · [Lean](UnifiedTheory/Audit/WilsonCubeRank.lean)

**Update.** [The normalized kernel argument](WILSON_THERMAL_ORBITS.md) gives a shorter independent proof of the local rank bound. Just the half-clock log drop in (6) and the tested gap suffice by (8) there, with a one-cube test replacing (17). Sections 3–5 below retain the earlier arithmetic proof.

## 1. A pressure and multiplicity criterion

Assume an isotropic, periodic $SU(2)$ Wilson rectangular extraction on all positive physical ratios with ordinary bulk subtraction, compatible meshes, marked transfer comparisons and diagonal readings as in [the dyadic argument](WILSON_DYADIC_MOMENTUM.md#1-what-small-vacuum-pressure-buys). Write
$$
 W(L)=Z(L,L,L,L),\qquad c(L)=L^4p_3(L,L,L),\qquad z(L)=e^{-c(L)}W(L).
$$
Here $Z$ is the partition function with the full infinite-volume bulk removed. The pressure $p_3$ has three finite periods and one infinite period, likewise above bulk. Thus $z$ is the ordinary thermal sum at clock $L$ in Perron units, $W\ge z\ge1$ and $c\ge0$. All these quantities concern the original ordinary transfer.

Fix a group $H$ of spatial signed permutations preserving the cube, of order $h\le48$. Let $D_K(L)$ be $L$ times the liminf excitation energy of the $(K+1)$st state among the simultaneous invariants of

* the three spatial translations, meaning zero momentum,
* all three electric center flips,
* the group $H$.

Count multiplicity **including** the Perron vector at index 1. Thus $D_1$ is a gap and $K$ may be any fixed positive integer. The energies are measured from the ordinary vacuum. Use the compatible refinement limits for all spectra, with further subsequences permitted as usual.

**Theorem A.** For every fixed $K$ there exist absolute constants $b_K>0$ sufficiently small and $C_K<\infty$ sufficiently large with the following implication:
$$
 \boxed{\qquad \limsup_{L\to\infty} c(L)< b_K,\qquad
       D_K(L)\ge C_K\, c(L)\quad\text{for all sufficiently large }L .\qquad}       \tag{1}
$$
These hypotheses suffice for a **uniform positive separation above a finite cluster**, with all spatial shapes of aspect at most four. In detail there are $k<\infty,\ \mu>0$ such that, writing $\eta_j(X)$ for the bulk-subtracted exponents in decreasing order and $a=\min X$,
$$
     \max_{j\le k}a|\eta_j(X)|\le e^{-\mu a},\qquad
             \eta_{k+1}(X)\le-\mu
              \qquad(\max X\le4a,\ a\ \text{sufficiently large}).    \tag{2}
$$
It suffices to impose the energy comparison on rational cube sides. In particular if $c(L)\to0$, it suffices to bound the number of fully cubic-invariant, neutral zero-momentum states in a band $[0,\delta/L)$ on large cubes, for **any** fixed $\delta>0$. There is no prior bound on $W$, no condition on excited energies in nontrivial symmetry classes and no rate of decay required of $c(L)$ in this last version. The statement permits arbitrarily small splittings inside the tested group of $K$ states.

Under the [additional local field hypotheses](WILSON_SCALE_CLOSURE.md#5-the-remaining-wilson-input), (2) excludes positive reconstructed energies accumulating at zero. It allows more than one limiting vacuum. Section 7 gives a separate one-cube criterion for a uniform projected lattice gap. Neither conclusion proves the pressure and multiplicity estimates for Wilson, a unique physical vacuum, or a continuum construction.

## 2. A flat family of boxes

We first prove a local theorem, allowing a sequence of different extractions. Scale the length unit to the tested cube side $L$ on each member of the sequence. Use indices on $L$ and the data implicitly. Suppose $0<\delta\le1,\ D_K(L)\ge\delta$ and put
$$
     \rho(A)=c(L/A)+[\log W(L/A)-\log W(L)]_+ .
$$
**Theorem B.** If
$$
          \rho(A)\longrightarrow0\quad\text{for every fixed }A\ge2,
          \qquad \rho(2)=o(\delta),                                 \tag{3}
$$
then
$$
         \limsup W(L)\le16 h K .
                                                                     \tag{4}
$$
Integer $A\ge2$ suffice. The ordinary thermal weight of **all moving momenta together**, at clocks $L$ and $L/2$ on this cube, tends to zero in Perron units. The same is true for the tested invariant spectrum after its first $K$ levels. In (3) the gap condition can use parameters $\delta$ tending to zero. The only scale requiring an error small relative to that parameter is $A=2$.

First, uniformly on any fixed compact box in positive scaled lengths,
$$
                  \log Z(L x_1,\ldots,L x_4)=\log W(L)+o(1).          \tag{5}
$$
For an upper bound take a sufficiently large fixed $A$ and increase coordinates from the $L/A$ cube. The derivative in a coordinate is bounded above by the limiting vacuum slope in that coordinate, at most the product of the other lengths times $p_3(L/A,L/A,L/A)$ by pressure monotonicity. Thus the cost in the log is at most $C_A c(L/A)$ on $[1/A,A]^4$. For the lower bound use separate convexity. In each coordinate express 1 as a convex combination of $x_j$ and a fixed point on the opposite side of 1. For example on $[2/A,A/2]$ with $A\ge4$ choose $1/A$ or $A$ as appropriate. The coefficient on $x_j$ is bounded below by a positive number depending only on $A$. Iterate in four coordinates. Every other corner just used has the upper bound, and the left side at $(1,1,1,1)$ is exactly $\log W(L)$. This proves (5). The **vacuum** log contribution at fixed scaled lengths is also $o(1)$ by the same pressure monotonicity.

From $A=2$ alone the upper estimate at $(1/2,1,1,1)$ and $c(L)\le16 c(L/2)$ give, for $z_t$ the sum in Perron units at scaled clock $t$ on the tested cube,
$$
            0\le\log(z_{1/2}/z_1)\le 16 \rho(2)=o(\delta),
                     \qquad z_1=z(L).                              \tag{6}
$$
In fact the log increase from the half-side cube to this shape is at most $7 c(L/2)$, and changing normalizations costs $c(L)/2$. Choose $e>0$ with $e=o(\delta)$ and $\rho(2)=o(e)$, for example $e=\delta(\sqrt{\rho(2)/\delta}+1/n)$ on the $n$th member. If $m$ counts the full ordinary spectrum with scaled energy at most $e$, then
$$
         \frac1{z_1}\sum_{E_i>e} e^{-E_i}
           \le\frac{z_{1/2}/z_1-1}{e^{e/2}-1}=o(1),\qquad
                       m=(1+o(1))z_1.                              \tag{7}
$$
The energies $E_i$ in (7) are scaled excitation energies relative to the Perron value. No upper bound on the unnormalized count has yet been used.

## 3. A uniform bound on any one binary split

Let $\nu$ denote the ordinary thermal probability at clock 1 on the tested unit cube, using integer momentum labels $p\in\mathbb Z^3$. For every $\epsilon>0$ there is a fixed even $k$ and $d=k^2$ such that, eventually,
$$
 \begin{split}
     \nu\{p\notin d\mathbb Z^3\}&\le\epsilon,\\
     \nu\{p\in 2^i d\mathbb Z^3\setminus 2^{i+1}d\mathbb Z^3\}
                          &\le\epsilon\qquad(i\ge0).                 \tag{8}
 \end{split}
$$
The inequalities hold simultaneously, with **no summation** of $\epsilon$ over $i$.

Here are details of the geometric inputs to (8). For every fixed $k$, [the diagonal reading](WILSON_DYADIC_MOMENTUM.md#3-one-large-denominator-at-little-cost) on scaled active sides $t=1/k,\ x=k$, spectators $1,1$, places the trace closed by a translation $1/k$ between the ordinary traces at $(1/k,k)$ and $(2/k,k/2)$. By (5) their ratio tends to one. Consequently $p$ in this axis is divisible by $d$ with probability $1-o(1)$ there, since $1-\cos(2\pi p/d)\ge8/d^2$ otherwise. Apply [the ordered marked comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_labels.md#1-continuing-real-levels) with left length $1/2$ and spatial sides 1 and $k$. The marked sum for $d\nmid p$ on the unit cube at clock 1 is at most $e^{o(1)}$ times the same marked sum at spatial length $k$ and clock $1/(2k-1)$. The earlier clock adds $o(W(L))$ even in the ordinary sum in Perron units by (5). The marked increase is no larger. The absolute root estimate for any fixed modulus follows from [determinant factorization](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator) on the extraction with all positive ratios. This proves the first line by a union over the three axes.

For clarity about uniformity in the second line, choose a fixed Fejér order $J\ge4$ and next $k$ even with $d\ge100 J^6$. Apply [the consecutive-shift proof](WILSON_DYADIC_MOMENTUM.md#4-eliminating-all-nonzero-multiples) at every $D=2^{i+1}d$ with this same $J$. The comparable shapes and the auxiliary diagonal estimates with clocks of order $1/j$ and widths of order $j$ for $1\le j\le J$ involve a fixed compact box, independent of $D$. The constants in the variation estimate can be taken absolute when (5) holds with error at most one on that box and its requisite enlargements. Indeed normalize every bulk-subtracted partition by the same $W(L)$. The secants involve only log differences, the earlier-clock comparison is homogeneous, and for the variation of a ratio of shifted to ordinary sums one uses the mean absolute exponent bounded by twice the ordinary top minus its mean exponent. The top on comparable shapes is $o(1)$ and the secants bound the mean. In the one-sided crossing the extra power multiplies the difference between the earlier diagonal upper log and the ordinary log normalizer. Their comparison likewise uses (5), and the loss in $y^{1+\zeta}\ge y-\zeta/e_{\rm Euler}$ for $0\le y\le1$ is absolute. In particular the amplitude $W(L)$ does not occur in these costs.

Thus for each coordinate $p_j$ the variation through order $J$ of $\mathbb E_\nu\cos(2\pi l p_j/D)$ as $l$ runs from 0 to $J$ is at most $C(1+\log J)$. As in [the Fejér bound](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_variation.md#3-fej%C3%A9r-inversion), the probability of $p_j\equiv D/2\bmod D$ is at most $C'(1+\log J)/J$. Choose $J$ large enough for three axes. The continuum limit is first taken for every specified finite arithmetic loop. After that limit the bound is independent of the loop length. The integer lift and common extraction permit all the inequalities at the same cube. This proves (8).


## 4. Counting states without a uniform bound on eigenfunctions

On each fixed cube of the sequence work first at a refining mesh with $n$ clock ticks per scaled unit. Transform the one-tick transfer by its positive Perron vector to a reversible Markov operator $P$ with invariant probability $\pi$. Denote the corresponding quadratic form by
$$
    \mathcal E(f)=\langle f,(1-P)f\rangle_\pi
        =\tfrac12\int |f(x)-f(y)|^2\,\pi(dx)P(x,dy).
$$
For vector or matrix functions add the forms of the components. The point transformations by lattice symmetries on physical states preserve this structure. All functions used below are gauge invariant.

Represent the $m$ states in (7) by orthonormal functions $f_1,\ldots,f_m$ at the mesh, with joint translation and center characters $a_i=(p_i,\chi_i)$. This uses just a finite number of states on each fixed member of the sequence. Use the integer lift of [A182](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/transport.md#2-a-true-integer-lift-on-the-cube) on these states and refine so that these labels are constant. The corresponding scaled energies converge to the listed ones, so $n\mathcal E(f_i)\le 2e$ on fine enough meshes.

Let $A_H$ denote averaging over $H$, and $\Pi$ the spectral projection in the tested invariant sector onto scaled log energies strictly below $\delta/2$. Its rank is at most $K$ on sufficiently fine meshes. On that invariant sector above the projection the form $n(1-P)$ is at least $n(1-e^{-\delta/(2n)})\ge\delta/4$. The modulus $|f_i|$ has zero momentum and is center invariant. It has form no larger than that of $f_i$, and
$\|A_H |f_i|\|_2^2\ge 1/h$ by the identity summand and positivity. Thus
$$
     \|\Pi |f_i|\|_2^2\ge 1/h-8e/\delta\ge1/(2h)
$$
for sufficiently late members of the sequence. Write
$$
            w_{ij}=\left(\int |f_i||f_j|\,d\pi\right)^2,\qquad
                         \alpha=\frac1{4h^2K}.
$$
The Gram matrix of the projected moduli is below that of the full moduli in positive semidefinite order. The trace of its square is therefore at most the trace of the square of the full Gram matrix, by eigenvalue monotonicity. Its rank is at most $K$ and its trace at least $m/(2h)$. Cauchy–Schwarz gives
$$
          0\le w_{ij}\le 1,\qquad \sum_{i,j}w_{ij}\ge\alpha m^2 .   \tag{9}
$$
Pass to a further subsequence for these finitely many overlaps and use the same notation for their limits.

We need two bounds using the map on complex vectors
$$
                  B(v)=\frac{vv^*}{\|v\|},\qquad B(0)=0 .
$$
Its Frobenius norm is $\|v\|$ and its Lipschitz constant is at most $\sqrt2$. In fact for $r=\|v\|,s=\|w\|$ positive and $u=v^*w/(rs)$ the squared distance is $(r-s)^2+2rs(1-|u|^2)$, and $1-|u|^2\le2(1-\Re u)$. At a zero vector the bound follows from the norm identity.

**Multiplicity at a joint character.** Take any $r$ of the functions having the same $a_i$ and assemble them as a column $F$. Then every entry of $B(F)$ has zero momentum and is center invariant. We have
$$
 n\mathcal E(B(F))\le4re,\qquad
     \|A_H B(F)\|_{2,\mathrm{HS}}^2\ge r/h .
$$
For the second bound use $\mathrm{tr}(UV)\ge0$ on pairs of positive semidefinite matrices and keep the identity summand. On the other hand
$$
           r(1/h-16e/\delta)\le\|\Pi B(F)\|_{2,\mathrm{HS}}^2\le K .
$$
The upper bound uses the following Bessel inequality for each unit vector $\psi$ in an orthonormal basis of the projected range:
$$
 \sum_{i,j}|\langle\psi,B_{ij}(F)\rangle|^2
   =\sum_{i,j}\left|\left\langle f_j,
                  \frac{\bar\psi f_i}{\|F\|}\right\rangle\right|^2
       \le\int_{\{\|F\|>0\}}|\psi|^2\,d\pi\le1 .                    \tag{10}
$$
Use zero at a vanishing denominator throughout. Hence eventually
$$
  \#\{i:a_i=a\}\le 2hK,\qquad \#\{i:p_i=p\}\le16hK.                 \tag{11}
$$
This is independent of concentration of the functions on small sets.

**Thermal cost at a difference character.** For any two states use
$$
        b=\frac{f_i\bar f_j}{\sqrt{|f_i|^2+|f_j|^2}}.
$$
This is one off-diagonal entry of $B$ on the two-vector. Since the other off-diagonal entry is its conjugate, the Lipschitz constant for $b$ is at most one. Thus $n\mathcal E(b)\le4e$, while Cauchy–Schwarz gives $\|b\|_2^2\ge w_{ij}/2$ with the mesh overlap. This function has joint character $a_i-a_j$, using additive notation. If the limiting $w_{ij}>0$, the variational bound on the top eigenvalue in this character and the limit of $(1-q/n)^n$ give ordinary thermal weight in that character at least $\exp(-8e/w_{ij})$. The bound also holds in the extracted list, by compactness of bounded energies and the integer lift. All labels and differences here are fixed before taking the mesh limit.

Let $\tau(a)$ be the thermal sum in that character at scaled clock 1 in Perron units. Since $w e^{-8e/w}\ge w-8e$ and $w\le1$, we have
$$
                       w_{ij}\le \tau(a_i-a_j)+8e .                 \tag{12}
$$
At fixed $i$ the map from $j$ to the difference character has fibers of size at most $2hK$. For any one of the events $S$ in (8) it follows that
$$
        \sum_{j:\,p_i-p_j\in S} \tau(a_i-a_j)
                     \le 2hK\,\epsilon z_1 .                        \tag{13}
$$
The estimates on the different $S$ are simultaneous.

## 5. A tree of residue classes

Suppose $m>64hK/\alpha$. Split the indices by $p$ modulo $d$, then refine modulo $2d,4d,\ldots$ in all three coordinates. Stop on any set of size at most $\alpha m/4$. By (11) this gives a finite tree, since distinct integer momenta in a finite list eventually separate. The number of levels need not be uniformly bounded.

Pairs inside the terminal sets contribute at most $\alpha m^2/4$ to (9). Every other unordered pair separates at a unique split. At the root its difference belongs to the first event of (8). At any later split its difference belongs to the single event indexed by the depth of that split, with the first doubling indexed by zero.

At each split choose a largest child, breaking ties once. Charge each unordered pair first separating there to one of its endpoints in a child other than the chosen one. Such a child has at most half the size of the parent. Consequently any one index can incur charges at no more than
$$
                     J_* = 1+\log_2(4/\alpha)
$$
different splits along its path. At each such split (13) bounds its total charge apart from the additive error in (12). The overlap and the event are symmetric in the pair, so we may double the bound to count ordered pairs. We have proved
$$
       \alpha m^2
       \le\frac{\alpha m^2}{4}
              +4hK\epsilon\,z_1 m J_*+8e m^2 .                      \tag{14}
$$
Choose $\epsilon<\alpha/(64hKJ_*)$ in (8). Since $z_1\le2m$ eventually and $e\to0$, this contradicts (14). In particular $m$ and $z_1$ are bounded independently of the member of the sequence.

Apply (8) a second time, now with $\epsilon$ smaller than half the reciprocal of a uniform upper bound on $z_1$. Each nonzero integer momentum belongs to one of those events. A state through energy $e$ would itself contribute at least $e^{-e}/z_1$, so all $m$ states eventually have zero momentum. By (11), $m\le16hK$. In fact one gets the sharper
$$
                        \limsup W(L)\le 8hK .                       \tag{15}
$$
Indeed the bound before (10) gives $r\le hK+o(1)$ in each of the eight remaining characters. Apply (7) and $c(L)=o(1)$. The weight outside this band is now absolutely $o(1)$ by (7), and remains so at the earlier clock by (6). The tested invariant space in the band has dimension at most $K$. This proves Theorem B.


## 6. Choosing a scale

We use [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) in exactly this form: if $B=1+\liminf W$ is finite and $B\limsup c<\epsilon_*$ for an absolute $\epsilon_*>0$, then (2) holds. In logarithmic length set
$$
              f(t)=\log W(e^t),\qquad g(t)=c(e^t).
$$
These are continuous. For the pressure this also follows from the locally bounded separately convex limiting vacuum slope as a function of the spatial sides, obtained by dividing the ordinary log by the clock and sending the clock to infinity. By the upper slope estimate in §2, $f'\le4g$, and by monotonicity of pressure per volume $g(t+s)\le e^{4s}g(t)$ for $s\ge0$.

If $\int^\infty g(t)\,dt$ is finite, $f$ is bounded above. Also $g(t)\to0$, since the integral of $g$ over the preceding unit interval is at least $g(t)(1-e^{-4})/4$. Then K1345 applies.

Otherwise there is an absolute $C$ such that for each fixed integer $N\ge2$ there are arbitrarily large rational sides $L$ with $c(L)>0$ and
$$
              \rho(A)<C\,2^A c(L) \qquad (2\le A\le N) .           \tag{16}
$$
To see this take $a=\log A$. Since $f\ge0$,
$$
 \begin{split}
 \int_{t_0}^T [f(t-a)-f(t)]_+\,dt
  &\le \int_{t_0-a}^{t_0} f(t)\,dt+
            \int_{t_0}^T [f(t)-f(t-a)]_+\,dt\\
  &\le \int_{t_0-a}^{t_0} f(t)\,dt+4a\int_{t_0-a}^T g(t)\,dt .
 \end{split}
$$
The delayed pressure term in $\rho$ costs at most $\int_{t_0-a}^Tg$. Sum from 2 to $N$ with weights $2^{-A}$. Apart from a finite initial constant the integral is bounded by $C_0\int_{t_0}^Tg$ with $C_0=\sum_{A\ge2}2^{-A}(1+4\log A)<\infty$. Therefore at arbitrarily late points the weighted sum is strictly below $C g$ with $C>C_0$. Use continuity to take $L$ rational.

If Theorem A failed, for arbitrarily large integers $N$ there would be examples failing (2) with $\limsup c<1/N$ and $D_K\ge N c$ on all sufficiently large rational cubes. Take $H$ fixed on a subsequence. By K1345 necessarily $1+\liminf W\ge\epsilon_* N$, allowing infinity. Choose (16) so late that $c(L)<2/N$, $D_K(L)\ge N c(L)$ and $W(L)>\epsilon_*N/2$. Put $\delta=\min(1,Nc(L))$. Now (3) holds because every fixed $A$ is eventually included and $\rho(2)/\delta\le 8C/N$. But (15) contradicts the lower bound on $W$. This proves Theorem A.

## 7. A finite list of cube tests

For $K=1$ and $H$ either trivial or the group of all three coordinate reflections there are absolute $A_*<\infty,\ \xi>0$ for which the following single choice of rational $L$ suffices:
$$
     D_1(L)\ge\delta,\quad 0<\delta\le1,\quad
     \rho(2)\le\xi\delta,\quad
               \rho(A)\le\xi\quad (2\le A\le A_*,\ A\in\mathbb Z).  \tag{17}
$$
For $H$ trivial this implies a uniform positive neutral gap on large spatial cubes at sufficiently fine original meshes. For the reflection group it implies a uniform positive gap in the neutral, fully reflection-even sector there for even spatial periods. The constants may depend on the witness scale in physical units.

Indeed Theorem B implies that the center-neutral, $H$-invariant trace **with translations unrestricted**, above the first state and in Perron units, at scaled clock $1/2$ on that spatial cube is as small as required. Otherwise let $A_*\to\infty$ and $\xi\to0$ in counterexamples. The contribution of all moving states and of the tested invariant complement would both tend to zero. Use half the strict tolerance of [N10](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md) or [K93](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/triple.md#6-returning-to-one-projected-thermal-test), respectively. The ample tolerance transfers to the compatible meshes with spatial period twice the clock. The quoted finite tests give the claimed large-cube conclusions. For a conclusion on a whole refinement sequence use the hypotheses on the chosen extraction with its actual liminf, or the same witness with uniform slack on every subextraction. The projections here use the prescribed reflection axes.

For example (17) holds somewhere if $c(L)\to0$ and $D_1$ has any fixed positive lower bound on all sufficiently large rational cubes. For a divergent pressure integral use (16). For a convergent one, $f$ has finite positive variation and is bounded below, so it converges and (3) holds along any sequence of sides tending to infinity. With divergent integral one can also take $D_1\ge C'c$ and $\limsup c<b'$ with suitable absolute constants, by (16).

For the larger group including permutations, (15) and (2) still apply under their respective hypotheses. Neither N10 nor K93 is applied directly to a permutation-projected trace here. In particular all the tests in this note require genuine dynamical estimates. The bounded cluster in (2) and the projected lattice gap in §7 are different conclusions.


## 8. Checks

[The exact finite replay](scripts/wilson_cube_rank.py) checks the two Lipschitz bounds on 10,440 pairs of Gaussian integer vectors, the Bessel calculation on 432 examples including a density ratio $10^{36}$, and 317,552 ordered cross-pair assignments across 36 trees including one with a split at index 19,274. See [the output](data/wilson_cube_rank.json). [The Lean file](UnifiedTheory/Audit/WilsonCubeRank.lean) checks 18 scalar and finite-sum steps, including the normalized column sum and halving estimate. [Axiom audit](scripts/CheckWilsonCubeRank.lean). These are partial checks. They do not verify the extraction, the transfer estimates or either theorem in full.

