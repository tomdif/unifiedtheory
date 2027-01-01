# A Wilson lattice gap from one and two marked links

23 December 2026 · Analytic proof and computer-assisted inequalities for review · [Verifier](scripts/wilson_marked_pairs.py) · [Integer walk recurrence](scripts/wilson_visit_bound.cpp) · [Cut coefficients](data/wilson_marked_cut_weights.json) · [Record](data/wilson_marked_pairs.json)

**Result for review.** On all spatial rectangles of sides at least five the [lattice gap bound in §5](#5-from-operator-bounds-to-the-transfer-gap) is $0.16856961$ through $b=0.821$ and $0.02232607$ through $b=0.82165$. The continuum gap remains open.

## 1. What changed

This argument replaces **both** the trace and operator inputs of [the conditional continuation](WILSON_VISIT_BOUND.md) on the ordinary periodic, isotropic four-dimensional $SU(2)$ Wilson lattice. Each plaquette contributes $\exp(b\operatorname{Tr}U_p/2)$. Work in all electric sectors. Write $\lambda_0$ for the simple largest time-transfer eigenvalue, $U(t;\mathbf M)=\sum_{j>0}(\lambda_j/\lambda_0)^t$ and $U_b=U(4;5,5,5)$.

The proof uses the [Haar strand and character calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md), [local Gram comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/sharp/local.md), [four-link inequality](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/square.md), [gauge cuts](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/cuts.md), [reflection bound](WILSON_STRONG_EXTENSION.md#1-a-lower-bound-from-a-spatial-reflection) and the integer-period comparison cited below. The local duals and tree shapes come from [Gemini's Wave 11 witnesses](mass_gap_swarm_20261221/route_c_crossover/wilson_b0820_witnesses.json). Their inequalities are checked again. No saved sector norm or path determinant, floating-point inverse, phase unwrapping, or list of special eight- and twelve-step allocations is assumed. The analytic arguments need mathematical review. The code verifies the finite inequalities. There is no claim of a formalization of the full Yang–Mills transfer.

## 2. A fixed positive comparison at the endpoint

Set $B=0.820$, $x=c_1(b)$, $u=c_1(B)$, $Q=1.12980$, $L(x)=1+1500x^6+246000x^{12}$. We use $V=1.09551078\le L(u)$. Take the usual normalization with coefficient one for the constant convolution feature. The [two-square reflection and normalization](WILSON_SWARM_SECTORS.md#2-interpreting-the-path-input) give $\lambda_0\ge L(x)$. In each sector let $D_f$ denote the compression to mean-zero gauge-invariant functions under the spatial magnetic law, multiplied by $L(u)/\lambda_0$. The compression removes the constant feature and interlacing bounds the excited eigenvalues.

Use **one fixed positive path majorant** with its individual loops given by [§§2–4 of the visit argument](WILSON_VISIT_BOUND.md#2-positive-loop-weights). Through length 12 use the exact visit and private-edge classes, including $Qu^4$ on a square. At lengths 13 through 180 take the weight
$$
       u^n[(P-d_n)\rho^M+d_n],\qquad \rho=17/25,
$$
with the same $d_n$ and $P$ as there. Beyond 180 use $4u^n\rho^{n-125}$. In forming the exponential keep the actual walks, their edge supports and windings, even in the tail. Remove the empty collection and deduct $4u^6$ from each **single** elementary square. The resulting masses are nonnegative. Uniform domination follows from monotonicity of $x^N/L(x)$ for $N\ge4$ and $x^4(Q-4x^2)/L(x)$ on $[0,u]$. The grouping by link support uses the original strand degrees. Marked walks retain their labels under the Haar pairing bound.

For this fixed majorant in one sector let $X$ denote its total mass, $Y_i$ the mass touching link $i$, and $W_{ij}$ the mass touching both links. Below $y$ is an upper bound on every $Y_i$ in the class with $r$ odd axes. Use the exact quantities
$$
       d_{ij}=1-W_{ij}/y,\qquad \delta_i=1-Y_i/y.
$$
We only need intervals for these numbers. The artificial upper bounds in a numerical computation do not define a new support distribution.

## 3. Computing the marked sums

Use convolution in $(\mathbb Z/2)^3$ for all products here. First work before centering. Let $Z$ be the exponential of the log activities, $S_i$ the sum of single-loop activities touching $i$ and $S_{ij}$ those touching both. Counting each possible choice of a distinguished loop, or two ordered distinct distinguished loops, gives the positive upper estimates
$$
             Y_i\le Z*S_i,\qquad W_{ij}\le Z*(S_{ij}+S_i*S_j).       \tag{1}
$$
For lower bounds on $W_{ij}$ retain just collections with **all** loops of length at most 12. With corresponding log mass $L_s$ and restricted sums $S^s$, inclusion-exclusion gives
$$
 e^{L_s}-e^{L_s-S_i^s}-e^{L_s-S_j^s}
                +e^{L_s-S_i^s-S_j^s+S_{ij}^s}.
$$
Here the exponentials are group exponentials evaluated by the eight sign characters. After these bounds are obtained, subtract $16u^6$ for each marked link and $4u^6$ for each distinct cofacial pair in the neutral sector only. For the neutral and triple-odd sectors also bound $Y_i$ by the degree sum divided by 375, by transitivity, with the same centering adjustment. In each tail term the total degree bound of [§4](WILSON_VISIT_BOUND.md#4-degree-trace-and-the-centered-compression) divided by 375 suffices for a single specified link or a pair, since we may discard the flux restriction in this tail.

### Short loops and the marking convention

For an occurrence of the first link fix its direction to be $+e_1$ by reversing the cycle when needed. Its location is the positive edge from the origin. Marking cancels the $2n$ divisor in the loop sum, including powers with symmetry, when counting occurrences. For support indicators on a word with $k_i$ uses of the root link, divide by $k_i$. For a second specified link $j$ retain the indicator it occurs. This gives exact $S_i^s,S_{ij}^s$. In the canonical enumeration the unused axes give multiplicities **1, 4, 8** for words using one, two or three axes after the root is fixed. Split these between the two transverse permutations, dividing by two even when they have the same image. All short weights have integral multiplicities after scaling by 12. The possible root multiplicities are at most three, since successive visits require at least four steps. Average over sign reflections fixing the unoriented root, which preserve each parity. Then the transverse exchange can permute fluxes. There are 44 classes of second links under the full stabilizer.

### Long loops with two specified arcs

For upper bounds count occurrences with multiplicity. A second mark now multiplies the rooted contribution by $k_j$. On the $10^3$ lift, orient the second link in both ways. If the prescribed total parity is $f$, sum over the eight intermediate offsets $5g$. The first piece goes from the fixed arc to the second arc translated by $5g$. The second goes from there to the fixed arc translated by $5f$. Their lengths $k,n-k$ are strictly positive in the directed arc chain. After translation, signed permutation and reduction modulo ten, either transition count is obtained from the table with target arc ending at zero in direction $+e_1$. Offsets in the second piece combine by XOR.

Use the [affine visit recursion](WILSON_VISIT_BOUND.md#3-counting-with-a-set-of-visited-vertices) with the projected endpoints of both marked arcs initially seen. An arc distance $k\ge2$ gives $k-2$ interior arrivals before the two forced endpoints, with the closing probability included. For distance one use the ordinary one-step transition probability. Let $h$ count common endpoints of the distinct marked links, zero or one. Multiply the two penalized probabilities by
$$
                  \rho^{h-1_{k=1}-1_{n-k=1}}.                       \tag{2}
$$
Indeed the endpoint occurrences number $4-1_{k=1}-1_{n-k=1}$, but the distinct endpoints number $4-h$. Any repeated interior sites across the two pieces can only increase the true repeat count. Thus the product is an upper bound. The one-step correction is needed when the marks are consecutive. For the constant part $d_n$ of the weight use unpenalized counts. Multiply the penalized probabilities by $5^n$ for the count before applying the loop weight.

The products over arc lengths are integer polynomial convolutions, with scale $17\cdot10^{15}$ per penalized piece. A one-step coefficient receives numerator 25 instead of 17 to implement (2). For each of the 44 positions and eight windings the verifier compares the unpenalized product to an independent enumeration of $k_i k_j$ on all lengths 4 through 12. It checks domination with the repeat penalty and equality through length seven, where vertex repeats are impossible. The checks detected a double counting of straight winding words in a preliminary version of the short support enumeration. The 1, 4, 8 rule above incorporates the correction.

## 4. A sector comparison using continuity of each walk at its endpoints

Write $E_i$ for the magnetic conditional expectation on link $i$, $P_i=I-E_i$, $H=\sum P_i$ and $A_{ij}$ for the orthogonal projection onto the two ranges' intersection. The [local tests and tree argument](WILSON_ISOTROPIC_BOUND.md#2-averaging-trees-around-a-fixed-link) use
$$
 C=0.2008,\quad \mu=0.723,\quad \alpha=0.535,\quad\gamma=0.630 .
$$
The pair correlation is at most $C$. Each elementary face satisfies $H_p^2\ge\mu H_p+\alpha\sum_{i\ne j\in p}A_{ij}$ with ordered pairs, $H_p=\sum_{i\in p}P_i$. For completeness the replay covers 61 intervals of tilted lengths in the pair Gram test, 3060 ordered-by-size boxes of four exterior lengths and 20 rational separating witnesses for the local inequality. The heat cut packet has credit $0.738057$, so $H^2\ge(4\mu-3+0.738057)H\ge\gamma H$ on gauge invariants. Its kernel is the constants by positivity of the finite-volume density. All estimates below are on the centered space.

For $F=Hg$ the feature bound and Cauchy give
$$
   \langle F,D_f F\rangle\le\sum_k w(k)\left\|\sum_{i\in S(k)}P_i g\right\|^2 .
$$
Indeed $P_i$ annihilates each feature outside its support $S(k)$ and $w(k)$ bounds the scaled centered feature mass at those degrees. Subtract the right side from $y\|F\|^2$ and divide by $y$. The result is
$$
       \sum_i\delta_i\|P_i g\|^2+
       \sum_{i\ne j}d_{ij}\operatorname{Re}\langle P_i g,P_jg\rangle.       \tag{3}
$$
For noncofacial links the inner product is $\|A_{ij}g\|^2$. For cofacial links the pair angle bound on the complement of the common range yields, for **either sign** of $z$,
$$
 z\operatorname{Re}\langle P_i g,P_jg\rangle
 \ge (z+C|z|)\|A_{ij}g\|^2-\frac{C|z|}2(\|P_i g\|^2+\|P_jg\|^2).       \tag{4}
$$
To see this, write both vectors as the common projection plus the residuals. The residual inner product in absolute value is bounded by $C$ times the product of their norms. The pair of complementary projections has the same nontrivial angles as the two conditional expectations, by the two-projection decomposition.

By translations and independent sign reversals of the axes, a face in any fixed sector has a common value $c$ for its four corners. Its two opposite coefficients may differ. Denote the opposite coefficient relevant to a given link by $o$. When $r=0,3$ these two values coincide by permutation symmetry. Choose a **single number per face**
$$
 a=\min(c,o)\quad(r=0,3),\qquad
 a=\min(c,t_r)\quad(r=1,2),\qquad t_1=0.894,\quad t_2=0.886 .
$$
Use the local face inequality on weight $a$ and (4) on the remaining weight. The available joint coefficient for a pair of value $d$ is at least
$$
            \alpha a+(d-a)+C|d-a|.                                    \tag{5}
$$
The diagonal cost for one link from its two faces in a fixed transverse direction is
$$
            p(c,o)=2[(1-\mu)a+C(2(c-a)+|o-a|)].                        \tag{6}
$$

### The diagonal slack pays for a restriction on the two corner values

For link $i$ denote its two transverse corner coefficients by $c_1,c_2$ and the coefficient for a straight neighbor by $d_s$. Every support touching $i$ continues along a distinct occupied link at **each** endpoint. Each endpoint has one straight partner and two partners in each transverse direction. Consequently
$$
     2Y_i\le 2y(1-d_s)+4y(1-c_1)+4y(1-c_2).
$$
In particular $c_1+c_2\le2-\underline d_s/2+\delta_i/2$ for a lower bound $\underline d_s$. For fixed $o$, (6) is Lipschitz in $c$ with constant at most $2\max(1-\mu+C,2C)<2$ by its two affine regimes and the absolute value. Thus when bounding the **sum of diagonal costs less $\delta_i$**, impose
$$
                     c_1+c_2\le 2-\underline d_s/2.                    \tag{7}
$$
Indeed any necessary decrease of the sum is at most $\delta_i/2$, so the loss fits the slack. The lower endpoints still fit (7), as checked. For $r=0,3$ decrease the equal corner values together. This replacement concerns only diagonal costs. Coefficients (5) use the whole original rectangle of possible values.

The verifier obtains a uniform upper bound $K$ on this corrected diagonal cost. It maximizes (6) over the interval for $o$ at endpoints and the possible break $o=c$ when $a=\min(c,o)$. In the other case the dependence on $o$ is convex. As a function of $c$ the resulting maximum is convex on each interval split at the two opposite endpoints and $t_r$, being a maximum of affine functions there. For the sum with (7), the vertices of the resulting clipped rectangles suffice. They use those breaks, interval endpoints, their complements relative to the right side of (7), and half that right side for equal corners. The minima in (5) use the faces of the original rectangle split along $o=c$ or $c=t_r$ and $o=\min(c,t_r)$. All evaluations use rational numbers.

### Paying the tree cuts and shifting the comparison

For every tree packet the [gauge cut proof](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/cuts.md) gives $\sum_{j\in J}w_j\|A_{ij}g\|^2\ge\lambda\|P_i g\|^2$ on the boundary other than the root. The verifier checks connectivity, the induced tree property and positive rational pivots of the matrix with diagonal $(1-\lambda/w_j)(1-C_{ij}^2)$ and off-diagonals $-C_{jk}-C_{ij}C_{ik}$, where $C_{ij}$ is $C$ for cofacial links and zero otherwise. Rescale an individual tree by multiplying both $\lambda$ and the $w_j$ by the same nonnegative rational. Average over the stabilizer of the root and sum. The [integer coefficients](data/wilson_marked_cut_weights.json) in millionths rescale 43 possible trees. The coefficient charged to each orbit equals the sum of its boundary weights divided by the orbit size. The checks compare these charges against the minima in (5) and the lower bounds for all noncofacial pairs, uniformly in the fluxes of the same type. An optimization supplied candidates only.

Let $\Lambda$ be the resulting credit and $J=K-\Lambda$. Equation (3) is bounded below by $-J\langle g,Hg\rangle$. For a second comparison subtract the feature bound from $y(1-s)\|F\|^2$ where $s=\min\underline d_{ij}$ over distinct pairs. The diagonal coefficient is now $\delta_i-s$, the face common weight $a-s\ge0$, and the residual pair differences are unchanged. The verifier checks that the minimum in (5) is at least $\alpha s$ for each kind of cofacial pair. The remaining joint coefficients are therefore nonnegative even after the shift, and we discard them. The resulting cost without cut credit is $J_1=K-(3-4\mu)s$. Since $H$ is invertible here,
$$
      D_f\preceq y(I+JH^{-1}),\qquad
      D_f\preceq y((1-s)I+J_1H^{-1}).                                  \tag{8}
$$

The resulting bounds, with $v=y(1+J/\gamma)$, are as follows. Decimal bounds on $K$ and $\Lambda$ here are for display. The tangent calculations retain the full rational fractions.

| $r$ | $10^8 y$ up | $K$ up | $\Lambda$ down | $s$ | $10^8v$ up |
|---:|---:|---:|---:|---:|---:|
| 0 | 7438497 | 0.959707 | 0.551011 | 0.68869391 | 12264018 |
| 1 | 4341823 | 1.105398 | 0.543258 | 0.63654034 | 8215959 |
| 2 | 3112568 | 1.127892 | 0.518101 | 0.65200171 | 6125286 |
| 3 | 2220546 | 1.063827 | 0.477647 | 0.57384325 | 4286636 |

## 5. From operator bounds to the transfer gap

Apply [the inverse-eigenvalue tangent calculation](WILSON_820_REPLAY.md#2-work-on-the-inverse-eigenvalue-axis) directly to (8). In each row it checks the affine envelope by exact arithmetic at all breakpoints. With $w(h)=(1-h/4)_+^2$ it gives
$$
    \operatorname{Tr}D_f^4\le v^3\operatorname{Tr}(D_f[c_0+c_1w(H)]).
$$
The $c_0,c_1$ here are rational supporting-line coefficients. At support size $m\ge4$ one has $w(h)\le ((1-\gamma/4)/(1-\gamma/m))^2(1-h/m)^2$ on $[\gamma,\infty)$. Use the [support comparison](WILSON_MK_STRONG.md#5-an-improved-support-bound). The separate verifier repeats its 30,375 staple choices, 15 partial staple bounds and support count through 375. It also rechecks the 4096 one-link mode cells, the straight five-cycle geometry and its [two successive projections](WILSON_SWARM_SECTORS.md#4-revised-feature-estimates). These give the common multiplier $R_*=0.53773$ except for elementary fundamental squares. Higher representations on four or five links are covered by $0.369$. A support with four or five links and no degree-one vertex is a single cycle, so its representations are constant along it.

Only the 375 elementary fundamental squares need a separate allocation. The [plaquette character comparison](WILSON_ENTROPY_EXTENSION.md#2-a-smaller-bound-for-the-plaquette-second-moment) gives $Q=1.12980$ uniformly. Each such feature in Haar normalization is $\chi_1(U_p)$. With $Q_c=Q-4u^2$ the centered mass set aside for them is $375u^4Q_c$ in the neutral sector. For its residual the [two-link bound](WILSON_VISIT_BOUND.md#5-a-self-consistent-field-estimate) gives $D_2\le0.05985671$ throughout the interval in the endpoint allocation. The fields are bounded by $3B$, with the common saving from their actual lengths taken before passing to the endpoint. The diagonal one-link cost throughout $[0,B]$ is at most $0.673Q_c$ after the same scaling, since each link has exactly one occupied opposite and $0.630+0.043=0.673$. Centering preserves this bound by subtracting the same squared mean from numerator and denominator. Combining the four diagonal and twelve pair contributions gives
$$
 R_{\square}\le ((1+3C)0.673Q_c+3(1-C)D_2)/4\le0.29756063.
$$
At $B$ itself redo the [sharper single-link test](WILSON_WINDOW_THERMAL.md#6-the-starting-trace-and-the-clocks-used-here) on 26,519 cells with the improved three-staple second moment of the visit proof. This gives $R_{\square}\le0.10154779$. These two bounds are on the numerator before division by $Q_c$.

Let $I$ be the indicator of the neutral sector. The effective trace upper bound in one sector is
$$
 C_r=c_0 X_r+c_1[R_*(X_r-I\,375u^4Q_c)+I\,375u^4R_{\square}].
$$
Here $X_r$ is the [total trace bound](WILSON_VISIT_BOUND.md#4-degree-trace-and-the-centered-compression). Rounded upward in units $10^{-8}$ the four $C_r$ at $B$ are $126598498,32639283,17119117,13035366$. On the full interval the first entry becomes $142439772$. With multiplicities $1,3,3,1$ the sum of $C_rv_r^3/V^4$ therefore gives
$$
                  U_B\le0.00208739,\qquad
            \sup_{0\le b\le B}U_b\le0.00229026 .
$$

Starting from the first number continue in 66 steps of $25/10^6$ by [the degree and thermal derivative estimate](WILSON_VISIT_BOUND.md#6-continuing-beyond-the-operator-endpoint), substituting the new operator rows everywhere. This calculation uses the explicit scalar Fourier product only for the second tilted trace. In the last interval $U_b$ starts below $0.00305371$, the optimizing degree threshold is ten, and the spatial and temporal upper contributions are $27.62070642$ and $34.48804019$. The logarithmic derivative bound when above that starting cap is $248.43498641$. Each displayed upper endpoint below takes the larger of the uniform base cap and the continued one. No monotonicity of the gap in $b$ is required.

**Lattice conclusion.** Each row gives a lower bound $g$ per lattice time step on every spatial rectangle of sides at least five, for every $b$ from zero through the indicated endpoint.

| Upper $b$ | Upper $U_b$ | Lower $z_{1800}$ | Lower gap $g$ |
|---:|---:|---:|---:|
| 0.82000 | 0.00229026 | 443.48847402 | 0.24471322 |
| 0.82050 | 0.00233512 | 425.48697202 | 0.23471239 |
| 0.82100 | 0.00262381 | 306.42997423 | 0.16856961 |
| 0.82150 | 0.00296081 | 140.24793348 | 0.07624625 |
| **0.82165** | **0.00307274** | **43.19160916** | **0.02232607** |

In detail, use the [integer-period comparison](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side), [earlier-trace credit and clipping](WILSON_820_REPLAY.md#4-independent-clock-calculation) with ratio 1.55 and offset 110. At terminal time 1800 and side 3600 subtract $3.003/1799$ from $z_{1800}/1800$ and round down. The checked inequalities $1800g>15$ permit the infinite tail induction. Thus $U(t;\mathbf M)\le e^{-gt}$ for every integer $t\ge1800$ and $5\le M_i\le2t$. Sending $t\to\infty$ at fixed spatial sides gives the asserted gap by positivity of the transfer. The estimate applies to the whole transfer spectrum.

## 6. Reproduction and limits

The C++ counts use integer ceilings. The Python program uses exact integer polynomial products, rational matrix and capacity tests and Arb enclosures. Run from the repository root with the sibling mass-gap checkout available, assertions enabled, python-flint, and a C++17 compiler.

~~~sh
work=$(mktemp -d)
python3 -B scripts/wilson_marked_pairs.py --bits 160 > "$work/160"
python3 -B scripts/wilson_marked_pairs.py --bits 256 > "$work/256"
cmp "$work/160" data/wilson_marked_pairs.json
cmp "$work/256" data/wilson_marked_pairs.json
lake build UnifiedTheory.Audit.WilsonMarkedPairs
lake env lean scripts/CheckWilsonMarkedPairs.lean
~~~

Both interval calculations generated identical rounded records. The replay builds the walk counter with signed overflow checks, compares the original counts to the stored table, and computes the two-mark table in temporary storage. The [Lean file](UnifiedTheory/Audit/WilsonMarkedPairs.lean) checks twelve scalar implications including the two final sector sums. The proof of the operator estimates, the numerical enclosures and the infinite-volume argument remain separate from those scalar declarations.

**Open problem.** This short interval of bare couplings does not reach the weak-coupling continuum trajectory. To use a coarse Wilson estimate after blocking, one needs control of the induced action and of excitations orthogonal to the retained variables. A fitted plaquette coefficient on the blocked ensemble supplies neither estimate.
