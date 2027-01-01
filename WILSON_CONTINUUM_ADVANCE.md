# From two Wilson trace defects and separated smearings to a mass bound

31 December 2026 · Conditional theorem for review · [Sparse trace](WILSON_CONTINUUM_AUDIT.md) · [Thermal columns](WILSON_THERMAL_COLUMNS.md) · [Boundary](WILSON_SELECTED_HOLE.md) · [Checks](scripts/check_wilson_continuum_advance.py) · [Record](data/wilson_continuum_advance.json)

## 1. What can be removed

The [previous continuum argument](WILSON_CONTINUUM_AUDIT.md#2-inputs-on-one-extraction) asked for generic lattice point limits and separate second and fourth moment bounds at reflected spatial ties. Both can be dropped **as independent inputs**. The ordinary ordered limits of products of smooth separated tests suffice. Each occurrence of a word is integrated independently, including each of the four occurrences in the error estimate. Take the point limit only in the final continuum inequality, where the error has already vanished.

The result gives the sharp normalized clustering inequality, constructs the time semigroup on the strict reflected span and, under the specified continuation hypotheses, proves uniqueness of the physical ground state. All dynamical conclusions require a positive rate in §2. This note does not establish such a rate for the Wilson trajectory or independently construct the continuum hierarchy.

Use the same periodic $SU(2)$ Wilson extraction as in the [sparse trace test](WILSON_CONTINUUM_AUDIT.md#1-one-sequence-can-suffice-with-a-moving-test-size). The retained physical periods $P$ and mesh denominators $D$ are integers, $L=PD$. Fix the reference coefficient at each $(P,D)$, keeping all sectors. Assume the Wilson cut, translation and adjoint rules with positive transfer, and true local primary insertions with finitely many stencil ticks per fixed label. Use the reflection $\Theta$ including label transformation and complex conjugation. Take a normalized, separated-continuous, permutation and translation invariant limiting hierarchy $S$.

The only observable convergence used is the following. For each fixed list of $k$ labels and compact smooth product test $f$ with its factors in mutually disjoint time bands with positive margins, require
$$
 D^{-4k}\sum_{x_1,\ldots,x_k} f(x_1/D,\ldots,x_k/D)
   \mathbb E_{P,D}\prod_{\ell=1}^k O_{\ell,P,D}(x_\ell)
 \ \longrightarrow\ \int f(y)S_k(y)\,dy .                         \tag{1}
$$
Use the centered fundamental cell, first $D\to\infty$ then $P\to\infty$ along the retained sequences. Vanishing iterated upper limits of absolute errors suffice. Compact tests are eventually inside the cell. Spatial projections can agree. The labels include the transformed labels. The empty product is one.

For calibration, see [the pinned specification](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Spec/Closed.lean) at revision 55ba9fc36293b3f4d52c6b1f813169a0be76ee98. In the same source tree, §1 uses the following definitions.

* In `Extraction/Limits.lean`, `Order.Ordered.reads` integrates all tuples with exactly the power of the spacing in (1). See also `Family.num` in `Extraction/LatticeFamily.lean` and `localO` in `Source/Construction.lean`.
* In `Euclid/Test.lean`, the test patch is `conf`, which requires distinct four-points. The stronger coordinate condition for generic point limits is absent. `Extraction/Patch.lean` and `Extraction/Orders.lean` specify cell suitability and the two limits.
* In `Spec/Closed.lean`, `Seed.ordered` supplies (1). The implication below does not use `Seed.generic`, `Seed.copies`, rank widths or the historical M20 approximation. An upstream proof of the ordered input can have additional dependencies. In particular `Order.poses` in `Extraction/Integrate.lean` uses a bound and point limits. Inspection of these interfaces does not verify their construction.

On the pinned nested grids, even the stated permutation and translation rules for $S$ follow from (1) and separated continuity. Permuting the test factors and labels merely relabels the sum. A translation by $v\in D_0^{-1}\mathbb Z^4$ for any one retained denominator $D_0$ is a lattice translation at every later mesh by `Schedule.den_add` in `Lattice/Scale.lean`. Both fixed supports are eventually strictly inside the cell, so the corresponding smeared identities pass to the limit. Mollifying at points with distinct times gives the point identities. The union of the grids is dense. Continuity then gives all translations and extends both rules to all separated points.

## 2. A weaker spectral hypothesis

Write $Q$ for the spatial transfer in Perron units with simple leading eigenvalue $1$ and remaining positive eigenvalues $\lambda_j$ in decreasing order with multiplicity. Set $\lambda_1=0$ if absent. Let $z=\operatorname{Tr}Q^L$, $p_j=\lambda_j^L/z$, $\lambda_0=1$, and $\varepsilon=1-1/z$.

Call $r>0$ admissible if at arbitrarily large retained $P$ there are arbitrarily late retained $D$ with
$$
                   \lambda_1^D\le e^{-r},\qquad
                   \varepsilon\le\eta_P,\qquad \eta_P\to0 .         \tag{2}
$$
Here one chooses the sequence $\eta_P$ for that $r$. Let $R$ be the supremum of zero and all admissible rates. The purity and finite comparison rates of the [previous test](WILSON_CONTINUUM_AUDIT.md#1-one-sequence-can-suffice-with-a-moving-test-size) satisfy
$$
                             R\ge\Psi\ge\Gamma .                    \tag{3}
$$
Indeed $\varepsilon\le\delta=1-\sum p_i^2\le2\varepsilon$ and $\lambda_1^L\le z-1=\varepsilon/(1-\varepsilon)$. If $0<r<r'<\Psi$, take witnesses with $\delta\le e^{-r'P}$. Then $\lambda_1^L\le 2e^{-r'P}\le e^{-rP}$ eventually. The second inequality in (3) uses the finite comparison at $t=L$ as in the previous proof. It is independent of (1).

The decay of $\varepsilon$ in (2) can be arbitrarily slow. For example, a sufficient condition along the same witnesses as the spectral bound is sublinear thermal entropy. With $E_j=-D\log\lambda_j$,
$$
 -\sum p_j\log p_j=\log z+P\sum p_j E_j\ge Pr\varepsilon .
$$
For an illustration outside Wilson theory, take $\lfloor 2^P/P\rfloor$ equal excited eigenvalues $2^{-1/D}$. Then $\varepsilon\sim1/P$, entropy is bounded, $R=\log 2$ and $\Psi=0$. Thus the extension beyond positive purity exponent is strict at the level of general transfer spectra.

### An exact formula using two finite trace defects

The eigenvalue in (2) can be eliminated from the test. For any deterministic integers $h_P\ge2$ tending to infinity, for example $h_P=P$, define for $k=1,h_P$
$$
 \delta_k=1-\frac{Z(2kL,(L,L,L))}{Z(kL,(L,L,L))^2}.
$$
Keep all three spatial sides and the bare coefficient of the original reference cube fixed in both defects. For $\sigma>0$ set $b_\sigma(P,D)=0$ if $\delta_1>\sigma$ and otherwise $b_\sigma(P,D)=(-\log\delta_{h_P})/(h_P P)$, with $-\log0=+\infty$. Then
$$
                 \boxed{R=\lim_{\sigma\downarrow0}
                       \limsup_P\limsup_D b_\sigma(P,D).}          \tag{3a}
$$
All quantities on the right use partition functions at four finite clocks per mesh. The long clocks carry no field insertions.

Indeed, put $U_k=\operatorname{Tr}Q^{kL}-1$. At every finite mesh,
$$
 \frac{\lambda_1^{kL}}{1+\lambda_1^{kL}}
       \le\frac{U_k}{1+U_k}\le\delta_k\le2U_k,\qquad
 U_k\le\lambda_1^{(k-1)L}U_1 .
$$
The final inequality follows by factoring each excited eigenvalue. On the witnesses in (2), $\delta_1\le2\eta_P$ and $U_1\le1$ eventually. For any fixed $\sigma>0$, the long clock therefore gives
$b_\sigma\ge(1-1/h_P)r-\log(2)/(h_P P)$ eventually on those witnesses. This proves that the right side of (3a) is at least $R$.

Conversely, let $0<r<r'$ be strictly below the right side. For every $j\ge1$ pick successively larger retained $P_j$ with arbitrarily late retained $D$ satisfying $b_{1/j}(P_j,D)>r'$. On those meshes $\varepsilon\le\delta_1\le1/j$ and
$$
              \lambda_1^{h_{P_j}L}\le 2 e^{-r' h_{P_j}P_j}
$$
for sufficiently large $j$. Thus $\lambda_1^D\le e^{-r}$ eventually. Set $\eta_{P_j}=1/j$ and let it tend to zero on the remaining periods as well. This proves (2). For fixed integer $h\ge2$ the identical proof bounds the right side with $h_P=h$ between $(1-1/h)R$ and $R$, so even a doubled clock suffices for positivity. The illustration above attains the lower endpoint since $U_h\sim 2^{-(h-1)P}/P$. A single excited eigenvalue $2^{-1/D}$ attains the upper endpoint.

**Claim.** Under (1), for any admissible $r$ and every finite linear combination $A$ of primary words at strictly positive, internally distinct times, including the empty word, one has for all real $s\ge0$
$$
 0\le c_A(s):=S((\Theta A)\tau_s A)-|S(A)|^2
           \le e^{-rs}c_A(0).                                    \tag{4}
$$
The upper bound holds at $R$ by passage to the supremum when $0<R<\infty$. An infinite rate forces vanishing centered norms by continuity. The selected physical mass is at least $R$ under the additional hypotheses of §5.

## 3. The four occurrences are independent tests

Start with $A$ a finite sum of products as in (1), each monomial supported strictly inside $0<t<b$ with $b$ an integer. The factors within each monomial have disjoint time bands. Let $A_D$ use the lattice quadrature in (1), applied to the random fields themselves. Put $w=bD$ and denote its insertion operator by $F$, with the same normalization as $Q^w$. For the empty word use $Q^w$. Fixed margins ensure eventual free ticks at the ends, so null eigenvectors cause no difficulty.

Fix an integer $n\ge0$ and set $t=nD$, $d=2w+t$. For large $P$ we have $2d+D<L$. Use
$$
 a=z^{-1}\operatorname{Tr}(Q^{L-w}F),\qquad
 F_c=F-aQ^w,\qquad B_t=F_c^* Q^t F_c,
$$
$$
 c_D(n)=z^{-1}\operatorname{Tr}(B_t Q^{L-d}),\qquad
 M_D(n)=z^{-1}\operatorname{Tr}(B_t Q^D B_t Q^{L-2d-D}).           \tag{5}
$$
Dependence on $P$ is implicit. By the cut and adjoint rules, $a$ is the lattice expectation of $A_D$, and $c_D(n)$ is its reflected pairing at lag $n$ minus $|a|^2$. For $M_D(n)$ the first pair of centered words has bands in $(-b,0)$ and $(n,n+b)$. Translate the entire pair forward by $2b+n+1$ physical units for the second pair. The four windows are
$$
 (-b,0),\quad(n,n+b),\quad(b+n+1,2b+n+1),\quad
 (2b+2n+1,3b+2n+1).
$$
All nonempty factors are separated even at $n=0$ due to the margins. The free spacing between pairs is exactly $D$ ticks. The closing gap is $L-2d-D$. These fixed compact tests fit the fundamental cell for all sufficiently large $P$.

Expand the finite sums, including the scalar centering terms. A copy from each of the four windows contributes **its own tuple of lattice sites**. Four words of length $k$ have weight $D^{-16k}$ and the test is a tensor product in $4k$ independent four-point variables. Translations by integer physical units and reflection act exactly on the grid. No delta distribution constrains any replicated variable. The same argument works for mixed lengths and omitted words. As $a$ converges by (1), the coefficients of this expansion converge, so (1) also gives
$$
 c_D(n)\longrightarrow c_A(n),\qquad
 c_D(0)\longrightarrow c_A(0),\qquad M_D(n)=O_{A,n}(1)              \tag{6}
$$
in the ordered sense. In particular no uniformity in $n$ or subsequent mollifier radius is required.

For completeness, the finite [column estimate](WILSON_THERMAL_COLUMNS.md#3-removing-excited-states-without-a-norm-bound) yields
$$
            0\le c_D(n)\le \lambda_1^t c_D(0)
                           +\frac{\sqrt{\varepsilon M_D(n)}}{1-\varepsilon}.
                                                                        \tag{7}
$$
In a transfer eigenbasis set $r_j=\lambda_j^{-d}(B_t)_{jj}\ge0$. Then $c_D(n)=\sum p_j r_j$ and $\sum p_jr_j^2\le M_D(n)$ by retaining just the diagonal in the nonnegative sum over $|(B_t)_{ij}|^2$. Hence $Y=\sum_{j>0}p_jr_j\le\sqrt{\varepsilon M_D(n)}$. The Perron column off its diagonal costs at most $\lambda_1^t c_D(0)$, using $0^0=1$. For $X=p_0|(F_c)_{00}|^2$, centering and Cauchy–Schwarz give
$$
 p_0 X=\left|\sum_{j>0}p_j\lambda_j^{-w}(F_c)_{jj}\right|^2
       \le\varepsilon\sum_{j>0}p_j\lambda_j^{-2w}|(F_c)_{jj}|^2
       \le\varepsilon Y .
$$
This proves (7) since $X+Y\le Y/p_0$. The diagonal comparisons use only nonnegative sums and apply also to a countable positive spectrum.

For fixed $A,n$, choose arbitrarily large witness periods in (2), then arbitrarily late witness meshes there. One may impose the finitely many eventual bounds and limiting errors in (6) simultaneously. The last term in (7) vanishes and $\lambda_1^{nD}\le e^{-rn}$. This proves (4) at integer times for smoothed words. Now take independent smooth unit-mass mollifiers at every point of any fixed finite collection of strict words. Choose their radii small enough for the margins within each word. Continuity of the separated kernels gives (4) at integers for the original point words and their finite linear combinations. This last limit occurs entirely in the continuum.

## 4. Time evolution on the strict span

The reflected Gram form $\langle A,B\rangle=S((\Theta A)B)$ is positive semidefinite by (4) at zero, including all linear combinations. The constant word has unit norm and projection coefficient $S(A)$. Write $A_c=A-S(A)\mathbf1$. Time translation $T_s$ on formal positive words preserves centering, is symmetric by translation invariance, and satisfies the semigroup law. Before taking the quotient,
$$
 c_A(s)=\|T_{s/2}A_c\|^2,\qquad
 c_A((s+u)/2)^2\le c_A(s)c_A(u)
$$
by Cauchy–Schwarz. The functions are continuous by separation. Repeated bisection between consecutive integers proves (4) for all real $s\ge0$, including cases of vanishing endpoints.

Consequently $\|T_s A_c\|\le e^{-rs}\|A_c\|$. Translation fixes the constant and respects the null space. It extends to self-adjoint contractions on the completion, positive by $T_s=T_{s/2}^2$. Continuous Gram kernels give strong continuity on the span and contractivity extends it to the completion. Thus the strict span has its own Osterwalder–Schrader time semigroup, with centered generator bounded below by $r$. This construction needs no prior spectral assertion about that space.

## 5. Selection and the physical ground state

If the physical contour is supplied for $S$ itself, no phase input is required. If supplied for a selected phase, assume the [phase resolution](WILSON_SELECTED_HOLE.md#2-from-the-mixture-to-every-character) with translation invariance, reflection positivity, separated continuity, continuous evaluations on the phase space and full support. For every strict $A$,
$$
 \int|S_\xi(A)-S(A)|^2\,d\pi(\xi)\le c_A(n)\le e^{-rn}c_A(0).
$$
The first inequality follows from phase positivity applied to $\tau_{n/2}A$ and the constant. Let $n\to\infty$. Full support and continuity give equality of evaluations at every phase. Translate, permute and approximate to obtain agreement on all separated configurations. Hence the selected strict span has the Gram kernel used in §4.

Use the [ordered holomorphic contour with joint tempered boundary and its physical realization](WILSON_SELECTED_HOLE.md#3-identifying-the-real-time-spectral-test) for all labels represented by the strict primary words. Assume the physical word span is dense, the adjoint and vacuum moment identities hold, translations are strongly continuous and covariant with invariant unit vector $\Omega$, and the time generator $H$ is nonnegative. Lorentz covariance is used for the mass statement. **Uniqueness of the vacuum is unnecessary.**

Here is the additional step at zero energy. At each internal cut $j$ of an $m$-point function use
$$
 W^{[j]}=W_m-W_j\otimes W_{m-j}
$$
with the corresponding left and right labels. The variables of the two factors are disjoint. Subtract the analogous product of contours. In the gap coordinates $u_i=t_{i+1}-t_i$ the product is independent of $u_j$ by translation invariance. Its Fourier distribution has the factor $\delta_0(e_j)$ in the convention with synthesis $e^{iu_j e_j}$. The other gap variables and spatial variables belong to separate blocks. Consequently the [damped Fourier representation](WILSON_SELECTED_HOLE.md#3-identifying-the-real-time-spectral-test) holds for the difference by linearity and tensoring the two block representations. A one-point block is constant in time. The tensor statement follows first on product spatial tests and then by density, or directly by tensoring the tempered distributions before damping. There is no product at a shared spacetime argument.

On the imaginary section the subtraction exactly inserts the orthogonal complement of the constant at the cut. Increase gap $j$ by a complex increment $z'$ in the upper half-plane. The centered OS pairing with $e^{iz'H_{\rm OS}}$ agrees on positive imaginary increments and hence throughout by holomorphic uniqueness, including real increments by continuity inside the original ordered tube. Choose any smooth $g_+$ compactly supported in $(-\infty,r)$, **allowing $g_+(0)\ne0$**, and write $g_+(E)=\int g(s)e^{isE}\,ds$. Integration of this pairing against $g$ gives zero by §4. The two fixed OS norms bound the integrand uniformly in real increment on compact spatial sets.

Precisely as in [the joint boundary argument](WILSON_SELECTED_HOLE.md#4-cutting-one-gap-and-taking-the-boundary), after compact spatial testing this inserts $g_+(e_j)$ into the damped Fourier formula. The result vanishes at all positive imaginary gaps, then everywhere in the ordered tube by successive one-variable uniqueness. Passing to the tempered boundary gives $g_+(e_j)\widehat W^{[j]}=0$. On smeared physical words this says
$$
 \langle U,g_+(H)V\rangle=
 g_+(0)\langle U,\Omega\rangle\langle\Omega,V\rangle .
$$
The identity with an empty word follows from invariance. Extend by density. Smooth cutoffs equal to one on $[0,h]$ for any $h<r$ now give
$$
               \mathbf1_{[0,r)}(H)=|\Omega\rangle\langle\Omega| .
$$
This proves simplicity at zero and the physical energy gap. Boost invariance of the joint spectrum and $H\ge0$ exclude spacelike and negative-energy support. A nonzero forward vector of mass below $r$ can be boosted into energy $(0,r)$, also impossible. Taking the supremum yields the selected mass bound $m\ge R$ when $R>0$.

## 6. Verification and scope

~~~sh
python3 -B -W error scripts/check_wilson_continuum_advance.py | diff -u data/wilson_continuum_advance.json -
~~~

The checks cover 240 centered column examples, 66 trace comparisons and 2,600 placements in explicit two-state quadratures, with exact rational arithmetic. They do not verify continuum existence, the contour or the Wilson estimates in (2). The independent progress here is to remove separate tie bounds and generic point convergence from the implication, allow subexponential loss of thermal weight, and recover the vacuum projection through the same contour. A positive rate at the retained Wilson coefficients remains open.
