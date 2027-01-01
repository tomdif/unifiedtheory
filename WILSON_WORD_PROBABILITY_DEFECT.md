# Detecting a violation with one finite matrix per grid

27 December 2026 (New York) · Proof for review · [The three probabilities](WILSON_THREE_PROBABILITIES.md) · [Primary approximations M20](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/products.md) · [Separated bounds](WILSON_THERMAL_HOLE.md)

## 1. A smaller sufficient test

Use the conditions, open box $B$, fixed integer delay $t$ and $0<q<1$ of [the local test](WILSON_THREE_PROBABILITIES.md). This argument goes directly to its primary-word condition (3). It does not require the supremum over all fine events. Use countable lists of primary labels spanning the finite-weight spaces or dense there with continuous dependence of the separated pairings, including the representatives needed for the contour argument. One can take a basis at each finite weight when those spaces are finite dimensional. If such a list is not assumed, use the test below for each countable choice of labels with the same $q$.

Inside a smaller open box compactly in $B$ enumerate all nonempty ordered words at rational positions in its interior, with these labels, as $A_1,A_2,\ldots$. For grid $h$ make a list of $h$ rows, taking for row $i$ the word
$$
                       A_{j(i)},\qquad j(i)=1+v_2(i),
                    \qquad i=1,\ldots,h .                         \tag{1}
$$
Here $v_2$ counts powers of two in the integer. Each fixed word $j$ has proportion tending to $2^{-j}$ in the list. The proportion of indices with $j(i)>J$ is at most $2^{-J}$ for every $h$.

Approximate all the positions in the list by placements on grid $h$. Require all spatial coordinate projections to be distinct over **all occurrences**, even in repeated rows. The displacement is $O(h^2/D_h)$ or less. Indeed one can omit words of length exceeding $h$, taking the zero test on those rows, and avoid earlier integers in each coordinate by moving at most $O(h^2)$ grid steps. Round times to nearest ticks on that level. Set a row to zero if its approximations do not fit, the ordering is lost or a needed local approximation is not yet available. For each fixed word these exceptions disappear by geometric growth of $D_h$. Use $V_i$ equal to the product of the level-$h$ approximants $g_{h,a}$ of M20 on the **actual sampled field** $U_h$ at the indicated points. Use the reflected versions on the left. For definiteness zero out any row whose sampling cone does not stay in $B$. This also stops affecting each fixed word eventually.

In the actual finite law at fine depth $N>h$ and period $P$, put
$$
 C^l_{ij}=\mathbb E\big[(\Theta V_i)\tau_{t+l}V_j\big],
   \qquad 0\le l\le2,\qquad
 b_i=\big(1+\sum_{l=0}^2 C^l_{ii}\big)^{-1/2},\quad D_b=\operatorname{diag}(b_i).
$$
The matrices $C^l$ are Hermitian positive semidefinite for large enough $P$. Indeed condition the local observations on the original fine field. The two disjoint cones have independent auxiliary randomness, and reflection and the integer translations are aligned. The fine reflected pairing is positive by the Wilson transfer, including its positive spectral powers. This is a statement about the three separated pairings, with no assumption that the entire blocked law is reflection positive.

Define a single Hermitian matrix of size $h$ and a nonnegative number
$$
    M_h=D_b\,[q C^0-(1+q)C^1+C^2]\,D_b,\qquad
    d_h=\frac{(-\lambda_{\min}(M_h))_+}{h} .                       \tag{2}
$$
The dependence of these quantities on $N,P$ is implicit. In particular each entry of $M_h$ has modulus at most $2+2q<4$ by Cauchy–Schwarz.

Then the following criterion is sufficient for the selected mass gap $-\log q$:
$$
       \boxed{\displaystyle
         \liminf_{h\to\infty}\limsup_{P\to\infty}
                     \limsup_{N\to\infty} d_h=0 .}                 \tag{3}
$$
In fact, under the assumptions above, this is equivalent to the unselected primary-word quadratic inequality in the smaller box. If the inequality holds, the outer liminf in (3) can be replaced by limsup. The test may impose more than a condition just on one selected phase. No bound proving (3) for Wilson is presently supplied.

## 2. Why dilution and unknown diagonal limits do not spoil the test

Write $B_{jl}$ for the limiting sesquilinear combination of the three pairings of $A_j,A_l$ in the unselected hierarchy, in the order $q,-(1+q),1$. Let $B^{(J)}$ be its first $J$ rows and columns. At fixed $J$ there are two facts on rows with $j(i)\le J$.

* For distinct row indices $i,i'$ the entries of the **unnormalized** combination converge to $B_{j(i),j(i')}$, uniformly on those pairs in the ordered upper-error limits, as $h\to\infty$.
* The diagonal entries of all three unnormalized matrices are bounded in absolute value by a common $K_J$ in the same order of limits. Hence $b_i$ is bounded below by a positive constant depending on $J$ on those rows.

For the first fact, at fixed $h$ the list is finite. Use the M20 error bound to return to true primary products at these placements. The reflected and translated points have distinct times and all spatial projections are distinct for every cross pairing. The mesh and then period limits for the **true** products therefore give the generic continuum values. The error of M20 tends to zero as $h$ increases, uniformly for the finite collection of word types because all within-word and across-plane separation margins have fixed positive lower bounds there. Continuity on the separated compact neighborhoods and the uniform rounding error prove the first fact. For the second use M20 and the separated-copy estimate even at reflected spatial ties, as in [the recovery of the primaries](WILSON_LOCAL_TO_SELECTED.md#3-recovering-the-unbounded-primaries). This needs a bound, not convergence, on the diagonal.

Suppose $z^* B^{(J)} z=-a<0$. Let $m_j$ be the number of row indices with $j(i)=j$. For $j(i)\le J$ use the vector
$$
                        y_i=\frac{z_{j(i)}}{m_{j(i)} b_i}
$$
and use zero elsewhere. Its squared norm is at most $C_{J,z}/h$ eventually in the ordered limits. The diagonal contribution to $y^*M_h y$ is $O_{J,z}(1/h)$. The cross pairs for word types $j,l$ have total coefficient $\overline z_j z_l$ for $j\ne l$, and for $j=l$ the coefficient is $|z_j|^2(1-1/m_j)$. The two facts give $y^*M_h y\to-a$ with the same ordered error convention. Thus $d_h$ is bounded below by a fixed positive number for all sufficiently large $h$ in the ordered limits. This contradicts (3). Therefore every $B^{(J)}$ is positive semidefinite. Continuity extends the statement from rational to arbitrary separated points in the smaller box. Apply [§§4–5 of the local test](WILSON_THREE_PROBABILITIES.md#4-arbitrarily-short-intervals-of-time-translations) to get the asserted conclusion.

Conversely assume that every $B^{(J)}$ is positive semidefinite. Restrict (2) to the rows with $j(i)\le J$, retaining zeros outside those rows and columns. Compare to the positive semidefinite repeated matrix $b_i b_{i'} B_{j(i),j(i')}$ on those indices. After division by $h$, the off-diagonal operator error is at most the maximum unnormalized entry error, by the row sum bound. The diagonal error is $O_J(1/h)$. The removed part of (2), divided by $h$, has Hilbert–Schmidt norm at most $4\sqrt{2\cdot 2^{-J}}$ by counting entries touching the omitted rows. This proves the converse on taking the ordered limits, then $h\to\infty$ and $J\to\infty$. It is important that no simultaneous convergence rate in $J$ was presumed.

## 3. Scalar tests for the same defect

Put $B=M_h/h$, so $\|B\|_{\rm HS}^2\le16$. All the following are sufficient bounds, with only ordinary finite matrix operations.
* A decomposition $B=L^*L+E$ with $\|E\|_{\rm HS}$ or $\|E\|_{\rm op}$ small bounds $d_h$ by that error.
* A uniform entry error $\epsilon$ in the **normalized entries** of $M_h$ changes $d_h$ by at most $\epsilon$, since there are $h^2$ entries and the factor $1/h$ remains. Hermitize any approximate pairings before using this estimate.
* One can replace (3) by the same condition on the nonnegative scalar
  $$
         \operatorname{Tr}(B_-^4)
             =\sum_{\beta\in\operatorname{spec}B}(-\beta)_+^4,
                 \qquad d_h^4\le\operatorname{Tr}(B_-^4)\le16d_h^2.
  $$
  Only fixed powers need be considered before taking limits. Indeed, for any polynomial $p$ approximating $(-x)_+^2$ uniformly on $[-4,4]$ to error $\epsilon$, the trace $\operatorname{Tr}(B^2 p(B))$ differs from that scalar by at most $16\epsilon$, independently of $h$. The prefactor $B^2$ is essential for this dimension-independent error.

For a direct variant use the **true primary words on the fine field** at the same grid placements in all three matrices. Their separated diagonal bounds apply directly, and the cross-pair limits now need only generic convergence and continuity. In that variant the proof of the criterion does not use M20. It uses the actual separated-copy bound and the phase, contour and field inputs as before.

A certificate at one $h$, even if positive definite, does not give (3). The normalization shows exactly which precision would be sufficient in a sequence of such certificates.

