# A Wilson gap test that tolerates exceptional frequencies

30 December 2026 (New York) · Conditional proof for review · [Three probabilities](WILSON_THREE_PROBABILITIES.md) · [Reconstruction and the rectangle](PHYSICS_CORRESPONDENCE.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. Five probabilities of the same event

Use the ordinary periodic $SU(2)$ four-cubes and the ordered extraction, positive transfer, separated primary bounds, generic limits, read cones, M20, phase, contour and relativistic reconstruction inputs of [the three-probability argument](WILSON_THREE_PROBABILITIES.md#1-statement). We will use the positive reflected measure at fixed cutoff and its moment limits as in [the local spectral argument](WILSON_LOCAL_TO_SELECTED.md#2-a-difference-test-that-tolerates-stationary-weight). Take an arbitrary fixed open physical box $B$ compactly inside positive Euclidean time. The event $A$ may be any event on links in this box, with both ends inside. Use integer physical delays and set
$$
 p_j(A)=\Pr\{\Theta A\ \text{and}\ \tau_j A\},\qquad
 d_j=p_j-p_{j+1},\qquad h_j=d_{j+1}-q d_j,\qquad 0<q<1 .
$$
For a fixed integer $t\ge0$ a sufficient estimate for a selected gap at least $-\log q$ is
$$
  \boxed{\displaystyle
  \limsup_{P\to\infty}\limsup_{D\to\infty}
     \sup_A \lambda_{\min}
      \begin{pmatrix}h_t&h_{t+1}\\h_{t+1}&h_{t+2}\end{pmatrix}=0 .} \tag{1}
$$
Here $D$ is the number of fine ticks per unit. The entries use just $p_t,\ldots,p_{t+4}$ for the **same** event. Equivalently there can be one positive eigenvalue of arbitrary allowed size. The earlier condition $h_t\le o(1)$ uniformly implies (1) by testing the first coordinate. Even two strictly positive diagonal entries are allowed in (1) when the off-diagonal is sufficiently large.

More generally for **any one fixed** $r\ge1$ it suffices that the same estimate hold for the least eigenvalue of
$$
                   H_r(A)=[h_{t+i+j}]_{0\le i,j<r}.                \tag{2}
$$
This needs $2r+1$ probabilities. On a limiting measure in $x=e^{-E}$, the integrand of the matrix is
$$
 x^t(1-x)(x-q)\,v_r(x)v_r(x)^{\mathsf T},
 \qquad v_r(x)=(1,x,\ldots,x^{r-1})^{\mathsf T}.
$$
Any measure carried by $[0,q]\cup\{1\}$ and at most $r-1$ additional points passes this test. Take a nonzero polynomial of degree at most $r-1$ vanishing at those points. The remaining contribution to its quadratic form is nonpositive. This is a genuine relaxation on positive measures. For example a single atom at $x\in(q,1)$ fails the scalar test and passes (1). The proof uses the impossibility of such a finite exceptional set explaining a relativistic low-mass sector when **all** local events can be tested.

**Check on an actual event.** Let $S_i$ be independent stationary symmetric two-state chains on $\{-1,1\}$ with $\mathbb E(S_i(n+1)\mid S_i(n))=x_i S_i(n)$. At time 1 use the event $U\le 1/2+\sum_i S_i(1)/4$, with a private independent uniform at every time and one or two chains. The reflected and translated observations are $j+2$ steps apart, so $p_j=1/4+\sum_i x_i^{j+2}/16$. At $q=1/2$ one chain with $x_1=3/4$ violates the scalar test but gives a zero determinant in (1). Indeed **every** positive-time event for the single chain, even with private uniforms, has the form $p_j=c_0+c_1 x_1^j$ by conditioning on the central endpoints at times $0,j$, reversibility and the two-dimensional transfer space. Adding an independent chain with $x_2=4/5$ makes the example's determinant strictly positive. At $t=0$ it equals $a_1 a_2 (x_1-x_2)^2$ for $a_i=x_i^2(1-x_i)(x_i-q)/16$. The [exact replay](scripts/physics_correspondence.py) sums the joint probabilities over all endpoint states. These chains lack Lorentz symmetry.

## 2. Arbitrary missing delays

In fact choose any $2r+1$ distinct nonnegative integers $n_0<\cdots<n_{2r}$. They may all be large and need no progression. For this fixed list put
$$
 \begin{aligned}
 P_c(x)&=\sum_{j=0}^{2r}c_j x^{n_j},\\
 \mathcal C&=\{c\in\mathbb R^{2r+1}:
       \|c\|_2=1,\ P_c(1)=0,\ P_c(x)\ge0\ \text{on }[q,1]\},\\
 \Phi(s)&=\min_{c\in\mathcal C}\sum_j c_j s_{n_j}.
 \end{aligned}
$$
The set is compact and nonempty by using $x^{n_0}-x^{n_1}$ after normalization. The functional is Lipschitz, positively homogeneous and unchanged by adding a constant to every entry. The sufficient estimate is
$$
   \boxed{\displaystyle
    \limsup_P\limsup_D\sup_A\Phi(p(A))=0 .}                         \tag{3}
$$
Coefficients may adapt to the event and the cutoff. The empty event gives zero. Only one list needs to work. In particular this formulation permits choosing the list from the complement of any finite set of missing delays.

For consecutive times, (2)'s least-eigenvalue hypothesis implies (3). Given a unit minimizing vector $u$, use the polynomial
$$
                x^t(1-x)(x-q)\left(\sum_{i<r}u_i x^i\right)^2 .
$$
Its coefficient norm has a strictly positive minimum on the unit sphere by continuity and absence of zero divisors. Normalizing therefore preserves a vanishing upper bound.

Here are two elementary facts behind (3).

* A nonzero combination of $k$ distinct powers has at most $k-1$ positive roots counted with multiplicity. Divide by the lowest power and differentiate, then use Rolle's theorem with multiplicities and induction. Since each root strictly inside $(q,1)$ of a member of $\mathcal C$ has even multiplicity and $1$ is also a root, there are at most $r-1$ such interior roots.
* Given any $r-1$ points in $(q,1)$, impose simple zeros at $q,1$ and double zeros at the specified distinct points, padding to $r-1$ distinct points if necessary. The $2r$ homogeneous equations admit a nonzero solution. The root count makes all listed multiplicities exact and excludes further positive roots. Choose the sign positive between $q$ and 1 away from the zeros. Then it is negative on $(0,q)$ and nonpositive at zero. This proves the same exceptional-point allowance for arbitrary delays.

Thus if a finite positive measure $\nu$ is carried by $(q,1)$ and has at least $r$ distinct support points there, then
$$
        \Phi\big((\textstyle\int x^j\,d\nu)_{j\ge0}\big)>0 .         \tag{4}
$$
Every admissible integral is strictly positive by the root count. Compactness gives strict positivity of the minimum, with no quantitative size needed.

## 3. Turning a spectral projection into real-event tests

We prove the implication from (3). The following details address two possible losses. The measured readings must be real, and projecting onto an energy interval need not preserve support in the box.

Take nested open boxes $B_1\Subset B_0\Subset B$ with room for a private link outside $B_0$. For a real reading $F$ on $B_0$ bounded by $M>0$ write
$$
      s_j(F)=\mathbb E[(\Theta F)\tau_j F].
$$
Use the event $\{U\le(1+F/M)/2\}$ with a uniform variable made from the private link. Independent gauge rotations at the two unused endpoints in each pairing give
$$
     p_j(A)=\tfrac14(1+2\,\mathbb E F/M+s_j(F)/M^2)
$$
as in [the event construction](WILSON_THREE_PROBABILITIES.md#2-why-events-suffice). Thus (3) implies $\Phi(s(F))\le0$ on any ordered limit for a family bounded by a fixed $M$. The bound may be different for every family. We use the condition **before** increasing $M$.

For complex $F=F_1+iF_2$, with conjugation included in reflection, $s_j(F)=s_j(F_1)+s_j(F_2)$ by the real symmetry of each reflected pairing. One cannot apply the infimum in (3) to the sum by subadditivity. We keep the two positive measures separate instead.

For a fixed bounded real family, extract all moments simultaneously in the ordered limits. Their limit is represented by a positive finite measure on $[0,1]$. At finite cutoff the positive reflected measure is in $x=e^{-\Delta E}$ and can include $x>1$ because the energy is a difference on a circle. For each fixed integer $j$ the moment is bounded by $M^2$ once the placement fits. The next moment controls the tail for convergence of the $j$th moment, and a common bound on all limiting moments excludes $x>1$. Equivalently take diagonal subsequences with the number of fitted moments increasing. This compactness step applies to both real components on the same subsequence.

**Claim.** For any finite complex linear combination $V$ of strict primary point words in $B_1$, the spectral measure $\mu_V$ of $e^{-H}$ in the unselected OS space admits
$$
 \mu_V=\nu_1+\nu_2,\qquad
       \nu_i\ge0,\quad \Phi\big((\textstyle\int x^j\,d\nu_i)_j\big)
                            \le0 \quad(i=1,2).                     \tag{5}
$$
For this use the [displaced-copy argument](WILSON_THREE_PROBABILITIES.md#3-passing-the-sign-to-all-local-primary-words) with any fixed finite list of delays, including zero and the measured ones. Take $m$ copies of all placements on a sufficiently fine fixed intermediate grid $h$, with spatial projections all distinct. Average their M20 conditional approximations. At fixed $m,h$ this is one bounded complex reading on $B_0$. Its two real components have simultaneous limiting measures as just proved, each satisfying the inequality in (5).

The sum of their moments at each listed delay is the pairing of the complex reading. By the disjoint read cones and M20, following the ordered limits and then $h\to\infty$, the $m(m-1)$ off-diagonal terms with the factor $m^{-2}$ give $(1-1/m)$ times the true unselected pairing of $V$ by generic convergence. The remaining terms have total absolute cost at most $C_{V,j}/m$ by separated primary bounds, including at delay zero. There is no assumption of generic convergence on a reflected diagonal. Send $m\to\infty$, taking successively larger finite lists covering all integer delays. Boundedness of the **sum** of the two zeroth moments suffices for weak compactness of each component on $[0,1]$. Pass to a joint weak limit. All moments of the sum agree with $\mu_V$, so polynomial density identifies the sum. The finite inequalities pass by continuity of $\Phi$. This proves (5).

The claim persists under OS norm limits of these vectors. Indeed all moment operators are contractions, and the zeroth moments of both measures remain bounded by the squared norms. Use weak compactness once more. We require only existence of a split, with no claim of a canonical conjugation on the primary labels.

## 4. Why a finite exceptional set cannot hide a mass

Take a still smaller box inside $B_1$. Suppose the union of the supports of the spectral measures of its strict words contains $2r-1$ distinct points in $(q,1)$. Choose disjoint open neighborhoods with closures there and a word with nonzero projection in each neighborhood. A linear combination $V$ of these words can be chosen with nonzero projection in every neighborhood, since a finite union of proper linear subspaces over $\mathbb C$ is proper.

The vector $\mathbf1_{(q,1)}(e^{-H})V$ is a norm limit of finite linear combinations of arbitrarily short forward translates of $V$, all still inside $B_1$. Indeed the functions $e^{-uE}$ for $0<u<\delta$ are total in $L^2$ of the finite energy measure of $V$. An orthogonal function gives a finite complex measure whose Laplace transform vanishes on this interval. Holomorphic uniqueness on the right half-plane and Fourier uniqueness on a vertical line make that measure zero. Only the **approximating** words have to fit in the box.

Apply (5) to this projected vector. Since the sum is positive and carried by $(q,1)$, both measures are carried there. At least one charges at least $r$ of the $2r-1$ disjoint neighborhoods. This contradicts (4). Thus at most $2r-2$ distinct spectral values in $(q,1)$ occur among **all** these local words.

There is consequently a nonempty common open energy interval $(a,b)$ free of their spectral weight, with $b=-\log q$ and $0\le a<b$. Choose $a$ above the finitely many possible exceptional energies below $b$, or zero if there are none. The [phase and local continuation proof](WILSON_THREE_PROBABILITIES.md#5-why-one-spatial-box-is-enough) works verbatim with filters compactly supported in this interval. The inputs are full phase support, continuity of the phase pairings, positivity, the real-time spectrum condition, tube uniqueness and cyclicity. It excludes $(a,b)$ from the entire selected energy spectrum. Finally, every nonzero forward momentum of invariant mass strictly below $b$ has a boost with energy in $(a,b)$ by [the Lorentz orbit argument](WILSON_SELECTED_HOLE.md#5-why-the-lower-edge-can-be-positive). This proves the selected gap bound. No continuity assumption on energy densities was needed.

**What is still open.** Neither the limiting matrix estimate nor (3) has been proved for the refining Wilson law. The number $r$ and the delays have to be fixed before the limits. Increasing $r$ with the cutoff, or finding a small positive numerical defect, would not justify this argument. A physical theory with isolated energy levels and without the assumed relativistic orbit structure can have exceptional low levels and pass this test.

The [finite replay](scripts/physics_correspondence.py) checks the exceptional atom, the full-rank witness and sparse polynomials with prescribed zeros. Those are checks on moment measures, independent of the field assumptions.
