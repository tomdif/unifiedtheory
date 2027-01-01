# A four-dimensional Wilson heat-bath gap and a limitation of the face argument

24 December 2026 AST · Proof for review · [Gap replay](scripts/wilson_four_links.py) · [Integer witnesses](data/wilson_four_links.json) · [Upper bound replay](scripts/wilson_face_obstruction.py) · [Exact results](data/wilson_face_obstruction.json) · [Lean deductions](UnifiedTheory/Audit/WilsonFourLinks.lean)

## 1. Two results

Use probability Haar on $SU(2)$, one variable per positively oriented edge, and Wilson factors $\exp(b_p\operatorname{Re}U_{\partial p})$, with $\operatorname{Re}U=\operatorname{Tr}U/2$. Let $E_i$ average edge $i$ conditionally on all other edges, $Q_i=1-E_i$ and $H=\sum_i Q_i$. The time variable of this heat bath gives one update per edge per unit time. Physical transfer advances by one lattice step.

* For **$0\le b_p\le 0.660$**, in dimension four the gap of $H$ is at least **$1/100$ on the full centered space**, with a bound independent of volume. This covers tori with periods at least three and rectangular vertex boxes with all internal edges variable, at free boundary or with arbitrary values fixed on the other edges. An internal edge has both endpoints in the box. Bounded local observables cluster in a coordinate direction at every rate below
  $$
       m_*=\operatorname{arcosh}(1+10/489)>0.20189391 .
  $$
  For homogeneous weights this gives uniqueness and the same lower bound $m_*$ on the lattice energy gap on the infinite-volume reflected gauge-invariant space.
* For **every $b\ge0.737$**, even with homogeneous weights, a face can have conditional four-link gap strictly **below $2083/2500=0.8332$** on a set of exteriors of positive measure. The usual proof via a uniform local gap $\mu$ on individual faces needs $6\mu-5>0$. It cannot reach any of these couplings. The example places no upper bound on the gap of the full lattice.

These results concern fixed lattice spacing. The first strengthens the [companion heat-bath bound through $0.62$](../yang_mills_mass_gap/circle/plaquette_gap_20261211/proof.md). The [existing transfer calculations](WILSON_ANGULAR_TRANSFER.md) reach higher $b$ for a different operator. No continuum existence or mass assertion follows here.

## 2. Four links and the extra tests

Each face with four variable edges has, conditional on its exterior, a density
$$
 \exp\big(b_p\operatorname{Re}(U_1U_2U_3U_4)+\sum_i H_i\cdot U_i\big)
$$
up to normalization, with the four links oriented along the face. There are five other faces at each edge, so $|H_i|\le5B$ for $B=0.66$. In a vertex rectangle the intersection of the vertices of a unit square with the box is itself a rectangle or empty. A face with fewer than four variable edges thus has at most one. For four variable edges we prove
$$
     h^2\ge\mu h,\qquad h=\sum_{i=1}^4 Q_i,\qquad \mu=167/200 . \tag{1}
$$
All edge fields are allowed simultaneously. The local correlations used below are uniform over orientations.

We use [the companion conditional-mean test (L1)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/sharp/local.md) and recall its argument to specify the scope of the extension. With the four fields fixed, the gap starts at 1 for $b_p=0$ and varies continuously in $b_p$. Indeed the density ratios tend uniformly to one and each conditional variance integral is an infimum of squared distances over functions omitting the updated variable. This also applies to the variance modulo constants. Thus we need to exclude equality to $\mu$. In that case there are centered real unit vectors $F$ with $\|(h-\mu)F\|\to0$ by the spectral theorem. Write $F_I=\mathbb E[F\mid U_I]$. In the following scalar products take a common subsequential limit and average over all orderings of distinct indices. All quantities are bounded by one before averaging. The law itself need have no permutation symmetry. Put
$$
 \begin{array}{lll}
 a=\|F_i\|^2,& b=\|F_{ij}\|^2,& c=\|F_{ijk}\|^2,\\
 r=\langle F_i,F_j\rangle,&s=\langle F_{ik},F_{jk}\rangle,&
 d=\langle F_i,F_{kl}\rangle,\qquad e=\langle F_{ij},F_{kl}\rangle .
 \end{array}
$$
Here $b$ is a squared norm. Pairing $\sum_i E_i F=(4-\mu)F+o(1)$ with the corresponding conditional means and using nesting gives
$$
 c=(4-\mu)/4,\quad
 t=\langle F_{ikl},F_{jkl}\rangle=c(4c-1)/3,\quad
 v=\langle F_i,F_{jkl}\rangle=(1-\mu)a,\quad
 w=\langle F_{ij},F_{ikl}\rangle=(2-\mu)b/2 .
$$

Use $C,T,R$ to bound the maximal correlations of two individual links when respectively zero, one or two of the remaining edges are integrated out and the rest fixed. In $T_{ij,k}$ the **integrated** edge is $k$. Use $S$ to bound the largest eigenvalue of the nonnegative, symmetric, zero-diagonal matrix $(R_{ij})/3$. Let $D_{ij}$ bound the squared norm of projecting a centered unit function of $i$ onto $kl$, and $Q^{\rm corr}_i$ the corresponding quantity for projection onto $jkl$. The bounds on the individual pairs imply
$$
 D_{ij}=\min_{k\notin\{i,j\}} f(T_{ik,j},R_{il}^2),\qquad
 Q^{\rm corr}_i=\min_{j\ne i} f(C_{ij},D_{ij}),\qquad
 f(x,y)=x^2+(1-x^2)y ,
$$
where $l$ is the fourth index. These formulas define upper bounds. They follow by orthogonally adding the projection onto the conditioning variables and the increment, bounded by conditional maximal correlation times the residual norm. Take $D$ to bound the maximum row average of the $D_{ij}$ over $j\ne i$, and $Q$ to bound $\max_i Q^{\rm corr}_i$. We may lower $Q$ to $\min(Q,f(C,D))$ by choosing an entry no larger than its row average. Here $Q$ without an index denotes this scalar only.

The five positive semidefinite tests in (L1) are the scalar $Sa-r$, the two Gram matrices of
$$
 (E_iF_i,F_{jkl},F_j+F_k+F_l,F_{jk}+F_{jl}+F_{kl}),\qquad
 (\mathbb E[F_i\mid kl],F_{kl},F_k+F_l)
$$
with the first entries on the diagonal raised to $Qa,Da$, and two conditional correlation tests. For the latter, apply
$$
 \langle Y_i,Y_j\rangle\le C\|Y_i\|^2+
              (1-C)\|\mathbb E[Y_i\mid kl]\|^2                 \tag{2}
$$
to $Y_i=x F_{ikl}+yF_i$ and its $j$ counterpart. This follows by centering given $kl$ and bounding both cross products by the average of the two squared norms after permutation averaging. Use $Da$ in the projected term. The last test uses $xF_{ik}+yF_i$ given $k$ with $T$ and $R^2 a$.

We add the Gram matrix of $F$, the mean over all singletons and the mean over all pairs. Also take half the Gram matrix of
$$
 F_i-F_j,\quad F_{ikl}-F_{jkl},\quad F_{ik}+F_{il}-F_{jk}-F_{jl},
$$
and the scalar $b-2s+e\ge0$, one fourth the squared norm of $F_{ik}-F_{il}-F_{jk}+F_{jl}$. These use the same idea as [the spatial projection calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/square.md).

**An extra conditional test.** Write $P$ for projection onto $kl$. Set
$$
 u=T^2a+(1-T^2)R^2a,\qquad w_1=T^2a+(1-T^2)r,\qquad w_2=T^2 b+(1-T^2)a .
$$
The averaged Gram of $PF_i,PF_{ik}$ is bounded above in quadratic-form order by the matrix with diagonal $u,w_2$ and cross term $w_1$. Indeed project a linear combination first onto $k$, then use the bound $T$ for the remaining $i,l$ correlation given $k$. The projection onto $k$ has Gram with first diagonal at most $R^2a$, cross term $r$ and last diagonal $a$. Next,
$$
 \tfrac12\|P(F_{ik}-F_{il})\|^2\ge a+r-2d .
$$
To see this subtract $F_k-F_l$ inside the square and use nonnegativity. Consequently in the Gram of $PF_i,P(F_{ik}+F_{il})$ we may use the upper matrix with diagonal $u,4w_2-2(a+r-2d)$ and cross term $2w_1$. This follows by averaging the two tests with second vector $2PF_{ik}$ or $2PF_{il}$ and subtracting the squared difference.

Apply (2) to a general linear combination of $F_{ikl},F_i,F_{ik}+F_{il}$. The necessary matrix is
$$
\begin{pmatrix}
 Cc+(1-C)b-t & Ca+(1-C)d-v & 2(Cb+(1-C)s-w)\\
 * & Ca+(1-C)u-r & 2(Ca+(1-C)w_1-d)\\
 * & * & 2C(b+s)+(1-C)(4w_2-2(a+r-2d))-2(s+e)
\end{pmatrix}\succeq0.                                               \tag{3}
$$
Every adjustment above is an upper bound on the right side as a quadratic form. A componentwise overestimate on an off-diagonal entry alone would not suffice.

## 3. The lower certificate

The numerical inputs use the analytic inequalities in [the parent proof, §§5–7](../yang_mills_mass_gap/circle/plaquette_gap_20261211/proof.md#5-the-two-variable-kernel), [the improved singular value test, §2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/sharp/local.md#2-stronger-pair-estimates) and [the radial Gram argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/pair.md). We reuse their **kernel bounds** at new lengths. The companion spatial gap itself is not an input. For the interpolation of the opposite field in the radial Gram calculation, both the tilted and conditional endpoints have length at most $5B+B=6B$. Thus the bound at every intermediate point may be capped by $6B$ by convexity. The one-dimensional moment enclosures cover these lengths. The kernel tail for integrated links already uses $5B$. The code checks the small-product condition of the integrated estimates and the scaling condition of the radial argument. Splitting tilted radii in $[0,6B]$ into intervals of width at most $48/1024$ gives 3,655 unordered pairs. The largest upper bound is below $0.1626383369$. Use $C_*=0.163$ for the two-projection angle below and the looser $0.166$ in the stored face tests.

For the bound on $S$ use a positive trial vector $z$ and $\max_i(Rz)_i/(3z_i)$. Diagonal conjugation and the row sum bound prove validity. We iterate with $R+2\max R_{ij}\,I$ to damp oscillations when one field is close to zero, then use **the original matrix** for the ratios. Convergence of the iteration is unnecessary. Round each of the six parameters upward to millionths. For the final improvement of $Q$ use integer ceiling division.

The [replay](scripts/wilson_four_links.py) starts with four intervals $[0,3380/1024]$ and recursively bisects in integer units of $1/1024$. Identical intervals are split by multiplicity, using permutation invariance of the bounds. Its 945 boxes include 849 terminal boxes. Each terminal box is dominated in every parameter by one of 682 recorded tuples. Reapply the inequalities with that tuple as upper bounds. There is no assumption of entrywise monotonicity of a matrix inequality. For each recorded tuple, sum quadratic forms of the nine matrices using [the recorded integer vectors](data/wilson_four_links.json). The result is affine in $a,b,r,s,d,e$. Its constant plus the sum of the absolute nonconstant coefficients is strictly negative by exact rational arithmetic in every case. This excludes the putative slow modes, proving (1). A floating-point semidefinite solver was used to find the vectors only.

## 4. Summation and a direct decay estimate

On any of the stated finite volumes, noncofacial $Q_i,Q_j$ commute. Pairs share at most one face. Adding (1) and retaining the diagonal of $H^2$ gives $H^2\ge(6\mu-5)H$. The joint density is bounded above and below by positive constants at each finite volume, so the kernel consists of constants, proving the asserted heat-bath gap $\Gamma=1/100$.

There is in fact a lower bound on the **whole** link space of [the heat-bath construction](WILSON_BALL_GAP.md#2-a-local-operator-for-the-heat-bath). Set
$$
 \mathcal K=\bigoplus_i Q_i L^2,\quad df=(Q_i f)_i,\quad
 P_{ij}=\text{orthogonal projection onto }\operatorname{ran}Q_i\cap\operatorname{ran}Q_j,\quad
 (B_1v)_{ij}=P_{ij}(v_i-v_j)\ (i<j),\quad A=dd^*+B_1^*B_1 .
$$
In particular $B_1d=0$. The off-diagonal blocks are $Q_iQ_j-P_{ij}$, vanishing on noncofacial pairs, and the diagonal blocks are $I+\sum_{j\ne i}P_{ij}$. On cofacial pairs the off-diagonal block norm is at most $C_*$. For this identification, condition on all but $i,j$. The centered one-coordinate spaces have cosine at most $C_*$. On their closed sum, the sum of the two projections onto them has spectrum in $[1-C_*,1+C_*]$, by applying the synthesis map to their direct sum and using the cross term bound. Their orthogonal complements within this sum have the same upper spectral bound for the sum of their projections by subtraction from $2I$. The adjoint synthesis estimate, testing two unit vectors with a phase, then gives the same cosine on those complements. The other components are constants or the common range removed by $P_{ij}$.

Construct $A_p$ in the same way on one face with its exterior fixed. On the closure of the range of the local $d$ the bound $A_p\ge\mu$ follows immediately from (1). On its orthogonal complement $\sum_{i\in p}v_i=0$. For $x=v_i,y=v_j,p'=P_{ij}x,q'=P_{ij}y$,
$$
 (1-C_*)\|p'-q'\|^2
 \ge -4\operatorname{Re}\langle x,y\rangle
       -2C_*(\|x\|^2+\|y\|^2).
$$
Indeed use the angle for $x-p',y-q'$, the arithmetic mean of their squared norms and $\|p'+q'\|^2\ge0$. Summing over unordered pairs gives
$$
       \|B_1v\|^2\ge\frac{2(1-3C_*)}{1-C_*}\|v\|^2>\mu\|v\|^2
       \qquad (v\ne0,\ \sum v_i=0).
$$
Here $B_1$ is restricted to the face. A one-edge face just has the identity. Conditional projections, including intersections, agree fiberwise since the latter are strong limits of alternating projections. Integrate and sum the face inequalities. The diagonal identity is counted up to six times, off-diagonal blocks once and the extra noncofacial terms on the diagonal are positive. Thus
$$
                            A\ge\Gamma I .                          \tag{4}
$$

Use a signed coordinate $s_i$ of the midpoint of link $i$ in a free or fixed box, $W_i=\exp(m s_i)$. In the Hermitian part of $W A W^{-1}$ the change in block $ij$ is $(\cosh(m(s_i-s_j))-1)A_{ij}$. In a row parallel to that coordinate there are at most twelve incidences with displacement $1/2$. In a transverse row there are four at $1/2$ and two at 1. Using $\cosh(m/2)-1\le(\cosh m-1)/4$ and the row sum bound, the Hermitian part is at least
$$
      \Gamma-3C_*(\cosh m-1)=:\delta_m .
$$
This is positive for $0<m<m_*$. Thus the inverse of the conjugated operator has norm at most $1/\delta_m$. Since $Ad=dH$ and $d^*d=H$, on centered functions $d^*A^{-1}d=I$. If the support of $F$ is ahead of the support of $G$ by $r$ in that coordinate, then
$$
   |\operatorname{Cov}(F,G)|\le
          \delta_m^{-1}e^{-mr}\|dF\|\|dG\|.                       \tag{5}
$$
These two norms are bounded by the sup norms times the square roots of the numbers of links in the supports. The same reasoning uses a wrapped distance in a periodic coordinate.

For a fixed support in a box of radius $L$, interpolate all couplings meeting both internal and exterior links from zero to their final values. Differentiation gives a sum of covariances with bounded boundary actions. Each has separation at least $L-O(1)$ in some signed coordinate. Equation (5) bounds the difference of expectations from free boundary by $O_F((1+L)^3 e^{-mL})$, uniformly in the fixed links. Conditioning larger boxes or an infinite Gibbs state on the exterior gives convergence and uniqueness, using compactness and the continuous finite-range specification for existence. For homogeneous weights the reflection positivity and spectral argument in [the parent proof, §3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/proof.md#3-infinite-volume-and-the-meaning-of-the-gap) now applies. In brief, site reflection uses conditional independence across the middle slice. Half-step reflection on gauge-invariant readings follows by setting crossing temporal links to the identity by gauge transformations and using the positive kernel $\exp(b\,x\cdot y)$. Centered local reflected readings have time correlations bounded by a constant times $\exp(-mn)$ for each $m<m_*$. Their spectral measures for the positive translation contraction are supported below $e^{-m_*}$ by letting $n$ grow, and their span is dense off the vacuum.

## 5. A slow conditional face at every $b\ge 737/1000$

Fix $h_0=737/200$ throughout this section. Label the four spins cyclically by $0,1,2,3$, write $P=X_0X_1X_2X_3$ and use the law
$$
                 \exp(h_0\sum_i\operatorname{Re}X_i-b\operatorname{Re}P).
                                                                  \tag{6}
$$
This law occurs on an ordinary Wilson face up to reversing one central sign $X_i\mapsto-X_i$. To realize it on a torus with sides at least five, use a face away from wrapping and orient its edges in order. For each edge the five other incident faces have five distinct opposite copies of that edge. None of these twenty copies is another of their connecting arms. Set the arms to the identity and choose the copies, with the required inversions, to give the desired five unit contributions to the exterior field. To reach length $h_0$ along either chosen sign, use one unit vector in this direction and two pairs with common longitudinal component $(h_0/b-1)/4$ and cancelling transverse parts. This number is in $[-1,1]$ throughout the claimed half-line. After changing the sign of one face variable the four linear fields point to the identity and the face interaction has the minus sign in (6).

For a nonempty word $w$ along the cyclic order of the three indices other than 0, put
$$
   L(w)=\frac{1}{2\mathrm i}\operatorname{Tr}
              \left[\begin{pmatrix}1&0\\0&-1\end{pmatrix}
                        \prod_{j\in w}X_j\right] .
$$
This is a real quaternion component of absolute value at most one. Take $G_0$ to be the integer combination in the table, with $G_i$ its cyclic translates.

| Ordered words | Coefficients in the same order |
|---|---|
| $1,2,3$ | $1000,994,1000$ |
| $12,21,23,32,13,31$ | $119,3,119,3,36,71$ |
| $123,231,312$ | $192,6,6$ |

All $G_i$ are centered by joint conjugation and $E_iG_i=G_i$. Put $F=\sum_i G_i$ and $D_0=2500G_0 F-7917G_0^2$. We show
$$
                         \mathbb E_{(6)}D_0>0 .                    \tag{7}
$$
By cyclic invariance $2500\|F\|^2>7917\sum_i\|G_i\|^2$. Now $\|F\|^2=\sum_i\langle E_i F,G_i\rangle$. Cauchy–Schwarz implies $\sum_i\|E_i F\|^2>(7917/2500)\|F\|^2$, hence the Rayleigh quotient of $h$ on $F$ is less than $2083/2500$. This is strict. By continuity of the relevant integrals the same conclusion, after centering the test functions for the perturbed law, holds on an open set of exteriors. Such sets have positive probability by positivity of the finite Gibbs density.

### 5.1. An exact polynomial test for the half-line

The [rational replay](scripts/wilson_face_obstruction.py) proves (7) without quadrature. Let $t=\operatorname{Re}P$. Replace the four field exponentials by $T(x)=\sum_{j=0}^{28}(h_0 x)^j/j!$, leaving the interaction intact. On $[-1,1]$ both old and new factors have absolute value below 40 and the error per factor is bounded by
$$
     \epsilon=\frac{h_0^{29}}{29!}\frac{1}{1-h_0/30}.
$$
If $A_0$ is the sum of the absolute integer coefficients in the table, the integrand error in $D_0\prod_i e^{h_0\operatorname{Re}X_i}$ is at most
$$
          \mathcal E=4\cdot40^3\epsilon(7917-2500+3\cdot2500)A_0^2<144 .
$$
Use independent probability Haar for the next integrals. Let $\chi_n=\operatorname{Tr}_{V_n}$ for $V_n=\mathrm{Sym}^n(\mathbb C^2)$, of dimension $n+1$. Compute the rational numbers
$$
  d_n=(-1)^n(n+1)\int D_0\,\chi_n(P)\prod_i T(\operatorname{Re}X_i)\,dX .
$$
They vanish for $n>30$ since at a given link at most two defining representations occur in $D_0$ and $T$ has degree 28. Let $J_k=\int (1-t)^k dX$. The product $P$ is Haar. Thus $J_0=1$, $J_{k+1}/J_k=(2k+3)/(k+3)$ and
$$
 \frac{(1-t)^k}{J_k}=
   \sum_{n=0}^k(-1)^n(n+1)q_n(k)\chi_n(P),\qquad
 q_n(k)=\frac{k!(k+2)!}{(k-n)!(k+n+2)!} .
$$
For example, expand $(1-\cos\theta)^k$ using $(1-e^{\mathrm i\theta})^k(1-e^{-\mathrm i\theta})^k/2^k$. The character integral against Haar is the difference of the cosine coefficients at $n$ and $n+2$ in complex Fourier normalization, since $2\sin\theta\sin((n+1)\theta)=\cos(n\theta)-\cos((n+2)\theta)$. The constant gives $J_k$ and division gives the formula. Put $q_n(k)=0$ for $n>k$. It is nondecreasing in $k$ and bounded by 1 by its product formula.

With the **actual** field exponentials, the normalized integral against $(1-t)^k/J_k$ is bounded below by
$$
             L_k=\sum_{n=0}^{30} d_n q_n(k)-\mathcal E .
$$
The error has no $k$ dependence because the weight is nonnegative and normalized. The integer floors for $k=0,1,2,3$ are $-93584982316,42673300329,110252064500,148940954758$. For every $k\ge4$ the replay proves
$$
      L_k\ge\sum_n\min(d_n,d_n q_n(4))-\mathcal E \ge 5418072296 .
$$
At $b_0=737/1000$ the lower bound $\sum_{k=0}^{12} b_0^k J_k L_k/k!$ is at least $61406962$. Every nonconstant term is positive, including the discarded tail. Thus expanding $e^{-bt}=e^{-b}\sum_{k\ge0} b^k(1-t)^k/k!$ proves (7) for the entire half-line. The expansion is absolutely integrable at each finite $b$.

### 5.2. Computing the 31 character integrals

The spin label $l$ multiplier of $T$ is
$$
 m_l=\sum_{\substack{l\le j\le28\\j-l\ \rm even}}
 \frac{h_0^j}{j!\,2^j(l+1)}
 \left[\binom j{(j-l)/2}-\binom j{(j-l)/2-1}\right].
$$
This follows by repeatedly multiplying $\chi_1\chi_l=\chi_{l+1}+\chi_{l-1}$ with $\chi_{-1}=0$. The factor $1/(l+1)$ comes from Haar integration on $V_l$.

For a product of two words take the trace on $V_n\otimes\mathbb C^2\otimes\mathbb C^2$. At each letter use its action on $V_n$ and on the two copies whose words contain the letter, leaving unused copies fixed. Insert $\operatorname{diag}(1,-1)$ on each defining copy just before its initial letter. Cyclicity of the trace and the cyclic order of every word give the desired product of traces, with overall factor $-1/4$ from the two imaginary components. Independence of the four Haar variables permits separate integration of the four successive matrices. Each integrated action is $\sum_l m_l\Pi_l$ where $\Pi_l$ is the projector onto all copies of $V_l$ for that letter's active action.

The replay computes $\Pi_l$ by Lagrange interpolation in the Casimir $H_0(H_0+2)+4FE$. On a degree $q$ monomial basis vector of index $j$ the Cartan weight is $q-2j$, $E$ lowers the index with coefficient $j$ and $F$ raises it with coefficient $q-j$. Use sums of the generators on active copies. Possible eigenvalues are $l(l+2)$ with one $l\mapsto l\pm1$ step per active defining copy, dropping negative labels. The Casimir preserves the sum of the three indices, including spectators. Thus each matrix block has size at most four. We check the projector eigenvalue and sum identities exactly on each block. This proves the finite trace rule used in the script.

## 6. Replay and limits

~~~sh
python3 -B scripts/wilson_four_links.py --bits 192
python3 -B scripts/wilson_four_links.py --bits 320
python3 -B scripts/wilson_face_obstruction.py
~~~

The lower replay requires python-flint and the four hashed source files in the sibling checkout. Pass its physical directory via the --source option if it has moved. The two precisions agree on the recorded bounds and counts. The upper replay requires only python-flint and the files here. It uses exact rational matrices. [WilsonFourLinks.lean](UnifiedTheory/Audit/WilsonFourLinks.lean) and [the axiom queries](scripts/CheckWilsonFourLinks.lean) check the abstract four-vector, variational and scalar deductions. They do not formalize Haar integration, the interval program or the thermodynamic limit.

The obstruction applies to a uniform local gap on **one face**. In the global expansion there are additional positive terms from pairs of links sharing no face. A function concentrating on the unfavorable exteriors in §5 can incur a large cost in precisely those terms. This distinction matters for improving the bound.
