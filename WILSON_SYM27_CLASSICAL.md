# A local series for the classical Wilson minimum at every depth

23 December 2026 · Research proof for review · [Curvature interpolation](WILSON_SYM27_CUBIC.md) · [Global comparison](WILSON_SYM27_POSITIVE.md) · [Energy with pin errors](WILSON_SYM27_NOISE.md) · [Integral at fixed depth](WILSON_SYM27_MASKED.md)

## 1. Statement

Start with the four-dimensional $SU(2)$ Wilson action and impose the sym27 polar rules with one fixed finite penalty $\alpha\ge4$. These actions are in units of the common leading coefficient. Denote the actual minimum cost at a prescribed final field $V$ by
$$
   \mathcal T_j(V)=\inf_{U^0,\ldots,U^{j-1}}
        \left\{S_W(U^0)+\frac\alpha2
             \sum_{l=1}^j \sum_e |B_e(U^{l-1})-U^l_e|^2\right\},
             \qquad U^j=V .                                         \tag{1}
$$
Use the [positive family](WILSON_SYM27_POSITIVE.md) $S_j^+$, averaged over lattice rotations and reflections on the cover, with $S_0^+=S_W$. Periodize all formulas on rectangular tori. Put $\delta(V)=\max_p|V_p-1|$, $F_p=\operatorname{Im}V_p$. All constants below may depend on $\alpha$.

There exist $s,r,M,\epsilon>0$, independent of **all depths and volumes**, and a family of gauge-invariant actions $A_j=S_j^++R_j$ with the following properties.

1. On $\delta(V)\le r$ the correction $R_j$ is an absolutely convergent series of real parts of closed words, summed over translates. Each word contains $n$ ordinary oriented link steps and $k\ge3$ insertions of $F_p$ at the current vertex. Per base its coefficients satisfy
$$
      \boxed{\displaystyle
          \sum_w |c_j(w)|e^{s n(w)} r^{k(w)}\le M r^3 .}              \tag{2}
$$
In particular $|R_j(V)|\le C\delta(V) S_W(V)$, and the action is analytic on a common neighborhood of smaller regular fields. The stationary actions may be continued to real rough fields by local cutoffs on individual faces, with uniform first and second derivative bounds on the correction of orders $M r^2,M r$ in localized norms.
2. Near the trivial field $A_j$ is the classical action obtained by stationary elimination. More generally it is the value of a regular stationary history over sufficiently small maximum output curvature, and its flat Hessian is $Q_j$. There is a fixed number $a$ of dyadic steps such that in solving a whole group of $a$ steps the maximum curvature of the finest field is at most half that of the prescribed output. Intermediate maxima are at most a fixed multiple of the latter.
3. For every field with sufficiently small **total** output energy one has
$$
     \boxed{\displaystyle
         S_W(V)\le\epsilon
             \quad\Longrightarrow\quad \mathcal T_j(V)=A_j(V).}       \tag{3}
$$
The minimum is attained, uniquely in the simultaneous tree gauge. In this regime a competitor may use arbitrary rough fields. The estimate on total energy is independent of $j$. No smallness of torus holonomies is imposed.

The proof works first at fixed large blocking factor $L=2^a$. Its constants are then held fixed in an induction. The choice of $L$ is existential. The proof does not supply a numerical contraction factor at $L=64$. In particular a continuum scaling exponent by itself would not supply (2).

These are **classical minimum** statements. A saddle expansion of the quantum integral includes additional terms, starting with the determinant. The [local comparison](WILSON_SYM27_CLASSICAL_LOCAL.md) gives the additional argument to extend (3) to small maximum curvature on sufficiently large periods without a bound on total energy.

## 2. Algebra of closed paths with insertions

All paths are on the cover. From a specified root take ordinary link steps, with negative steps represented by the inverse, and at any visits insert $F_{x,\mu\nu}=\operatorname{Im}V_{x,\mu\nu}$ based at the current vertex $x$. Insertions do not move the cursor. A word ends at its root. There is also an open version between specified vertices. Translations of the root translate all paths. A coefficient array with finite sum in (2), allowing any $k\ge0$, has norm $|\cdot|_{s,r}$ given by that sum. Keep coefficients as an $\ell^1$ space of formal words, evaluating only when specified. Expressions for the same function need not be unique. Fix all path choices on the cover before periodization.

Concatenation is submultiplicative. Quaternion conjugation reverses the word, reverses each step and changes sign at every imaginary insertion. Thus taking real and imaginary parts by $(W\pm\bar W)/2$ costs at most one in norm. Multiplication of several real parts can be expanded by this rule. In particular a product of two traces based at the same site is an average of two single real parts. To combine different bases transport to the desired vertex first, charging both connecting paths. For open paths all uses of real and imaginary projections concern closed subexpressions. Scalar real words can be cyclically rotated and reanchored at any position. The full action sums over lattice translates, so reanchoring changes no multiplicity. The corresponding identity for a derivative at a chosen site counts at most one translate per choice of its position in a word.

These elementary rules use real quaternions, and extend complex linearly to coefficients by treating conjugation of a quaternion as the linear sign change of its three imaginary coordinates. In particular no bound for multiplication in a complex quaternion norm is needed in the coefficient algebra. Unitarity gives absolute convergence on the real regular set. On a small common complex link neighborhood ordinary path products grow by at most $e^{C\eta n}$ in matrix norm for link changes of size $\eta$, and inserted faces stay strictly below the allowed radius if the real curvature starts strictly below it with enough margin. One can use the complexified two-dimensional matrix representation with operator norm and the real unit quaternions unitary.

### 2.1 A change of routes

For $r$ sufficiently small the exact relation at each regular face is
$$
                  V_p=1+F_p+\big(\sqrt{1+F_p^2}-1\big).               \tag{4}
$$
The root is positive at the real field and the last term has word norm $O(r^2)$. The convention $F_p^2=-|\operatorname{Im}V_p|^2$ concerns real quaternions. The series is used by powers, also on the complex neighborhood. Short connectors and signs convert negatively oriented and shifted plaquettes to the fixed positive convention.

Two ordinary paths of the same displacement, lengths at most $n$, can be compared by sorting the steps and cancelling backtracks, using $C(1+n)^2$ swaps. At a swap use the difference of the two short paths, namely the plaquette minus one times the alternative short path. By (4) it is represented with at least one insertion. A swap on a path of length at most $n$ costs at most $C e^{s(n+C)}r$. Thus the total difference has a representation bounded by
$$
                    C(1+n)^2 e^{s(n+C)}r .                           \tag{5}
$$
The same estimate holds with additional unaffected insertions charged their usual norms. For clarity the identity is telescoped along the successive paths, changing one adjacent pair at a time. Unchanged prefixes and suffixes remain ordinary paths. This avoids multiplying the costs of all plaquettes in an area filling. All comparisons use the same displacement on the cover, even at small periods.

### 2.2 Link derivatives

For later use a word with $k$ insertions differentiates at a chosen link through at most $n+4k$ positions per translate count. For a derivative of an insertion expand $\operatorname{Im} V_p=(V_p-\overline{V_p})/2$ only at the chosen insertion, replacing it by paths of length four. A derivative in a left imaginary direction at an ordinary link inserts that direction before the link, or its negative after a reversed link. In a real part rotate the direction to the front. Its coefficient is the negative imaginary part of the remaining word in that frame. A second derivative costs at most another $n+4k$ choices with at most one further insertion opened. These bounds work for repeated links as well.

There is a global real extension with small derivatives. Replace each $F_p$ by $\psi(|V_p-1|^2/d^2)F_p$ with $d=r/4$, where $\psi=1$ on $[0,1]$, zero on $[4,\infty)$ and smooth with $0\le\psi\le1$. Its norm is bounded by $r/2$, and its derivatives of order $q\ge1$ cost $C_q r^{1-q}$. For any correction of degree at least three satisfying (2), derivatives of the extended correction of order $q$ have absolute sums per anchor bounded by $C_{s,q}M r^{3-q}$, including a small exponential in the maximum distance to the differentiated sites. Indeed the counts are bounded by a polynomial in $n+4k$ for each fixed order, absorbed by the spare exponential weight and $2^{-k}$ except at the at most $q$ opened insertions. The same argument holds summed over translates at a fixed differentiated link. At regular fields where the cutoff stays one the higher derivative bounds are analytic with a radius depending on $r$.

For the action bound in §1 retain two insertions, using $|F_p|\le|V_p-1|$, and bound the others by $\delta(V)^{k-2}$. The sum over translates of the product of two face chords is at most $2S_W(V)$ by Cauchy–Schwarz. Thus $|R_j(V)|\le 2M\delta(V) S_W(V)$ on $\delta(V)\le r$. The global extension has $|R_j^{\rm ext}(V)|\le C M r S_W(V)$ by the same proof. In particular it can be chosen much smaller in magnitude than the positive reference on rough fields as well.
## 3. A fixed stack in the coefficient algebra

Use a fixed group of $a$ steps with $L=2^a$. For now the input is $S_j^+$ and there is no incoming correction. Constants denoted $C_L$ may depend on the chosen group, $\alpha$ and the reference estimates, uniformly in $j$. Each free link $e$ of the [simultaneous tree gauge](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack) has initial and terminal vertices projecting to cells of the final lattice. Write
$$
              U_e=\exp X_e\ \bar U_e(V)
$$
with $\bar U$ the iterated cell pullback and $X_e$ imaginary at the initial cell. Thus $\bar U_e$ is identity or one final link. Use one family of rooted words for each free-link species in the $L$ cell, translating at every final site, with norm the maximum over species. Tree links stay fixed, or equivalently have $X_e=0$. A product of links between projected endpoints is an open expression between their cells, so all intermediate concatenations have matching endpoints.

Let $\mathscr G(X;V)$ be the gradient of the action in the real $X$ coordinates with values identified as imaginary quaternions. We use the following fixed-stack facts, with $s_0,r_0>0$ allowed to depend on $L$ and chosen sufficiently small.

* The equations have a solution in words $X^0$ starting in degree one, $|X^0|_{s_0,r}\le C_L r$ for $r\le r_0$. At the evaluated real field this is the regular stationary solution. Its coefficients can be chosen at one radius $r_0$ and then used at smaller radii.
* Every face error at every intermediate level and every pin error, closed at one endpoint by the inverse of the compared link in the latter case, starts in degree one and has the same type of bound. The stationary action per translated base has norm at most $C_L r^2$ and degree at least two.
* If $Y$ is an additional independent small family of word vectors, the change of the gradient has the expansion
$$
  \mathscr G(X^0+Y)-\mathscr G(X^0)=[H]_V Y+E(Y),\qquad E(0)=0,
$$
where $H$ is the flat stack Hessian in the tree slice and $[H]_V$ uses shortest adjoint transport between coarse bases. The residual has a representation satisfying
$$
     |E(Y)-E(Y')|_{s,r}
       \le C_L (r+|Y|_{s,r}+|Y'|_{s,r})\,|Y-Y'|_{s,r}                 \tag{6}
$$
for $s\le s_0$, $r\le r_0$ and small $Y,Y'$. In its linear part in $Y$ there is at least one inserted face in the coefficient. These are statements about chosen algebraic rewritings, valid as functions upon evaluation.

### 3.1 Constructing the equations

A local plaquette or comparison loop at $X=0$ has bounded length and net displacement zero on the cover. Use (5) to express its difference from identity with degree at least one. For a pin, multiply its path average on the right by the inverse of the desired output link. The result has form $1+u$ with word norm $|u|\le C_L(r+|X|)$ by expansion of each exponential and the preceding loop comparison. Normalize by the power series of $[(1+u)(1+\bar u)]^{-1/2}$ around one. All products of these series converge absolutely for a common choice of small radii. The pin action equals half the squared chord of the resulting closed error times $\alpha$. This expression is exact in the regular domain. The Wilson terms use the same squared-error representation.

For a path in the nonlocal part of $S_j^+$, the product along its ordinary link factors costs at most $\exp((s+|X|)n)$ if it has length $n$. Each terminal face is the imaginary part of a local loop difference, treated as above. The exponential path coefficient bound of [the reference, (2)–(3)](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms) absorbs these factors on a fixed small neighborhood as well as any fixed polynomial in length. The scalar norm uses both paths in a square before multiplying. There are only boundedly many fine bases per final cell for fixed $L$. These estimates give absolutely convergent series in the $X$ variables with uniform coefficient majorants. They also give the gradient and its fixed-order derivatives on smaller balls by marking occurrences, including in the exponential and binomial series. To see this directly one can first perform the expansion in formal letters $X_e$ at every projected vertex. For a scalar action each marked occurrence is rotated to the front and reanchored at that derivative position before inserting a vector family. At most the number of occurrences translates can contribute at a specified derivative. Differentiating a conjugated imaginary letter gives the opposite sign. The geometric majorant on a slightly larger ball absorbs these counts. The resulting gradient formulas on evaluated fields are the ordinary coordinate derivatives, without treating two links in a common cell as one variable. Values and derivatives of any fixed order periodize by absolute summability.

At $X=0$ the gradient has degree at least one by the error squares. For its linear part in $X$ at degree zero in the face insertions, every term is a bounded-coefficient sum of one marked imaginary $X_f$ between two ordinary paths. These connect the differentiated and marked bases in opposite directions. Replace both by mutually inverse chosen shortest paths. Formula (5) puts every difference into the residual with one additional insertion, with coefficient sums bounded by $C_L r$ after using spare exponential decay. The remaining term is precisely $[H]_V X$, since at identity it gives the flat Hessian. In particular its coefficients are real scalars on each color copy. The higher powers of $X$ have the preceding analytic majorants. This proves the analogue of (6) at zero, and the asserted form follows on translating by a solution of order one.

### 3.2 Solving in words

The real flat matrix $H$ has a uniform positive lower bound and exponential decay in final units at fixed $L$ by [the fixed-stack estimate](WILSON_SYM27_POSITIVE.md#3-rough-fine-fields-around-a-prescribed-regular-output). Its inverse is uniformly exponentially local. Use the lift $J_V=[H^{-1}]_V$, bounded on word families for small $s$. The composition $I-J_V[H]_V$ has a representation of operator norm at most $C_L r$, increasing the face degree by at least one. Indeed multiply out the two kernels and change each concatenated transport to the direct transport by (5). After the replacement the result is the identity, and all length powers and both connector lengths in the differences are absorbed by the exponential kernel bounds. Choose reverse paths on transposed entries. The same bound upon evaluation in supremum norm proves invertibility of $J_V$ on real fields in the regular set, on finite tori, since $J_V[H]_V$ is close to the identity.

Use the iteration $X\mapsto X-J_V\mathscr G(X;V)$ with the cancellation of the linear part performed as just described. It preserves the imaginary subspace by projection if necessary. It maps a ball of radius $C_L' r$ into itself and is a contraction for small enough $r$ by the gradient estimates. It preserves the absence of degree zero. The word space is complete, so the series at a fixed small pair of radii exists. Restriction to smaller radii gives the asserted linear bound by order of vanishing. Evaluating the fixed point solves the stationary equations, and the regular solution is unique in the local chart. All identities need only hold as functions on evaluation. For instance a reexpression of $I-J_V[H]_V$ by plaquette swaps need not be the same element of the free coefficient space as the unreduced formula. The iteration always uses the reduced one. The face, pin and stationary action assertions now follow from §3.1. In (6) the part involving $X^0$ has the extra degree because $X^0$ has no constant term.
## 4. Replacing linear and quadratic face representatives

The following conversions are done on the **reference output only**, with a fixed number of decreases of the exponent and the initial auxiliary radius. They will not be repeated on the incoming correction at each induction step.

### 4.1 Covariant exterior differences

Write $T_i f(x)=\operatorname{Ad}_{V_{x,i}} f(x+e_i)$ and
$$
   (d_2^V F)_{ijk}=(T_i-1)F_{jk}-(T_j-1)F_{ik}+(T_k-1)F_{ij}
                    \quad(i<j<k).
$$
This is exactly representable by words of degree at least two with norm $O(r^2)$. To verify it, reorder the path $ijk$ to $kji$ in two ways, starting by interchanging either the first pair or the second pair. The resulting two products for the ratio of the initial and final paths give
$$
     V_{ij}\,(T_j V_{ik})\,V_{jk}=(T_i V_{jk})\,V_{ik}\,(T_k V_{ij}).
$$
The notation $T_i$ acts by conjugation also on unit quaternions. Use (4) in the three factors on each side. The constants cancel and the linear difference is $-d_2^V F$. All remaining terms have at least two insertions and bounded short paths. This identity is the required nonlinear form of the ordinary closed-curl relation.

For each of the following changes one first works with translation-invariant ordinary kernels, in starting-vertex conventions. After division, each kernel is lifted by shortest adjoint transport as above. Replacing compositions by the direct lift costs at least one extra face by (5), with finite total coefficient norm on a smaller exponent. In particular, for a scalar kernel $K$ on faces such that $Kd=0$, there is an exponentially local kernel $H'$ with $K=H'd_2$, where $d$ is the ordinary link curl and $d_2$ the next differential. This follows by applying the [one-variable exterior homotopy](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders) to each row, which has degree two and is killed by contraction with $b=z-1$. Hence $[K]_V F$ has an exact representation of degree at least two and norm $C_K r^2$, by the cube identity.

### 4.2 The profile of the fine curvature

At the unperturbed stationary field $X^0$, a fine face based at offset $\xi$ in the cell has an expansion of degree at least one by §3. Its degree-one terms are imaginary parts of $A F_p B$ with ordinary paths to the inserted face and back. Replacing both paths by the direct and return shortest paths costs $O_L(r^2)$ in word norm by (5), using a spare exponent on the original expansion. Thus the degree-one contribution, modulo terms of degree at least two, is $[P'_\xi]_V F$ for an exponentially local matrix kernel $P'_\xi$. It acts as a scalar on each color. This is because after the route replacement a single transported imaginary quaternion remains. The terms of degree two or more have norm $O_L(r^2)$ by absolute convergence at a fixed radius.

Differentiating at the identity shows $P'_\xi d=P_\xi d$ for the particular interpolation $P_\xi$ in [the cubic proof, (3)](WILSON_SYM27_CUBIC.md#2-interpolation-of-curvatures), since the derivative of the actual stationary solution minimizes the quadratic action. Apply §4.1 to their difference. This is the step which permits using the well-controlled extension of the linear map from exact curls. Consequently for **every** orientation the imaginary part of this fine face has a word representation satisfying
$$
   \left|F_{\xi}^{\rm fine}(X^0,V)\right|_{s,r}
               \le p_\xi r+C_L r^2,\qquad
   \|p\|_2\le C,\quad \|p\|_4\le C/L,                                 \tag{7}
$$
where the last two constants are independent of $L,j$. Choose $2s$ at most the exponential weight in the definition of $p$ so the two transport paths are paid for. Fixed-dimensional matrix-to-entry constants can be included in $p$. All orders in (7) are coefficient orders. A bound just on evaluations at real fields would not suffice.

### 4.3 Vanishing of the quadratic discrepancy in words

Let $\mathcal S$ be the reference stationary action of §3 minus $S_{j+a}^+$. It starts in degree at least two in the insertions. Use its invariance under lattice symmetries to average its word expression over the hypercubic group, on the cover. This invariance follows from the symmetry of the input, pins and output reference. In detail, in the regular domain the reference stationary value is the global minimum by the [weighted comparison](WILSON_SYM27_POSITIVE.md#3-rough-fine-fields-around-a-prescribed-regular-output), independent of the chosen trees. A reflection of a plaquette insertion may require a sign and a bounded connector to restore the positive orientation and starting vertex. Its extra cost $e^{C s k}$ can be absorbed by a fixed reduction of the auxiliary radius of the reference expansion. Working first on all periods, symmetrization uses the corresponding interchanged periods if the sides differ. All operations on words commute with projection to the torus.

In the degree-two terms rotate the real part to the first insertion and reanchor it. There are two ordinary paths between the insertions. Make them the shortest path and its inverse, at cost $O_L(r^3)$ by (5). The remaining real part is minus the inner product of the two face vectors with one parallel transported. After symmetrizing the coefficient with its transpose at inverse displacement, this gives a quadratic face kernel $K$, lifted by these paths. It has exponential decay on the cover. Endpoints in this expression have their relative physical displacements on the cover, even when they project to the same vertex. Its symbol at zero is invariant under simultaneous signed coordinate permutations. Indeed changing any of the connecting routes does not change the ordinary kernel left after erasing transport. The shifted starting vertices introduced by a reflection have phase one at zero. A reflection in one axis negates just the face components containing that axis. Hence different orientations have zero cross entries at zero. Permutations then make all diagonal entries equal.

The flat link Hessians agree by the quadratic Schur recursion. Therefore $d^* K d=0$ in ordinary kernels. The symbol identity follows for all momenta by testing on periodic fields of all periods. Taking small momenta along any one axis with a transverse link shows that the common scalar at zero must vanish. Thus
$$
                         d^* K d=0,\qquad K(1)=0                       \tag{8}
$$
in Laurent coordinates. The second condition excludes a possible alternating four-index obstruction.

Here is a bounded analytic division using both conditions. Put $b=z-1$, $Z=\operatorname{diag} z$, and let $\delta_1,\delta_2$ contract by $b$ on the first and second exterior slots, commuting across slots. Since $b(z^{-1})=-Z^{-1}b$, we have
$d(z^{-1})u=-(\wedge^2 Z^{-1})(b\wedge Zu)$.
Thus $A=(\wedge^2 Z^{-1}) K$ has degrees $(2,2)$ with $\delta_1\delta_2 A=0$ and $A(1)=0$. Use the single-slot homotopy of §4.1 to write
$$
           \delta_2 A=\delta_1 H,\qquad
           \delta_2 H=\delta_1 J .
$$
Indeed the first left contraction vanishes in each case. Here $H$ has degrees $(3,1)$ and $J$ has degrees $(4,0)$. Both vanish at $z=1$ since a contraction adds one vanishing order and the homotopy loses at most one. Consequently $J=\delta_2 h_2 J$ by the degree-zero relation. Now $H'=H-\delta_1 h_2 J$ satisfies $\delta_2 H'=0$, hence $H'=\delta_2 E$. Then $\delta_2(A-\delta_1 E)=0$, so
$$
                            A=\delta_1 E+\delta_2 G .
$$
Undoing the invertible Laurent factors gives $K=d_2^* E'+G'd_2$ for exponentially local kernels. Explicitly $(\wedge^2 Z)\delta_1=-d_2(z^{-1})^\top(\wedge^3 Z)$ on the left slot, and right contraction means composition on the right with $d_2(z)$. The fixed number of divisions is bounded between successively smaller products of annuli as in the homotopy proof. This uses no inverse of the scalar Laplacian.

Replace the lifts of these compositions by compositions of the lifted kernels. In the action the difference costs $O_L(r^3)$ by (5). For the $d_2^*$ term move the transpose across the scalar product by translating the base and reversing the paths. The cube identity of §4.1 now supplies a second insertion on the corresponding leg, giving at least three in total. We have proved
$$
             \boxed{\displaystyle
           \mathcal S=\sum_x\operatorname{Re} S_x(V),\qquad
                 \deg S_x\ge3,\quad |S_x|_{s,r}\le C_L r^3 .}         \tag{9}
$$
The equality is for regular fields with the indicated choice of series. The operations in §4 use a finite sequence of positive exponent and radius reductions fixed by $L$ and the reference estimates. For a chosen $L$ choose a final $s>0$ small enough for all of them, including (7), once and for all. None of the reductions in this section acts on an incoming higher-order term.
## 5. Substitution of an arbitrary incoming series

Suppose a translated real correction $R$ on the finest lattice of the group has degree at least three and norm $B$ per base at **the very same** $s,r$. Consider $X=X^0+Y$ with $Y$ imaginary and of degree at least two. First restrict $|Y|\le c_L r$, decreasing the positive constant $c_L$ below as needed. Evaluate a fine insertion by its expression in (7) plus the difference between its raw local expressions at $X^0+Y$ and $X^0$. The difference is analytic with norm at most $C_L|Y|$ by the finite face products. Hence each insertion has degree at least one and norm at most $r p'_\xi$, with
$$
             p'_\xi=p_\xi+C_L(r+c_L).
$$
We can choose $c_L$ and the upper bound on $r$ so that
$$
        \|p'\|_2\le C_1,\qquad \|p'\|_4\le C_1/L,\qquad
                  \max p'_\xi\le C_1/L                               \tag{10}
$$
with $C_1$ an absolute enlargement of the constant in (7) independent of $L,j$. Indeed a constant of size $L^{-2}$ on the cell has $\ell^2$ norm one and $\ell^4$ norm $1/L$. Require in addition that $2\max p'_\xi\le1/4$ by taking $L$ sufficiently large. The raw difference is used so that $Y$ need never be divided by a curl.

### 5.1 Long ordinary paths

An uninterrupted fine path of at most $L$ steps projects under the cell pullback to a coarse path of length at most $L$, whose endpoint displacement has $\ell^1$ norm at most five. Replace this projected path by a shortest one using (5). The additional cost is at most $C_L r$. The difference between the true path at $X^0+Y$ and its pullback has norm at most $C_L r$ by telescoping, since each $X_e$ has size $O_L(r)$. Use these expansions, all additional costs having positive face degree. After choosing the final $s>0$, decrease $r$ so that
$$
                   e^{5s}+C_L r\le e^{6s}.
$$
This is a bound on the norm of the **entire segment**, not a bound per fine link. It covers zigzags repeatedly crossing a cell boundary.

Split the ordinary paths in an incoming word between its $k$ insertions into pieces of at most $L$ steps. There are at most $n/L+k+1$ pieces. For $L\ge16$, $6s\le\log 2$, their joint cost is at most
$$
                  e^{6s(n/L+k+1)}\le e^{s n/2}2^{k+1}.                \tag{11}
$$
This gain in length is available even for words with repeated edges. A word with no ordinary steps requires no such splitting.

### 5.2 Summation and variation bounds

Choose any three of the $k\ge3$ insertions. When the base runs over $B_L$, each of their cell offsets is a permutation of the cell. Summing the product of their $p'$ factors costs at most $\|p'\|_2\|p'\|_4^2$ by Hölder. Use the sup bound on every remaining insertion. Combining (10) and (11), the full action after substitution, summed over the $L^4$ fine bases in each output cell, has a representation of degree at least three and norm at most
$$
     \sum_w |c(w)| e^{s n(w)/2} r^{k(w)}
        \frac{16 C_1^3}{L^2}(2\max p'_\xi)^{k(w)-3}
       \ \le\ \frac{16 C_1^3}{L^2}\,B .                              \tag{12}
$$
In particular there is no proportionality factor in (12) growing with the macrostep size inside $C_1$. Constants $C_L$ so far only reduce the admissible radius. Summing over the fine bases and translating by the coarse site uses each original translate exactly once.

Let $\mathscr D_R(Y)$ denote the free-link coordinate gradient of the incoming action evaluated at $X^0+Y$, with zero components at levels on which the incoming action does not depend. It can be expressed with degree at least two. On the smaller ball $|Y|\le c_L r/2$ it satisfies
$$
     |\mathscr D_R(Y)|\le C_{L,s} B/r,\qquad
     |\mathscr D_R(Y)-\mathscr D_R(Y')|
                   \le C_{L,s} (B/r^2)|Y-Y'|.                         \tag{13}
$$
Here and henceforth the word norm of a vector family takes the maximum over the free-link species. We justify the variation estimate separately, since differentiating the majorant of the scalar sum need not control individual link derivatives.

Take the marked occurrences of §2.2 at one specified fine link, before substituting. At most $n+4k$ translates with multiplicity occur. For a differentiated insertion replace just that occurrence by the oriented four-step terms, leaving $k-1$ other insertions. For a differentiated ordinary link leave all $k$ insertions. The derivative of $\exp X$ at the marked position has an absolutely convergent series with bounded norm after rotating the test letter to the front. The total norms of the coefficients of that derivative are bounded by $e^{|X|}$, using $q$ positions in the term $X^q/q!$. The same argument works for the inverse. Splitting at this position requires at most a fixed number of additional pieces in (11). Use the supremum bound on every remaining insertion. Apart from a fixed factor, the coefficient relative to $e^{sn}r^k$ is bounded by
$$
          r^{-1}(n+4k)e^{-s n/2}(2\max p'_\xi)^{k-1}.
$$
It is uniformly bounded by $C_s/r$. A difference in $Y$ costs at most one further marked occurrence, a bounded factor times $|Y-Y'|$ for a path piece or raw insertion difference, and at most one more lost insertion. The path replacement uses the same ordinary projected path at both arguments. Telescoping leaves an upper bound $C_L r^{-2}(1+n+4k)^2 e^{-s n/2}(2\max p'_\xi)^{k-2}|Y-Y'|$ relative to the same coefficient. This proves (13). It also justifies the derivatives of the infinite sum by absolute convergence. If a tree link occurs in a word its exponential shift is zero and it is never differentiated.

## 6. Closing the classical induction

Choose a dyadic $L$ so large that (10) permits the indicated supremum bound and $16 C_1^3/L^2\le1/4$. Fix $s$ as in §§3–5. Take $M$ larger than twice the source constant in (9), increasing it for the initial groups of fewer than $a$ steps as below. Suppose $B\le M r^3$.

For $0\le t\le1$ solve the stationary equations with incoming correction $tR$. In the fixed point for $Y$ use the right side
$$
     (I-J_V[H]_V)Y - J_V E(Y)-t J_V\mathscr D_R(Y)                     \tag{14}
$$
with the reduced representations from §§3 and 5. The gradient at $X^0$ is zero on evaluation. By (6), (13), and the $C_L r$ bound on the first operator, this is a contraction on a ball of radius $M' r^2$, for $M'$ sufficiently large depending on $M,L,s$ and $r$ small enough. In detail its norm at zero is at most $C_{L,s} M r^2$, and its Lipschitz constant on that ball is at most $C_{L,s}(r+2M'r^2+M r)$. Require $M'r^2\le c_L r/2$. Its solution $Y_t$ has degree at least two, depends continuously on $t$ in the coefficient norm, and evaluates to the actual local stationary solution. The latter statement follows also from positivity of the perturbed real Hessian on a sufficiently small neighborhood, since the incoming Hessian at the evaluated fields has row and column sums $O_{s}(Mr)$ as in §2.2. All fine plaquettes here are strictly within the regular domain by (7), (10) and the near-identity branch of the plaquette scalar part. This branch is fixed by the uniform local comparisons with the pullback for small $r$.

At fixed real regular $V$, differentiate the stationary value in $t$. The field derivative contributes zero. The change between $t=0,1$ is therefore represented by the integral over $t$ of the substituted action $R(U(X^0+Y_t,V))$. Absolute summability allows coefficientwise integration, with norm at most $B/4$ by (12). Adding (9) gives
$$
   |\text{new correction}|_{s,r}\le C_L r^3+\tfrac14 M r^3\le M r^3, 
                   \qquad\deg(\text{new correction})\ge3 .            \tag{15}
$$
The radius and exponent on both sides of the induction are the same. The order of choices is important. First take $L$ from the uniform linear estimate. Then fix all auxiliary exponents and the final $s$ using this one group, then $M,M'$, then $r$. All smallness requirements on $r$ have positive right sides at that point. In particular (14) does not use a constant $M'$ that itself grows as $r$ decreases.

To start every residue class, for each of the finitely many depths $0\le h<a$ apply the unperturbed reference calculation with input $S_0^+$ and $h$ steps. For $h=0$ the discrepancy is zero. For the others §4.3 gives a series of order at least three with fixed bounds. Use the minimum of the finitely many auxiliary exponents and radii and increase $M$ before choosing $M'$ and the final $r$. Iterating (15) now constructs all $A_j$. None of the estimates assumes that the nonlinear classical action equals its quadratic approximation.

On evaluating the series at a field with $\delta(V)\le r$, any expression of degree at least one gains the ratio $\delta(V)/r$ over its norm bound. Thus (10) and the near-identity branch imply that the bottom field of a full group has plaquette chords at most $2\max p'_\xi\,\delta(V)\le\delta(V)/2$. All intermediate fields have chords bounded by $C_L\delta(V)$ by the closed errors of §3 and the perturbation bounds. The finite initial groups have their own fixed such bounds. Repeated solution gives an actual stationary history of value $A_j(V)$, with pin and curvature errors small throughout. Stationarity of the concatenation follows by differentiating the previous stationary value with respect to the joining field. The exponential expansions or the local implicit function theorem justify this on a smaller open regular set. At identity the Hessian is $Q_j$ by (2), since the corrections start in degree three. This proves the first two assertions of §1.
## 7. From the stationary construction to the absolute minimum

We first record a fixed-group consequence valid for every incoming series in (15). Extend it by the real cutoff in §2.2. For $\delta(V)\le r/8$ the solution of §6 is a global minimizer of the **group problem with this extended input**, unique in the tree coordinates. To prove it center at the solution. The bottom field is in the region where the cutoff is identically one, so the stationary equations are unchanged. The face and pin errors of the center at all levels are $O_L(r)$. The centered reference terms satisfy [the weighted lower bound (6)](WILSON_SYM27_POSITIVE.md#3-rough-fine-fields-around-a-prescribed-regular-output) there. That comparison only uses the local center errors after individual centering. It does not require stationarity of the reference terms separately. Specifically, use [the two-configuration recovery (5)](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack) for the Wilson portion and pin costs, and the summable second-order path bound of the positive construction for its other squares. The constants are uniform in the incoming depth at fixed $L$.

For the extended correction, Taylor integration on the real paths $U_e(t)=\exp(tZ_e)U_{*,e}$ bounds the centered action from below by $-C_{L,s}Mr\sum_e|Z_e|^2$. Indeed the absolute second derivatives have uniformly bounded row and column sums of that order by §2.2. This argument uses a global **real** estimate on the clipped terms. Take $r$ small compared with the positive fixed-group stability constant. Summing and using the true stationarity at the center gives a strictly positive quadratic lower bound for every nonzero principal-coordinate displacement $Z$, including fields with a zero polar average elsewhere. This proves the stated group minimum. It also works with the finite initial groups.

Now fix any depth. For $\delta(V)\le r/8$ the constructed history has cost at most $C_* S_W(V)$ by §2.2 and reference positivity and domination, with $C_*$ independent of depth. Any competing history of no larger cost obeys
$$
          S_W(U^0)+\kappa\sum_l W_l\le
                    \max(1,\kappa/\alpha) C_* S_W(V)
$$
for any fixed $\kappa>18$, where $W_l$ is the sum of pin prices before multiplying by the penalty. The factor on the right is paid once for the whole history. Apply [the all-depth energy estimate (1)](WILSON_SYM27_NOISE.md#1-a-bound-independent-of-the-number-of-steps) to every prefix on the full periodic lattices. For sufficiently small $\epsilon$ in (3) it gives
$$
                       S_W(U^l)\le C_{**} S_W(V)\quad\text{for all }l ,
$$
again independently of the number of levels. Choose $\epsilon$ so small that all these plaquette chords are below $r/8$. This argument handles $\alpha=18$ and also $4\le\alpha<18$ without using a strict gradient saving at the threshold.

For this competing history start at the initial group of fewer than $a$ steps. Its cost down to its chosen output is bounded below by the corresponding $A_h$. Inductively the accumulated cost up to the next group input is bounded below by $A_j$ there. That input is regular by the preceding energy bound, so the extended action equals $A_j$ there. Add the next group's actual pins and minimize over its fields with the extended input, which is legitimate for a lower bound. The fixed-group result gives $A_{j+a}$ at the prescribed group output. Continuing yields the lower bound $A_j(V)$ at the final depth of (1). Equality requires equality in every fixed-group comparison. The matching constructed history attains it, proving (3) and uniqueness modulo the simultaneous tree gauge.

This last argument is where a total-energy hypothesis enters. It would be invalid to infer a uniform bound on every intermediate maximum from a small final maximum alone by multiplying the total-energy estimate by the volume.

## 8. Consequences and remaining questions

On the regular domain the same word estimates give uniform control of the left Hessian of the correction in an exponential row and column norm by $C\delta(V)$ for $\delta(V)$ sufficiently below $r$. Indeed a second derivative opens at most two insertions, so at least one small face remains. The same argument bounds the gradient by $C\delta(V)^2$. Constants for higher derivatives may depend on the fixed radii. In particular the leading nonlinear discrepancy has a local extension with a small Hessian, independent of the number of previous classical steps.

This supplies a classical mechanism for the decay suggested by dimensional scaling in [Route D, Wave 18](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE18_CLOSING_UV_REENTRY_1_AND_2.md). It uses a whole group of arbitrary but fixed large size chosen using the curvature interpolation estimates. In that report the cutoff in (1.5)–(1.7) is a product over the entire lattice. Here each insertion has its own local cutoff on the real extension. The original series is used without any cutoff at the regular stationary solution.

For the quantum flow the following problems are distinct. The [saddle determinant](WILSON_SYM27_BETA.md) addresses the one-loop running coefficient. One still needs uniform control of the other fluctuation terms under reblocking. The regular stationary formula must be related to the actual weights of rough histories when the total energy is extensive. Finally the resulting law must be connected to a physical-scale gap estimate. Equations (1)–(3) do not imply those statements.
