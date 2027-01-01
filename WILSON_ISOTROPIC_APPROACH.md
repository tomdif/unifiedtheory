# Convergence of the full regular classical action

26 December 2026 · Proof for review · [Linear interpolation](WILSON_ISOTROPIC_CURVATURE.md) · [Whole-history series](WILSON_STATIONARY_WORDS.md) · [Stationary construction](WILSON_ISOTROPIC_SADDLES.md) · [Earlier quadratic method](WILSON_SYM27_ONE_LOOP.md)

## 1. Statement

Let $A_j$ be the actual regular classical actions of the isotropic Wilson stack with the fixed 79-path averages, precision 12 and $c=1/401$. This is the common-coefficient stationary elimination before any determinant term. We use translated actions on the cover periodized at evaluation. Statements about a word norm mean the existence of a representation in the [rooted word algebra](WILSON_STATIONARY_WORDS.md#1-result). Differences are taken as functions, so their representations need not be the formal differences of the initial representations. All estimates hold for fixed positive radii independent of the depth, after the stated fixed reductions. The actions are normalized to vanish at the flat field on the cover.

**Theorem.** There is a regular analytic action $A_\infty$, stationary under one further classical elimination, such that
$$
 \boxed{\displaystyle
  \|A_{j+1}-A_j\|_{\sigma,r}
       +\|A_j-A_\infty\|_{\sigma,r}\le C(j+1)4^{-j}.}                  \tag{1}
$$
It has unit marginal coefficient, meaning twice the $B^2$ coefficient in the action density at constant abelian plaquette angle $B$ in one plane. The limiting flat Hessian is exponentially local and the Hessians satisfy $\|K_j-K_\infty\|_\rho\le C4^{-j}$. The full nonlinear assertion applies on the common regular neighborhood, with fixed-order marked derivatives on smaller neighborhoods. The assertion for $A_\infty$ is a stationary fixed point on that domain. No global extension of this limit by a choice of clipping is part of the theorem.

We also prove the linear response estimate for **arbitrary zero-marginal sources**. A source $H$ is a gauge invariant real translated series of degree at least two with fixed positive radii, invariant in value under signed axis permutations. For a prefix from $i$ to $i+h$ with incoming $A_i$ denote its bottom minimizer at upper $V$ by $U_{i,h}(V)$. For zero marginal $H$ of source norm at most one,
$$
         \|H\circ U_{i,h}\|_{\sigma,r}\le C(h+1)4^{-h}.                \tag{2}
$$
A degree at least three gives $C4^{-h}$ by [the whole-history estimate (2)](WILSON_STATIONARY_WORDS.md#1-result). For (2) the radii $\sigma,r$ can be chosen using only the original source radii and the uniform classical data. The proof treats each new source at its original radii. Repeated radius decreases on an incoming term would not give the result.

## 2. Quadratic estimates at arbitrary length

Use the link Hessian $q$ of a zero-marginal source. We recall the linear reductions of [the one-loop calculation §4](WILSON_SYM27_ONE_LOOP.md#4-separating-the-quadratic-term). Shorten the two paths of a quadratic word, symmetrize and use the signed permutations. The ordinary face kernel has a scalar value at zero, which is exactly the marginal coefficient. Thus the link Hessian vanishes at least to third order if the marginal is zero. In midpoint frames full inversion makes the symbol even, so it vanishes to fourth order. The bounded exterior division gives a fixed linear lift $\mathcal L(q)$ with Hessian $q$, realized by the symmetrized transported quadratic form on imaginary faces with exponentially localized kernel $B(q)=O(|p|^2)$. Subtracting it leaves an action representable in degree at least three. The latter uses the [two-slot division and cube identity](WILSON_SYM27_CLASSICAL.md#43-vanishing-of-the-quadratic-discrepancy-in-words), which require zero Hessian and zero constant face kernel. All bounds are linear in the source norm with fixed exponent and radius margins. Choose the linear divisions consistently across indices.

For $n=2^h$, let $R_{i,h}$ here denote the link-to-curvature matrix on aliases at the bottom of this prefix for the flat problem. Use the unitary alias conventions of [the linear proof (8)](WILSON_ISOTROPIC_CURVATURE.md#3-curvature-at-one-specified-fine-origin):
$$
       R_{i,h;\ell}(q')=d(p_\ell)M_i(p_\ell)Q_\ell^\sharp K_{i+h}(q'),
                     \qquad p_\ell=(q'+2\pi\ell)/n.                   \tag{3}
$$
Here $q'$ is output momentum. For every coordinate $a$, with $g_a(p)=e^{ip_a}-1$, the array $Y_i=(g_a(p_\ell)R_{i,h;\ell})_\ell$ satisfies on a common strip
$$
                 \|Y_i\|_{2\to2}\le C/n,\qquad
                 Y_i(q')=O_h(|q'|^2)\text{ at }0 .                   \tag{4}
$$
For $\ell\ne0$ the multiplier $g_a d M_i$ is uniformly bounded by the pole estimate, even on this strip, and $\|(Q_\ell^\sharp)_\ell\|\le C/n$ by [the full current estimate](WILSON_CURRENT_SUBDIVISION.md#1-an-all-depth-estimate-on-the-full-link-space). The factor $K_{i+h}$ supplies the two zeros. For the principal alias the undifferenced $R$ in unitary coordinates is bounded by [the pole cancellation (9)](WILSON_ISOTROPIC_CURVATURE.md#3-curvature-at-one-specified-fine-origin) and vanishes at zero. Multiplying by the extra $g_a(q'/n)$ gives (4). For no steps use $R=d$.

Write $B(q)$ as a finite sum of $g_a^\sharp B_{ab}g_b$ with $B_{ab}$ uniformly bounded on a smaller strip. This uses the two zeros and the ordinary telescoping Laurent divisions of [the quadratic proof §5](WILSON_SYM27_ONE_LOOP.md#5-the-quadratic-transport-loses-two-powers-of-length), with the unit converting a forward to a reversed factor. Then (4) gives for **any two** incoming indices $i,l$
$$
       \big\|R_{i,h}^\sharp B(q)R_{l,h}\big\|_\rho
                   \le C 4^{-h}\|q\|_{\rho_0},                        \tag{5}
$$
and the new link symbol vanishes to order at least four. Here $B(q)$ acts diagonally on aliases at their actual fine momenta. Products are periodic by alias reindexing. The bound follows first in strip supremum and then in the exponential kernel norm by a contour shift, for any fixed starting exponent $\rho_0$ and a suitably smaller $\rho>0$. No roots of volume occur in (5) because the array coordinates are unitary.

**Exact difference of two Hessians.** Consider two flat problems with incoming $K_l,K_i$ and the same $h$ pins. For the bilinear form with upper arguments $v,w$ use as extensions the minimizing history of the $l$ problem on $v$ and that of the $i$ problem on $w$. In the first form the second extension may be changed freely by stationarity of the first. In the second form the first extension may be changed freely. Subtracting cancels all pins and leaves only the incoming difference. Thus
$$
           K_{l+h}-K_{i+h}
                    =R_{l,h}^\sharp (B_l-B_i)R_{i,h},                 \tag{6}
$$
where $K_i=d^\sharp(I+B_i)d$ uses the linear face lifts of [the interpolation theorem (1)](WILSON_ISOTROPIC_CURVATURE.md#1-results). Each $B_i$ is uniformly bounded at a fixed exponent with two zeros. Equation (5) applies equally using their uniform bound in place of $\|q\|_{\rho_0}$. Taking $i=0$ and arbitrary $l$ proves the claimed $O(4^{-h})$ Cauchy estimate in exponential norm. This improves the real-momentum estimate to the norm needed for the analytic actions.

## 3. Transport of a source

Let $q_h$ be the Hessian of $H\circ U_{i,h}$. The first derivative at identity vanishes. Therefore $q_h=R_{i,h}^\sharp B(q)R_{i,h}$ and $\|q_h\|_\rho\le C4^{-h}$ by (5). The symmetries of the stationary substitution on gauge invariant values follow by uniqueness and return to the tree chart. Put $H_h=\mathcal L(q_h)$ and let $\mathcal P_l$ act on actions by substitution of $U_{l,1}$. Then
$$
                      T_l=\mathcal P_{i+l} H_l-H_{l+1}
$$
has zero Hessian and zero marginal coefficient. The marginal follows from the second-order symbol of the Hessian, since the scalar value of the quadratic face kernel can be read on a transverse wave of small axial momentum. The actions are degree at least two and symmetric. One-step composition with the lift at fixed spare radii gives a source of norm $\le C4^{-l}$ at common auxiliary radii. Apply the quadratic reduction of §2 to this source to represent it in degree at least three at fixed smaller radii.

Now telescope, with composition in order of increasing level on successive outputs:
$$
 H\circ U_{i,h}=H_h+(H-H_0)\circ U_{i,h}
                      +\sum_{l=0}^{h-1} T_l\circ U_{i+l+1,h-l-1}.      \tag{7}
$$
This uses exact composition on gauge invariant actions, which follows for all these prefixes by the absolute minimum theorem at sufficiently small final radius. The sums over lower sites are already included in the action notation. By the whole-history series bound the last term costs at most
$$
                C\sum_{l<h}4^{-l}4^{-(h-l-1)}\le C' h4^{-h}.
$$
The other terms cost $C4^{-h}$, proving (2). This is where it helps to have a uniform coefficient bound for an entire history, in addition to a contraction for groups of fixed length.


## 4. An initial geometric bound for the nonlinear differences

Write $D_j=A_{j+1}-A_j$. We first show for some $\lambda<1/2$ that $\|D_j\|\le C\lambda^j$ at common positive radii. This step supplies a sufficiently small **squared** error for a sharp estimate by linearization. It does not presuppose convergence of the nonlinear actions.

Put $S_j=S_j^+$ for the positive references of [the saddle argument (3)](WILSON_ISOTROPIC_SADDLES.md#2-a-uniform-analytic-branch) and $H_j=S_{j+1}-S_j$ in this section. Use the same bounded linear choice for $B_j$ from $K_j-d^\sharp d$ at all depths. The strip estimate (6), followed by the fixed division, gives $B_{j+1}-B_j=O(4^{-j})$ in a common exponential norm. The square-root series for the positive extension has the same difference bound by telescoping powers on a common smaller strip. Thus $H_j$ has a word representation of degree at least two of size $C4^{-j}$ at fixed radii. Include the isolated first index by enlarging $C$. If one initially used different admissible lifts, one may choose this common linear family throughout the construction. The regular stationary values agree by uniqueness.

Choose one fixed large dyadic $L=2^a$. Consider a group of $a$ steps with the interpolated input
$$
                     (1-t)A_j+t A_{j+1},\qquad 0\le t\le1 .
$$
Both endpoint actions have uniform analytic data independent of $L$ by the already established stationary theorem. At identity the integrated Hessian is uniformly positive at fixed $L$ by comparison with the Wilson curl and the pins. Indeed the incoming Hessian is a convex combination with a common lower bound on curls. The fixed-group inverse is uniformly exponentially local. The stationary word construction then gives a regular group solution $U_t$ at fixed positive auxiliary radii depending on $L$, uniformly in $j,t$. Only local stationarity is needed at intermediate $t$. At $t=0,1$ it agrees with the corresponding true prefix solution for sufficiently small prescribed curvature. The input series used to construct $U_t$ are the original uniformly bounded ones, independently of all representations of differences below.

For sufficiently large $j$ depending on $L$, each bottom face at $U_t$ admits a representation with norm $\le C_0 r/L^2$, with **$C_0$ independent of $L$** after restricting $r$ and the exponent. Here is the justification. The flat interpolator at this fixed length differs from the one at $t=0$ by $O_L(4^{-j})$ uniformly on a small strip, by (6) and the fixed-group inverse identity. The difference of the link-to-face rows kills gradients. Divide this difference through curl at a fixed smaller exponent to obtain an extension of the difference of size $O_L(4^{-j})$. Add it to the particular $O(L^{-2})$ extension at $t=0$ in [the linear result (2)](WILSON_ISOTROPIC_CURVATURE.md#1-results). The one-slot comparison in the stationary word proof replaces the actual one-insertion row by this chosen extension, at cost $C_L r^2$. Now take $j$ large and $r$ small in that order. A common small exponent pays for the two transport paths. The constants at the finitely many earlier depths are immaterial here.

If a degree-three-or-higher action $R$ is given at the final chosen $\sigma,r$, the fixed-group substitution at every $U_t$ therefore satisfies
$$
                \|R\circ U_t\|_{\sigma,r}
                          \le (16 C_0^3/L^2)\|R\|_{\sigma,r}.          \tag{8}
$$
As in [the ordinary path compression](WILSON_ISOTROPIC_SADDLES.md#4-keeping-the-same-radii-through-the-iteration), paths of at most $L$ steps after projection can be shortened to length at most five by swaps. Each piece costs at most $e^{6\sigma}$ at small enough $r$. The product costs at most $e^{\sigma l/2}2^{k+1}$ for original length $l$ and $k$ insertions. Multiply by $(C_0/L^2)^k$ and sum over $L^4$ lower origins. This is the same-radius estimate (8).

We propagate **representations** of $D_j-H_j$ of degree at least three, starting with the differences of the original regular remainders. Differentiate the group stationary value in $t$ and integrate:
$$
 D_{j+a}-H_{j+a}=
      \int_0^1 (D_j-H_j)\circ U_t\,dt+
              \left(\int_0^1 H_j\circ U_t\,dt-H_{j+a}\right).         \tag{9}
$$
The first term uses (8). The term in parentheses has an independent estimate $C_L4^{-j}$ at fixed auxiliary radii **before** degree reduction, by the uniform stationary formulas and the reference differences. Its Hessian is zero: the whole left side and the first term have zero Hessian. It is invariant in value by the symmetries of the stationary problem, since the intermediate regular branch is unique in the local chart and the group has fixed size. Its scalar face kernel at zero vanishes by this symmetry and the zero Hessian. Apply §2 only to the term in parentheses to get a degree-three representation of the same order at fixed smaller radii. All operations can be taken continuous in $t$ when constructing the group solutions and the first integral, by the uniform contraction estimates. The representations of $D_j-H_j$ used in the first term need no new quadratic reduction.

Choose $L$ large enough that $16 C_0^3/L^2<1/L$ and then
$$
                    \max(1/4,(16 C_0^3/L^2)^{1/a})<\lambda<1/2 .
$$
Fix all auxiliary radii, take the lower threshold in $j$, and finally choose the common $\sigma,r$ for (8)–(9), decreasing $r$ last. Thus along each residue class the bounds $d_j$ of the resulting representations satisfy
$$
                 d_{j+a}\le (16 C_0^3/L^2)d_j+C_L4^{-j}.
$$
Iteration gives $d_j\le C\lambda^j$, with a finite adjustment for all initial indices. Adding $H_j$ gives the same bound for $D_j$.

## 5. Recovering the sharper rate

Apply the same stationary interpolation in $t$ now for **one** step, using the geometric bound just obtained. There is an identity
$$
            D_{j+1}=\mathcal P_j D_j+E_j,\qquad
                          \|E_j\|_{\sigma',r'}\le C\lambda^{2j}      \tag{10}
$$
at fixed smaller positive radii. Each $E_j$ is a symmetric, degree-at-least-two source of zero marginal coefficient.

For detail, start the implicit equations at the solution $X_0$ for input $A_j$. The perturbing gradient of $D_j$ has word norm at most $C\lambda^j b$ in degree at least one on a ball of shifts of size $C' b$, for sufficiently small fixed $b$. Use the spare exponent and radius on the geometric representation from §4. The once and twice marked bounds cost at most fixed constants after that reduction. The linearized inverse of the unperturbed equations is uniformly bounded in the two-endpoint algebra by the one-step argument of [the analytic Green proof §2](WILSON_ANALYTIC_GREENS.md#2-two-endpoint-series-for-the-tangent-maps). Subtract the equation at $X_0$ and invert its linear part. The remaining Lipschitz constant on a ball of radius $C''\lambda^j b$ is $O(\lambda^j + C''\lambda^j b)$ by the same bounds for the first two derivatives and the unperturbed analytic majorant. For large $j$ this gives a representation of $X_t-X_0$ of size $C\lambda^j b$ starting in degree one. On evaluating $D_j$ at the two solutions its difference therefore costs $C\lambda^{2j} b^2$ by one more marking, with the same fixed spare weights. Integration over $t$ is exactly the remainder in (10). The finitely many small $j$ can use their original series and a larger constant. Marginality is zero since $D_j$ has zero marginal and its transported quadratic form vanishes to fourth order by (5). Invariance follows from the stationary substitutions.

Unroll (10) and apply (2) to the initial difference and to each of the independent errors. With one common choice of output radii this gives
$$
 \begin{aligned}
     \|D_j\|_{\sigma,r}
       &\le C(j+1)4^{-j}+
             C\sum_{l<j}(j-l)4^{-(j-1-l)}\lambda^{2l}\\
       &\le C'(j+1)4^{-j},
 \end{aligned}
$$
since $4\lambda^2<1$. The absolutely summable series of these representations defines $A_\infty=A_0+\sum_{j\ge0}D_j$ and gives (1). Evaluation, fixed-order marking and the flat quadratic calculation commute with this convergence on smaller domains. The one-step stationary problem at the limiting input has the same uniform flat lower bound and a regular solution by the same implicit construction. By continuity of that construction in the incoming action, its value is $\lim_j A_{j+1}=A_\infty$. Its marginal coefficient is one.

Nothing here concerns the logarithm of the fluctuating integral. The rate in (1) compares two **classical** reference actions. It does not put the iterated quantum action into the basin of the strong-coupling transfer theorem.

