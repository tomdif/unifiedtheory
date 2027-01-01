# Uniform control of the remaining one-loop interaction

23 December 2026 · Research proof for review · [Running coefficient](WILSON_SYM27_BETA.md) · [Regular stationary actions](WILSON_SYM27_CLASSICAL.md) · [Curvature interpolation](WILSON_SYM27_CUBIC.md) · [Fixed-depth integral](WILSON_SYM27_INTEGRAL.md)

## 1. Statement and the two choices of pin strength

Start with the Wilson action, sym27 polar pins and $4\le\alpha<\infty$ as in [the classical calculation](WILSON_SYM27_CLASSICAL.md#1-statement). We work on the regular branch with the complete nonlinear stationary histories. Denote by $U_{j,h}(V)$ the input field of a stationary group of $h$ steps with incoming action $A_j$ and prescribed output $V$, in tree coordinates. Thus $U_{j,0}(V)=V$. Set
$$
        B_j(V)=S_W(U_{0,j}(V)).
$$
This symbol denotes a scalar action and is unrelated to the polar average on links. In particular $B_0=A_0=S_W$. It is the derivative of the stationary cost with respect to the **bottom** Wilson coefficient if all pin coefficients are held fixed, by stationarity. In contrast $A_j$ includes all stationary pin prices.

Let $\mathcal H_j(V)$ be the full tree-slice Hessian of the depth-$j$ constrained history with the common leading coefficient removed. Define $\mathcal D_j=\tfrac12\log\det\mathcal H_j$. Constants independent of $V$ will be subtracted. The proposed result for a torus of $M$ final sites with shortest side $m$ and for sufficiently small maximum output curvature is
$$
 \boxed{\begin{aligned}
   \mathcal D_j(V)-\mathcal D_j(1)
      &=\lambda_j B_j(V)+E_j(V)+W_j(V),\\
   \lambda_j&=-\frac{11}{3\pi^2}\,j\log 2+2(c_0-c_j),\\
   |W_j(V)|&\le C M e^{-c m}.
 \end{aligned}}                                                       \tag{1}
$$
Here $c_i$ are the bounded constants of [the gauge comparison](WILSON_SYM27_BETA.md#1-what-is-being-computed). The bound for $W_j$ concerns the value. It includes the winding terms of the actual finite-volume determinants, with no assumption of small torus holonomies.

Both $E_j$ and $B_j-A_j$ are uniformly bounded local interactions with vanishing marginal quadratic coefficient, in the following precise sense. On the cover, periodized after the construction, each has a representation
$$
        \mathcal L(q_j)+R_j,\qquad
        \|q_j\|_\rho\le C,\quad q_j(p)=O(|p|^4),\qquad
        |R_j|_{s,r}\le C r^3,\quad \deg R_j\ge3,                        \tag{2}
$$
where the two families have separate $q_j,R_j$. The linear lift $\mathcal L$ of the flat link Hessian is a uniformly exponentially localized quadratic expression in parallel transported face insertions. The norm on $q$ is the exponential sum over the cover, and $|\cdot|_{s,r}$ the [word norm](WILSON_SYM27_CLASSICAL.md#2-algebra-of-closed-paths-with-insertions) per translated base. Constants, radii and decay rates are independent of the depth, periods and field on a common sufficiently small regular set. Large enough final periods suffice if one uses the [classical local minimum theorem](WILSON_SYM27_CLASSICAL_LOCAL.md). The assertions also have a germ interpretation based only on stationary elimination.

The distinction between the two actions in (1) matters. With a **common bare** penalty $b\alpha$ at every step, replacing $B_j$ by $A_j$ in (1) creates the additional term $\lambda_j(B_j-A_j)$. The bound (2) for $B_j-A_j$ does not control this term uniformly in $j$. With a **running** pin strength $b_i\alpha$ at step $i\to i+1$, take at one loop
$$
             b_i=b+\lambda_i,\qquad \lambda_0=0 .
$$
At fixed depth this is an expansion as $b\to\infty$ and makes the additional price $\lambda_i$ times the elementary stationary pin action at that step. The bulk one-loop formula in the running convention is
$$
        (b+\lambda_j) A_j(V)+E_j^{\rm run}(V),                         \tag{3}
$$
up to constants, with $E_j^{\rm run}$ again satisfying (2) and with the same winding error. The one-loop formulas are statements about coefficients. They do not treat $b+\lambda_i$ as large at the crossover, or sum the errors of a finite-$b$ saddle expansion there.

The proof is in three parts. We show that each new determinant contributes a uniformly local source. We prove an exponential bound for transporting a source with no marginal component through arbitrary numbers of stationary steps. We then assemble the recursion with the incoming term included.

## 2. Regularity and composition

Use a fixed large group of $a$ steps, $L=2^a$, and the common bounds of [the classical construction, §§5–6](WILSON_SYM27_CLASSICAL.md#5-substitution-of-an-arbitrary-incoming-series). A full group has fine curvature at most half the maximum at its output, and the intermediate maxima are at most a fixed multiple of that output maximum. These facts are uniform in the incoming depth. They apply to the finite shorter groups with the half factor replaced by a fixed constant. At any sufficiently regular final field the complete stationary history can therefore be used in every calculation below by first reducing the final radius by a fixed factor. The scales do not require successive reductions of the final radius.

We record why stationary subgroups can be used consistently. Concatenation solves the stationary equations since the derivative of the minimized value is the output derivative of the group cost. At a sufficiently regular prescribed endpoint a minimizing prefix is unique up to gauge by [the local comparison](WILSON_SYM27_CLASSICAL_LOCAL.md). For fixed length a group with $A_j$ at its input has the same local uniqueness and exponential bounds as the reference calculation, uniformly in $j$. For the latter assertion replace $A_j$ by its expansion $S_j^++R_j$ of the classical proof. In a fixed group the incoming series can be composed at auxiliary radii and exponent small compared with the **input** ones. A fine insertion costs $C_L(r'+|X|)$ on such a ball of radius $r'$ and its derivative is bounded, by the pullback construction. An ordinary path of length $n$ costs at most $\exp((s'+|X|)n)$. The two spare weights absorb the differentiated counts $n+4k$ and their fixed powers. The incoming term starts in degree three, so its gradient is quadratic and its Hessian vanishes at the flat field. The argument of §§3 and 6 of that proof applies with these radii. Uniformly for finitely many lengths, the regular stationary values agree with those of the longer history by uniqueness. To see the identification at the minimum, start the prefix at the proposed regular input and concatenate its optimizer with the group's optimizer. For the reverse inequality take the full minimizing history. Its prefix endpoint is regular by the complete history construction. The extended group minimum is global for that regular prescribed group output by the same centered comparison as in §7 there. Both directions use the true input action at these regular points. If only germs are desired, use fixed-depth stationary uniqueness instead.

Consequently in compositions of gauge-invariant actions one has
$$
         U_{j,h+k}(V)\simeq U_{j,h}(U_{j+h,k}(V)),                    \tag{4}
$$
where $\simeq$ means equality up to the induced tree gauge. The flat derivatives on curls are given by the exact linear interpolation of [the cubic calculation](WILSON_SYM27_CUBIC.md#2-interpolation-of-curvatures). The constant abelian flux history takes an angle $B$ on the output to $B/4^h$ on the input by [the gauge comparison, §2](WILSON_SYM27_BETA.md#2-stationary-background-and-hessians).

## 3. One new determinant as a local action

For one step with input $A_i$ put $K_i(V)$ equal to the tree-slice fine Hessian at its regular solution in **left exponential coordinates at that solution**, with $V$ held fixed. This coordinate convention avoids adding a spurious Haar term. The following decomposition is uniform in $i$:
$$
    \tfrac12\log\det K_i(V)-\tfrac12\log\det K_i(1)
             =D_i(V)+w_i(V),\qquad |w_i(V)|\le CM e^{-cm}.             \tag{5}
$$
Here $D_i$ has a uniformly bounded word expansion of degree at least two with some common exponent and radius. Its value is zero at flat fields on the cover. It is invariant under the signed lattice symmetries as a periodized action. The coefficient $[B^2]$ of its constant-field density is $d_i$ in [the running calculation, (1)](WILSON_SYM27_BETA.md#1-what-is-being-computed).

### 3.1 An operator expansion with two endpoints

Use rooted frames on the coarse cells and quaternion coordinates. A two-endpoint expression from a link species based at $y$ to one based at $x$ is a sum of maps
$$
                 X\ \longmapsto\ A X B
$$
for imaginary $X$ at $y$, with $A$ an open word from $x$ to $y$ and $B$ one from $y$ to $x$. The whole expression is taken with imaginary range. Imaginary projection replaces the two words by a pair of terms since $\overline{A X B}=-\bar B X\bar A$. Endpoints and displacements are on the cover. Charge both ordinary lengths and all insertions, with row and column sums over the displacement and the finitely many species, using a small common exponent and radius. Take the maximum of those two sums. One may use the full operator family of expressions with imaginary range by retaining projections explicitly. In composing, expand any interior projection once, at no increase of the absolute coefficient norm. Concatenation of the left paths and of the reversed-order right paths then proves the product bound.

The Hessian is represented this way. Apply two link variations to the local products and the incoming word expressions as in §2.2 of the classical proof. In a real part rotate the first test vector to the front. The other test vector appears in a word between paths from and to its frame. The symmetric second derivative of a single exponential at zero is the average of the two orders, covered by the same rule. The derivatives of the polar normalization are convergent scalar series on the regular solution. Real parts may be absorbed by $(W+\bar W)/2$. Uniform absolute estimates follow from §2 above with two marked occurrences. An extra exponential in the distance between endpoints can be retained by taking a smaller exponent if necessary.

For $0\le t\le1$ let $H_t=I+t(K_i-I)$ and $H_t^0$ its flat matrix. The latter is uniformly positive, with exponential inverse uniformly in $t,i$. Write $[H_t^0]_V$ for its lift by shortest conjugations. One has
$$
   H_t=[H_t^0]_V+O(r'),\qquad
   [ (H_t^0)^{-1}]_V H_t=I+O(r'),                                    \tag{6}
$$
in the expression norm at small auxiliary radius $r'$, where the errors have degree at least one. Indeed degree-zero terms are pairs of ordinary paths. Replace them by chosen mutually inverse shortest paths between the endpoints, using the [telescoped path difference](WILSON_SYM27_CLASSICAL.md#21-a-change-of-routes) and a spare exponent. What remains is the flat matrix since at identity every path transports trivially. For the product of lifts apply the same rule to the joined paths. The errors are summable including the polynomial costs of route changes. Choose $r'$ so the second error has norm less than $1/2$. The Neumann series times the lifted inverse now represents $H_t^{-1}$. The same proof on the other side or positivity after evaluation identifies it with the true inverse. This construction commutes with periodization for periodic $V$ before taking the trace.

### 3.2 Trace and winding terms

Use
$$
           \tfrac12\log\det K_i=\tfrac12\int_0^1
                         \operatorname{Tr}\{H_t^{-1}(K_i-I)\}\,dt .
$$
For paths between identified endpoints the trace on the imaginary quaternions, after projection there, is
$$
                     4\operatorname{Re}A\,\operatorname{Re}B
                                        -\operatorname{Re}(AB).       \tag{7}
$$
Indeed the trace of left and right multiplication on the four real coordinates is $4\operatorname{Re}A\,\operatorname{Re}B$ by testing the quaternion basis. Subtract the scalar diagonal entry. The factor of four here comes from the real quaternion dimension, independently of the lattice dimension.

For a diagonal term with zero **cover** displacement each of $A,B$ is a closed word at the same base. Expand the two real parts in (7) as a sum of single real parts, with total cost bounded by a fixed factor. At nonzero period displacement the paths must each travel at least $m$ ordinary steps on the cover. The absolute expression bound thus gives $C M e^{-cm}$ for the total of the other terms, including the value at identity. This accounts for $w_i$ in (5). In particular possible nontrivial holonomies in a flat periodic field have not been discarded without an error bound.

For cover displacement zero subtract the constant at identity. An ordinary closed path $A$ then uses the rule
$$
        \operatorname{Re} A-1=-\tfrac12\operatorname{Re}
                                       ((\bar A-1)(A-1)).
$$
Use the telescoped difference to convert each factor to degree at least one. A one-insertion trace can be rotated to $\operatorname{Re}(F A)$, then use $\operatorname{Re} F=0$ and convert $A-1$ in the same way. A fixed shrink of the exponent absorbs the doubled path length and the polynomial costs. Higher terms already have degree at least two. This proves the asserted uniform series bound.

For symmetry, the **full** finite determinant at the stationary point is unchanged by a signed permutation with periods transformed. The tree slice has Haar base measure, and the change to a different tree is measure preserving on the quotient. More explicitly the two tree coordinate systems result from integrating the same product Haar along the rooted gauge orbits, with unit density for the eliminated variables. At a stationary point the two Hessians are congruent, and in centered left coordinates the absolute Jacobian between the free variables is one. Hence the logarithm is unchanged. To transfer this assertion to $D_i$, repeat any fixed regular periodic field in each direction $n$ times. The cover term is repeated $n^4$ times exactly, and the errors per site are $O(e^{-c n m})$. Divide by the repetition count and let $n$ grow. The equality is therefore exact for the periodized cover term. One may symmetrize its series before any subsequent reduction. Finally (6)–(7) at constant flux give the phased trace per site of the positive interpolation in [the running calculation, §3](WILSON_SYM27_BETA.md#3-traces-with-magnetic-translations). Thus the density coefficient is indeed $d_i$.

## 4. Separating the quadratic term

A source will mean a real gauge-invariant translated action on the cover, periodized as above, with uniformly bounded words of degree at least two, invariant in value under signed permutations. Its marginal coefficient is **twice** the coefficient of $B^2$ in its density at the constant abelian field.

Rotate the degree-two words to the first insertion and change routes to shortest and inverse paths by [the classical proof, §4.3](WILSON_SYM27_CLASSICAL.md#43-vanishing-of-the-quadratic-discrepancy-in-words). After symmetrization this gives
$$
                     \tfrac12\langle F,[K]_V F\rangle
$$
plus terms of degree at least three. The ordinary symbol $K$ is self-adjoint, exponentially localized, and its value at zero momentum is a scalar by the signed permutations. At constant flux the nonzero face vectors are parallel to $\mathbf i$ and transported unchanged. The coefficient of $B^2$ in the density of this expression is half the scalar, and the cubic terms contribute zero. Thus for a source of zero marginal coefficient the flat Hessian
$$
                   q=d^* K d
$$
is $O(|p|^4)$. In detail $K(0)=0$ first gives order three. In midpoint link frames inversion of all four axes acts by $-I$ and replaces $p$ by $-p$, so the symbol in those frames is even. The change of frame is analytic near zero and preserves this improved vanishing order in starting-vertex coordinates. The same reasoning applies when a source is obtained by subtracting its marginal coefficient times another action of unit marginal coefficient.

Choose a canonical linear lift $\mathcal L(q)$ as follows. Use the [two-curl division](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders) to write
$$
                q=d^* K(q)d,\qquad K(q)=O(|p|^2).
$$
The kernel has an exponential sum norm at a fixed smaller exponent bounded by $C_\rho\|q\|_\rho$. Lift by shortest conjugations in the displayed face square, with signed coefficients allowed, and symmetrize. The flat Hessian remains $q$. The lift has zero marginal coefficient. Subtract it from the source. The difference has vanishing Hessian and vanishing scalar in the quadratic face kernel, hence the [two-slot division and cube identity](WILSON_SYM27_CLASSICAL.md#43-vanishing-of-the-quadratic-discrepancy-in-words) represent it by words of degree at least three with a uniform bound after fixed exponent and radius reductions. All these bounds are linear in the source bound. Only independent new sources and chosen lifts require such reductions.

## 5. The quadratic transport loses two powers of length

Write $T_{j,h}$ for the linear interpolation from output links to input links at flat background, in the quotient by fine gradients. If $q$ is a translation-invariant link Hessian as in §4 with $\|q\|_{\rho_0}\le1$, define $q'$ on output links by the quadratic form $T_{j,h}^*q T_{j,h}$, including all fine sites per coarse cell. For some $\rho>0$ independent of $h,j$,
$$
            q'(k)=O(|k|^4),\qquad
            \boxed{\displaystyle\|q'\|_\rho\le C_{\rho_0}\,4^{-h}.}   \tag{8}
$$
The starting exponent $\rho_0$ is fixed here, and the bound covers **all** lengths $L=2^h$ in a single application.

First divide $q=d^*K(q)d$ as above. Since $K(q)$ vanishes to order at least two in Laurent coordinates near one, it has a representation
$$
          K(q)=\sum_{a,b}\nabla_a^* K_{ab}\nabla_b,\qquad
          \sum_{a,b}\|K_{ab}\|_{\rho_1}\le C_{\rho_0}                   \tag{9}
$$
for a fixed $\rho_1>0$, where $\nabla_i$ is an ordinary fine-site difference on face components. Indeed subtract the value at one in each successive variable and use the difference quotient $T_i$ of the exterior homotopy. Each quotient vanishes at one since the initial first derivatives vanish. Repeat once on each quotient. This gives two factors $z_a-1,z_b-1$ with bounded analytic coefficients on a smaller product of annuli. The adjoint difference on the first leg only requires the Laurent unit $-z_a$. Shift contours to obtain the stated norm.

Let $W_\xi(k)$ be the analytic link-to-fine-face symbol of [the curvature interpolation, §2.4](WILSON_SYM27_CUBIC.md#24-local-estimates-inside-the-whole-cell), $0\le\xi_i<L$. Use the **full** cell difference $Y_{a,\xi}(k)$ of $W$, including the multiplier $e^{ik_a}$ on wrapping to the next cell. Then on a fixed strip
$$
          \left(\sum_{\xi}\|Y_{a,\xi}(k)\|^2\right)^{1/2}\le C/L,
                     \qquad Y_{a,\xi}(k)=O_L(|k|^2).                 \tag{10}
$$
For the first bound (7)–(8) there estimate all aliases after multiplication by $e^{i p_{\ell,a}}-1$, including the low alias. A wrapped step acts by exactly this same multiplier since $e^{i L p_{\ell,a}}=e^{i k_a}$. Cell Parseval for the plane-wave sum, with $e^{ik\cdot\xi/L}$ uniformly bounded, costs $L^2$, giving (10). For the second bound the low alias vanishes once at zero by (8) there, and the difference multiplies it by a second zero. Every other alias already has the quadratic factor $Q_{j+h}(k)$, with the remaining terms regular at zero for each $L$. No uniform Taylor bound for a single such high alias is needed. The $h=0$ case also follows directly.

Use analytic transposes at $-k$ for the left factors. For an offset $u$ in (9) and $\xi+u=Lz+\eta$ with $\eta$ in the cell, the term in the output symbol is
$$
          \sum_\xi Y_{a,\xi}(-k)^\top K_{ab}(u)
                        e^{ik\cdot z}Y_{b,\eta}(k).
$$
The map $\xi\mapsto\eta$ is a permutation and $|z|_1\le4+|u|_1/L$. By (10) and Cauchy–Schwarz this has norm at most
$C L^{-2}\|K_{ab}(u)\|e^{\epsilon(4+|u|_1/L)}$
at imaginary parts at most $\epsilon$. Take a fixed strip with $\epsilon<\rho_1$, sum, and shift contours once more. Both assertions of (8) follow. In particular no homotopy commuting with a wrapped cell difference is assumed.

## 6. Transport of a complete source

Let $H$ be a single source as in §4, with zero marginal coefficient and norm bounded by one at fixed initial radii. Consider
$$
                  H^{(h)}(V)=H(U_{j,h}(V)).
$$
There exist fixed $\rho,s,r>0$, $C<\infty$, $\gamma<1$ independent of $j,h$ such that
$$
 \boxed{\begin{aligned}
       H^{(h)}&=\mathcal L(q_h)+R_h,\\
       \|q_h\|_\rho&\le C4^{-h},\quad q_h(k)=O(|k|^4),\\
       \deg R_h&\ge3,\quad |R_h|_{s,r}\le C r^3\gamma^h .
 \end{aligned}}                                                       \tag{11}
$$
The exponents on the conclusion side are chosen once from the initial source class and the fixed classical data. In particular they do not shrink with $h$.

The gradient of the source is zero at the trivial field, and flat fields in a classical stationary history have zero fine curvature. In a tree chart at the identity all links in that history are identity. Hence $q_h$, the Hessian of the transported source, is exactly the transport in (8). It annihilates coarse gradients. This supplies the exponent and constant in the quadratic bound **directly from the original source**, even at very large $h$. Its lift $\mathcal L(q_h)$ is therefore available at a uniform exponent. For $h<a$ use the fixed-group bounds of §2 to compose the original source with the minimizing fields. The result starts with two insertions and has zero marginal coefficient by the constant flux rule in (4). Its symmetry follows from equivariance of the regular branch. Subtract $\mathcal L(q_h)$ and reduce the difference to degree at least three as in §4. This initializes finitely many residue classes.

For a full group set $U=U_{j+h,a}$. By (4) the identity for the next remainder is
$$
    R_{h+a}=R_h(U)+
            \big\{\mathcal L(q_h)(U)-\mathcal L(q_{h+a})\big\}.        \tag{12}
$$
The term in braces is a uniform source of size $O(4^{-h})$ at some fixed auxiliary radii. Only the lifts are being composed in this assertion, so §2 applies with a fixed margin. Its flat Hessian is zero by the group composition. It also has zero marginal coefficient, either by the flux rule or the symmetry argument of §4. Apply the quadratic reduction to it alone to obtain a degree-three-or-higher representation with norm $\le C4^{-h}r^3$ after fixed reductions. The factor $r^3$ follows by restricting a degree-three expression from a fixed auxiliary radius to a smaller one.

For the first term in (12) use [the classical substitution estimate (12)](WILSON_SYM27_CLASSICAL.md#52-summation-and-variation-bounds). That estimate applies to arbitrary incoming words of degree at least three at the very same $s,r$. Here the stationary solution is that of $A_{j+h}$, obtained by adding the uniformly quadratic shift of the classical induction. Its fine faces have precisely the required upper profile. At smaller radii that shift remains quadratic with a uniform bound by restricting its original series. Choose the final exponent small enough for all the preceding fixed source reductions, then the final radius small enough for long path compression and the profile. Thus
$$
                |R_{h+a}|_{s,r}\le\tfrac14 |R_h|_{s,r}
                                               +C4^{-h}r^3 .
$$
This proves (11), for example with $\gamma=2^{-1/a}$. The equality holds as actions on the common regular set by the fine curvature contraction for each full group. Since the symmetries were only used for independent sources, no repeated symmetrization with a loss of radius acts on $R_h$.

In particular any history of new zero-marginal sources with uniformly bounded initial data contributes a sum bounded as in (2), simply by adding (11) over their ages. One can also multiply the initial bounds by arbitrary numbers. The resulting bounds are convolutions with a decaying geometric sequence. This last form is useful for a varying coefficient of a small regular interaction.

## 7. Assembling the two recursions

Let $\mathcal P_i H=H\circ U_{i,1}$. For the stationary pin price $J_i$ of that step we have
$$
          A_{i+1}=\mathcal P_i A_i+J_i,\qquad
          B_{i+1}=\mathcal P_i B_i,\qquad
          J_i=\tfrac\alpha2\sum_e
                 |B_e(U_{i,1}(V))-V_e|^2 .                            \tag{13}
$$
Here $B_e$ is the polar rule. Each $J_i$ is a new bounded local source of degree at least two by §2 and the pin error expansion. Its marginal coefficient is zero since the error vanishes identically at small uniform flux. Thus
$$
           B_{i+1}-A_{i+1}=\mathcal P_i(B_i-A_i)-J_i
$$
and (11) proves (2) for $B_j-A_j$. Both $A_j$ and $B_j$ have unit marginal coefficient, by the original Wilson action, the flux history and (13). In particular $B_j$ has a uniform word bound of degree at least two. In writing the Wilson component of the reference in words use $1-\sqrt{1+F_p^2}$ for each near-identity plaquette.

Write $F_i$ for the sum of the bulk terms of the first $i$ determinants, with $F_0=0$. The actual stationary determinant factors by Schur elimination. Indeed in the simultaneous tree gauge, first eliminate every free variable below the last step. The determinant from these variables is evaluated at the stationary remaining fine field, and the remaining Hessian is the Hessian of $A_i$ plus the last pin, restricted to its tree slice. The substitution has unit triangular Jacobian, and all first derivatives in integrated variables vanish. If an intermediate gauge transformation is required, it preserves the tree-slice determinant as in §3. Thus
$$
         F_{i+1}=\mathcal P_i F_i+D_i,\qquad
         \lambda_{i+1}=\lambda_i+2d_i.                                \tag{14}
$$
The second identity uses the unit weight of the marginal coefficient under $\mathcal P_i$. It also follows directly by evaluating the first identity at constant flux. In particular the constant parts subtracted at identity are transported with their site counts. Formula (2) of [the running calculation](WILSON_SYM27_BETA.md#1-what-is-being-computed) gives the value of $\lambda_j$ in (1).

For fixed pin coefficients put $E_i=F_i-\lambda_i B_i$. Then
$$
             E_{i+1}=\mathcal P_i E_i+(D_i-2d_i B_{i+1}).              \tag{15}
$$
Each fresh term in parentheses is uniformly bounded at fixed radii and has zero marginal coefficient. The numbers $d_i$ are bounded by the determinant expansion alone. Hence (11) proves (2) for $E_i$. This uses (11) twice with potentially different **fixed** source classes. The first use controls the actions $B_i-A_i$, and then the independent sources in (15) form the second class. There is no circular choice of radii.

For the running pin convention the total bulk order-one term obeys instead
$$
       F^{\rm run}_{i+1}=\mathcal P_i F^{\rm run}_i+D_i+\lambda_i J_i .
$$
At any fixed depth this follows by differentiating the stationary value in the pin coefficients. A change of order one in a coefficient of size $b$ affects the logarithm of the Hessian only at the next order. Normalizations of probability pins produce field-independent factors since their centers have unit norm. Now set $E^{\rm run}_i=F^{\rm run}_i-\lambda_i A_i$. Equations (13)–(14) give
$$
          E^{\rm run}_{i+1}=\mathcal P_i E^{\rm run}_i+
                                      (D_i-2d_i A_{i+1}).             \tag{16}
$$
Again (11) gives (2). This proves the bulk part of (3). Notice that discarding $\mathcal P_i F_i$ in (14) would lose the entire scale sum, and replacing it by a difference of values at the pullback and the stationary field would omit its pullback value.

A determinant of age $h$ in the final history was formed on a torus of $16^h M$ sites with shortest side $2^h m$. Its finite-volume error in (5) is evaluated at the prescribed stationary field at that level. By §2 these fields are uniformly regular when the final maximum curvature is sufficiently small. Summing the value bounds gives
$$
             \sum_{h=0}^{j-1} C M 16^h e^{-c 2^h m}
                                      \le C' M e^{-c' m}
$$
for $m\ge1$, independent of $j$. This proves the remaining part of (1). The same bound applies to the running convention at order one.

## 8. Consequences and limitations

Terms of the form (2) have gradient and Hessian estimates with a fixed exponential weight. For the cubic remainder these are $O(\delta^2)$ and $O(\delta)$ on sufficiently small real curvature, respectively, by the [marked-word estimates](WILSON_SYM27_CLASSICAL.md#22-link-derivatives). The quadratic lift has gradient $O(\delta)$ and Hessian equal to the transported $q$ up to $O(\delta)$ in the same type of norm. This follows by changing routes in the differentiated paths, opening at most two insertions. These estimates concern the bulk interaction.

In the running convention (16) separates the candidate renormalized action into the leading classical coefficient and a bounded order-one interaction of vanishing marginal coefficient. It is important that the **action norm** of the lift need not be small at all momenta. The gain in (8) comes from the stationary interpolation of fine differences. Bounds just at $p=0$ would not imply (8).

Three issues remain distinct from this one-loop result.

* A genuine evaluation of the quantum recursion at finite $b_i$ must carry the incoming interaction through a fluctuation **integral**. The leading stationary substitution alone is inadequate for the full recursion. Control of new sources, including their local higher-order parts and the marginal drift beyond one loop, is required.
* Rough histories and finite-volume effects have to be handled at the same time. Even an exponentially small density error can be extensive. The bound on $W_j$ is useful on specified shapes and is not a derivative estimate.
* There is no implication here that a fixed blocked lattice at a specified physical scale is near a Wilson law, or that its long-time correlations are gapped. That implication needs a further argument and ultimately a continuum construction.
