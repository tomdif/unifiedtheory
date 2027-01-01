# Curvature decay of the nonlinear isotropic stationary history

26 December 2026 · Proof for review · [Linear interpolation](WILSON_ISOTROPIC_CURVATURE.md) · [Current subdivision](WILSON_CURRENT_SUBDIVISION.md) · [Closed-path method](WILSON_SYM27_CLASSICAL.md)

## 1. Statement and scope

This addresses the curvature estimate (1W.6) in [Route A MH1W](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1W_SUNIFORM_CURVED_NEUMANN_AND_G1VAR_DERIVATIVES.md). Work with the four-dimensional $SU(2)$ Wilson input. At each step take the same purely transverse isotropic 79 paths, precision 12, $c=1/401$, and the **classical** price of the normalized observations. With $t=|M|$ the norm of the quaternion mean, $B=M/t$, put
$$
  m(t)=12t/\sqrt{c+(1-c)t^2},\qquad
  \Phi_s=S_W(U^0)+\sum_{l=1}^s\sum_e
                     m(t_{l,e})(1-U^l_e\cdot B_{l,e}),\qquad U^s=V.    \tag{1}
$$
Each pin price is zero at $t=0$ by continuity. Let $\delta(U)=\max_p|1-U_p|$ and $F(U)=\operatorname{Im} U_p$ in positive face orientations.

**Theorem.** There are constants $C,\delta_*>0$ independent of depth and volume. If $\delta(V)\le\delta_*$ there is a regular stationary history in the simultaneous cell tree gauge with
$$
 \boxed{\displaystyle
     \delta(U^j_*)\le C\,4^{-(s-j)}\delta(V),\qquad 0\le j\le s .}      \tag{2}
$$
It is a strict local minimum in the integrated variables in that gauge. Its value $A_s(V)$ is a gauge invariant, exponentially local analytic action in the sense specified in §2. No bound on the total energy of $V$, the size of a global link gauge, or the variation of its plaquette errors is imposed.

We first construct the branch. A separate comparison is needed to rule out lower minima with rough fields. This distinction matters because the normalized pin loses all its directional stiffness when its mean vanishes. The result is for common tree-level weights throughout. It gives no integration over fluctuations. Even (2) does not imply a small global **ordinary matrix difference** from the identity-background Hessian in a fixed trivialization, as discussed in §6.

## 2. A uniform analytic branch

Use the linear precisions $K_j$ and face kernels $B_j$ of [the interpolation theorem (1)](WILSON_ISOTROPIC_CURVATURE.md). The following gives the exact application of the earlier word construction with this input and these different pins. We include details of the degree and size estimates since the size of the exponent in (2) cannot be deduced from an arbitrary contraction factor.

**Positive reference.** For $j\ge1$ choose
$$
          T_j=(I+B_j+C_* d_2^*d_2-I/8)^{1/2},\qquad
 S_j^+=S_W/8+\tfrac12\|[T_j]_U F(U)\|_2^2 .                            \tag{3}
$$
Here $d_2$ is the next lattice differential after curl. Brackets lift kernels by adjoint transport on fixed shortest paths on the cover. Periodize afterwards. Average the resulting actions over the hypercubic symmetries, using corresponding geometries on rectangles. Set $S_0^+=S_W$. On the range of curl the compression of $I+B_j$ is at least $9/25$ by the linear theorem. Near zero $B_j(q)=O(|q|^2)$ uniformly. Away from zero $d_2^*d_2$ is $\omega I$ on the complement of the curl range. The cross term between the two spaces is bounded by $\eta |x|^2+\eta^{-1}\|B_j\|^2|y|^2$ for the exact part $x$ and its complement $y$. Taking $0<\eta<9/25-3/16$ and $C_*$ sufficiently large gives a common spectral lower bound $1/16$ inside the square root. Uniform exponential decay of $T_j$ follows by the square-root series in a smaller complex strip as in [the positive extension §2](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms). Thus (3) has flat Hessian $K_j$, lies between $S_W/8$ and $C S_W$ globally, and has a uniform exponential expansion in paths ending in face insertions.

**Word norm.** On the cover use ordinary oriented links and insert the imaginary part $F_p$ of a positive face at its base, with the cursor remaining there. A word of $n$ link steps and $k$ insertions has weight $\exp(\sigma n)r^k$. Use absolute coefficient sums per base for translated scalar actions, or the maximum over species for vector families. The operations of [the word algebra §2](WILSON_SYM27_CLASSICAL.md#2-algebra-of-closed-paths-with-insertions) apply verbatim. In particular a change of path of length at most $n$ with the same displacement costs at most
$$
                 C(1+n)^2 e^{\sigma(n+C)}r
$$
and gains one insertion, by telescoping adjacent swaps and
$U_p=1+F_p+\sqrt{1+F_p^2}-1$ on the regular branch. It never costs the exponential of a filling area. The scalar parts, imaginary parts and all products used below are represented by quaternion products and linear conjugation. Convergence at real fields follows by unitarity. For a small complex neighborhood use the spare exponential decay for ordinary transports and a smaller radius for the insertions.

We construct $A_j=S_j^++R_j$ on the regular domain with
$$
        R_j=\sum_X\operatorname{Re} R_{j,X},\qquad
        \deg R_{j,X}\ge3,\qquad \|R_{j,X}\|_{\sigma,r}\le M_* r^3.       \tag{4}
$$
All constants here are uniform in $j$. It suffices to use a single large dyadic group size $L=2^a$ and one initial shorter group for each residue modulo $a$.

## 3. A fixed group and the constants that can depend on its size

Consider the next $a$ steps starting with $S_j^+$ at the fine end. Pull every link back from the final field by integer division onto its cell, so each link is identity or the directed link between the corresponding roots. Use a rooted tree in each doubling cell at each level, fixing internal gauges from coarse to fine. Write each free link as $\exp X_e$ times its pullback. The flat integrated Hessian $H$ of this group in the free links has a positive lower bound and a uniformly exponentially local inverse for fixed $L$, by [the fixed-stack part of §2](WILSON_ISOTROPIC_CURVATURE.md#2-precision-and-the-complex-pole). Uniformity is in the incoming depth $j$. Only a finite number of levels and species per cell occur here.

For the pin replace its mean by $Z=M(U^{l-1})(U^l_e)^{-1}$, a closed comparison. At the pullback each contributing path is a bounded loop after closure, with zero displacement on the cover. Thus $Z=1+O_L(r+\|X\|)$ in the word norm. The exact price near this branch is the half squared quaternion norm of
$$
            \sqrt{m(t)}(Z/t-1),\qquad t=(Z\overline Z)^{1/2}.
$$
Use the binomial series around one for $t$, its inverse, and the scalar radial factors. All converge on one small ball at this fixed $L$, since $m(1)=12$ and $c>0$. The linearized pin is precisely the one in the interpolation theorem. This is the change in the [fixed-stack equations of the word construction](WILSON_SYM27_CLASSICAL.md#3-a-fixed-stack-in-the-coefficient-algebra). The Wilson and reference squares obey the same bounds there by (3). In particular the equation at zero has degree at least one with norm $O_L(r)$ and its linear part in $X$ is $[H]_V$ up to $O_L(r)$. To see the latter, transport each linear insertion to its root and replace the two ordinary paths around it by a shortest path and its reverse. The change contains another face, and the remaining coefficient is the flat Hessian. One spare path exponent covers the polynomial factors in the differentiations and the swaps.

The approximate inverse $[H^{-1}]_V$ composed with $[H]_V$ differs from the identity by an operator of size $O_L(r)$ in the word norm, by the very same comparison of paths. Both products use a smaller exponent than the exponential estimates for these fixed kernels. Solve the equations by multiplying the gradient by this approximate inverse and subtracting it from $X$, using the indicated rewritings. The nonlinear gradient change on a radius-$u$ ball has Lipschitz constant $C_L(r+u)$ after removal of $[H]_V$. The fixed point $X^0$ has degree at least one, norm $O_L(r)$, and all its face and pin errors have the same properties. Upon evaluation $[H^{-1}]_V$ is invertible by the small product error in both orders. The solution is stationary. Its Hessian is positive on the regular neighborhood. For example the positive local Wilson component and the squared pin derivatives control the free variables by recovery from the faces and pins in a fixed group, as explained below. The other reference squares have possible negative Hessian part $O_L(\delta(V))$ from the small value of the differentiated error. Exponential convergence of the reference paths controls both row and column sums.

For the recovery, a detour differs from its straight double by a bounded sequence of adjacent face swaps. Differentiating the comparison on a stencil with all face and pin errors small bounds the change of a doubled link by the changes of the observed link, the local faces and the pin errors, plus $O_L(\delta(V))$ times the local link variations. The pin dominates the change of its normalized error since $m$ is bounded below there. For the face changes at the next level compare with the four straight doubles and fill by four faces at the finer level. First propagate the face changes upward. Then close each within-cell link along its two trees, or add a reverse straight double between roots for a crossing link and propagate the link changes downward. In these identities differentiating an ordinary conjugating path costs only a small error times local variations, since a conjugated error is differentiated. This gives the claimed coercivity after summing squares and absorbing the small multiple. It works without a common gauge bringing all $V$ close to identity.

Two consequences of the reference calculation will be used.

1. For every fine face offset the expansion at $X^0$ can be written
   $$
              F(U^j)_y=[P_{j,a,y}]_V F(V)+O_L(r^2)                  \tag{5}
   $$
   in word norm. Here $P$ is the particular kernel of [the linear result (2)](WILSON_ISOTROPIC_CURVATURE.md#1-results). Indeed the one-insertion part, after shortening the paths on both sides, agrees with it on all exact curls by differentiating the stationary equations at identity. A row vanishing on exact curls is an exponentially localized row times $d_2$ by the [one-index exterior homotopy](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders). Its transported action on $F$ is of degree at least two. One uses path swaps and the ordered cube identity, which gives $d_2^V F=O(r^2)$ as a word. This is the argument in [§4.1 of the word construction](WILSON_SYM27_CLASSICAL.md#41-covariant-exterior-differences).
2. The stationary value minus $S_{j+a}^+$ is represented by words of degree at least three and norm at most $C_L r^3$. For this subtraction use the complete [two-slot division in §4.3](WILSON_SYM27_CLASSICAL.md#43-vanishing-of-the-quadratic-discrepancy-in-words). The hypotheses there hold. The degree-two kernel $B$ after shortening and symmetrizing paths obeys $d^* B d=0$ by equality of flat Schur complements. At zero momentum independent reflections kill couplings between distinct face orientations, and axis permutations equalize the diagonal entries. Testing the common entry on a small axial wave shows that it is zero. Symmetrizing the reference value is allowed because the path laws and (3) are equivariant. The transformed solution returns to the regular tree chart by bounded paths at fixed $L$ and agrees there by local uniqueness. Thus $B(0)=0$ and the division gives $B=d_2^* E+Gd_2$ with exponential coefficients. Transport, reanchor and use the cube relation to gain the third insertion.

All reductions of the initial auxiliary exponent and radius so far apply to the reference calculation, with no incoming $R_j$. They can be fixed once for this group and the finite set of shorter groups.

## 4. Keeping the same radii through the iteration

Let $B$ now denote the norm of the incoming correction at one base in (4). Write $X=X^0+Y$, with $Y$ of degree at least two and norm at most $c_L r$. Use (5) for every fine face insertion at $X^0$ and the difference of the two raw plaquette expressions for the change due to $Y$. This difference costs at most $C_L\|Y\|$. Consequently, for an absolute $C_0$ independent of $L,j$, **each fine insertion** after substitution costs at most
$$
                         p r,\qquad p=C_0/L^2 .                       \tag{6}
$$
Indeed use $2\sigma$ at most the uniform kernel exponent of (5) for the outward and return paths. Enlarge the absolute constant from that bound by a factor two and make $c_L,r$ small enough to cover $C_L(c_L+r)$. No radius reduction of an incoming series is needed.

Here is the rest of the substitution estimate. Split each ordinary run into pieces of at most $L$ steps. Its pullback piece projects to a path of length at most $L$ and displacement at most five in $\ell^1$, including the floor errors in the four coordinates. Shorten the path by swaps. The difference between the actual and projected paths is $O_L(r)$ by telescoping with the $X$ insertions. Each piece now costs at most $e^{5\sigma}+C_L r\le e^{6\sigma}$. For $L\ge16$, $6\sigma\le\log 2$, the product over pieces costs at most
$$
                 e^{6\sigma(n/L+k+1)}\le e^{\sigma n/2}2^{k+1}.
$$
Thus, including all $L^4$ translated fine bases in a cell, the norm after substitution is bounded by
$$
       \sum_w |c(w)|e^{\sigma n(w)/2} r^{k(w)}
             \frac{16 C_0^3}{L^2}(2p)^{k(w)-3}
              \ \le\ B/4                                               \tag{7}
$$
on taking $L$ large enough that $2p\le1/4$ and $16C_0^3/L^2\le1/4$.

For the free-link gradient of the incoming term mark a position before substitution. At a specified link there are at most $n+4k$ choices counting translates. Opening an insertion loses at most one of the factors $pr$ and adds four ordinary steps. A marked ordinary step loses none. Cyclic rotation in a real word puts the variation at the front, with a bounded derivative of the link exponential. Taking a difference in $Y$ loses at most one more insertion, using the raw face difference and the identical projected segments at both arguments. As in [the marked estimate](WILSON_SYM27_CLASSICAL.md#52-summation-and-variation-bounds) the costs relative to $e^{\sigma n}r^k$ are at most
$$
        C_L (1+n+4k)^d e^{-\sigma n/2}(2p)^{k-d}r^{-d},
                      \qquad d=1,2,
$$
respectively for the gradient and its Lipschitz constant. There is no sum over $L^4$ offsets at a specified derivative. These give bounds $C_{L,\sigma} B/r$ and $C_{L,\sigma}B/r^2$. The gradient starts in degree two.

Multiply the incoming correction by $t\in[0,1]$. In the approximate inverse iteration of §3 solve for the change from $X^0$, subtracting the unperturbed gradient at $X^0$ which vanishes on evaluation. The right side at $Y=0$ is $O_{L,\sigma}(M_*r^2)$ in degree at least two. On the ball $\|Y\|\le M' r^2$ its Lipschitz constant is at most $C_{L,\sigma}(r+2M'r^2+M_*r)$. This gives a continuous family $Y_t$ of size at most $M'r^2$ and degree at least two. The Hessian remains positive by the same two-mark estimate, or the real cutoff bound of [§2.2](WILSON_SYM27_CLASSICAL.md#22-link-derivatives). At the stationary solution the derivative of the value in $t$ is the substituted correction itself. Hence its total change is represented by the integral of those words, of norm at most $B/4$ by (7). Adding the reference discrepancy of §3 gives a new correction of norm at most
$$
                     C_L r^3+\tfrac14 M_* r^3\le M_*r^3.
$$
Take $L$ first, then all the auxiliary exponents and the final $\sigma$, then $M_*$ large enough including the finitely many shorter reference groups starting with $S_W$, then $M'$ and finally $r$ small enough that $M'r\le c_L/2$ and the preceding estimates hold. All are fixed through the induction.

For real fields with $\delta(V)\le r/8$, each expression of degree $k$ or higher gains at least the factor $(\delta(V)/r)^k$. Link changes from the pullback, all face chords and all pin errors in the group are at most $C_L\delta(V)$ by the positive branch at the pullback and the convergent expansions. At the bottom of a full group (6) improves this to $2p\delta(V)\le\delta(V)/2$ for the face chords, since the chords are at most twice the imaginary parts on that branch. Thus we may concatenate, starting at the input with $h=s\bmod a$ steps if $h>0$ and then full groups. The chain rule for stationary values proves stationarity at the interfaces, and positivity of the Schur complements proves strict local minimality of the concatenation. Finally (5) holds at the actual stationary group as well with a remainder bounded by $C_L\delta(V)^2$ by the degree of $Y_1$.

## 5. Recovering the exact power without multiplying constants

Write $U^i$ for the concatenated solution, $\delta_i=\delta(U^i)$ and $F_i=F(U^i)$. Use the full group boundaries $h,h+a,\ldots,s$ first. Fix $j$ among these and fix a face at that level. At each $m=j,j+a,\ldots,s$ define, for that same face,
$$
              Z_m=[P_{j,m-j}]_{U^m} F_m.
$$
Here the omitted offset is that of the specified base relative to its ancestor obtained by componentwise floor division by $2^{m-j}$. At $m=j$ take the identity on all faces. Use the simultaneous cell tree frames to identify the colors at successive ancestors. Their coordinates compose by floor division. All statements about paths and kernels are first on the cover.

We claim that for each adjacent pair,
$$
       |Z_m-Z_{m+a}|\le C_L\,4^{-(m-j)}\delta_{m+a}^2.                 \tag{8}
$$
The important factor in (8) is the **whole** linear decay from $m$ to $j$. To check it, perform these replacements.

* Replace a transport of length $n$ on $U^m$ by its pullback from $U^{m+a}$. The change is bounded by $C_L n\delta_{m+a}$ by the link estimate in §4 and unitarity. It acts on a face of size at most $C_L\delta_{m+a}$. Next replace every such face by the one-group expansion (5). Its remainder costs at most $C_L\delta_{m+a}^2$. Summing these errors against the row of $P_{j,m-j}$ gives the right side of (8) by the uniform exponential norm in [the linear result](WILSON_ISOTROPIC_CURVATURE.md#1-results).
* Replace every concatenated transport to a final insertion by a shortest path. For an additional length $n'$ from (5), the error is bounded by $C(1+n+n')^2\delta_{m+a}^2$ before weighting the two coefficients. Use the spare exponent of the two rows to sum. The resulting operator is the lift of the ordinary composition $P_{j,m-j}P_{m,a}$, with the appropriate offset for each sampled face. As a row in level-$(m+a)$ displacements its exponential norm at a fixed smaller exponent is at most $C_L4^{-(m-j)}$. Indeed a displacement of length $n$ projects to one of length at most $n+4$, and the second row bound is uniform in its offset.
* The difference of that ordinary row from $P_{j,m+a-j}$ vanishes on all exact curls. This follows by minimizing the flat quadratic form in two stages, since at the joining level the Hessian is precisely $K_m$. This equality on arbitrary periodic input links gives the symbol identity on the cover. Apply the one-slot exterior division of §3 to this **difference**, retaining the factor $4^{-(m-j)}$ in the kernel norm. After lifting, the transport comparison and the ordered cube identity give a bound $C_L4^{-(m-j)}\delta_{m+a}^2$ for its action on $F_{m+a}$.

This proves (8). The last step is needed because no composition rule for the extensions on arbitrary two-forms was assumed. Only a fixed number of exponent reductions is used on the uniform linear kernels in each individual comparison.

Telescope from $j$ to $s$, bound $Z_s$ directly, and use the chord comparison at $j$. With $X_i=4^{s-i}\delta_i$ this gives, for fixed $C_1\ge1,C_2$,
$$
 X_j\le C_1\delta_s+C_2\,4^a
      \sum_{m=j,j+a,\ldots,s-a}4^{-(s-m-a)}X_{m+a}^2.                \tag{9}
$$
The sum of the weights is at most $1/(1-4^{-a})$. If $4C_1C_2\,4^a\delta_s\le1-4^{-a}$, descending induction gives $X_j\le 2C_1\delta_s$. At intermediate levels and in the initial short group use the bound from the next boundary in §4, enlarging the constant by at most a fixed $C_L4^a$. This proves (2).


## 6. What curvature control does for the Hessian

The estimate for the **untransported** difference $H(V)-H(I)$ preceding (1W.7) in MH1W needs a separate assumption. It fails if deduced just from the curvature. Here is an example in the simultaneous cell tree gauge with left exponential link coordinates. Take $s=2$, final periods at least four. Consider the mixed Hessian of the free direction-1 links at
$$
       (1,0,0,0)\ \text{on level 1},\qquad
       (3,-1,0,0)\ \text{on level 0}.
$$
Both cross their respective doubling cells. Only the level-1 pin between them contributes. The indicated second half of the double has transverse offset $(-1,0,0)$ with probability $1/16$. At identity the block is $-12 I_3/16$. Apply a final gauge transformation taking value $\mathbf i$ at $(0,-1,0,0)$ and identity elsewhere, extended to every level by cell pullback. The tree links stay fixed. All curvatures and pin errors still vanish, but the two initial frames rotate by $I$ and $\operatorname{Ad}_{\mathbf i}$, respectively. The block changes in operator norm by **$3/2$**. This also holds by continuity at arbitrarily small nonzero curvature up to an arbitrarily small error.

There is a positive replacement at fixed group length. Write $H_j(V)$ for the reduced integrated Hessian with incoming $A_j$, evaluated at the solution of a group with output $V$. Use left exponential coordinates at that solution. Uniformly in $j$, in an exponentially weighted row and column norm in group output units,
$$
 \begin{aligned}
 \|H_j(V)-[H_j(I)]_V\|+
 \|H_j(V)^{-1}-[H_j(I)^{-1}]_V\| &\le C_L\delta(V),\\
 \|H_j(V)^{-1}\|&\le C_L .                                            \tag{10}
 \end{aligned}
$$
For the first Hessian estimate mark twice as in §§3–4. The elements at zero insertion degree are a scalar color kernel transported between the bases, with any change of paths costing $O_L(\delta(V))$. All other terms contain an insertion, including the incoming correction even with two opened faces. A spare fraction of the length and insertion bounds pays for the displacement between marks. This gives the row and column estimates, since the locations can be anchored at either mark. For the inverse, composing the lifted flat inverse with the lifted Hessian costs another $O_L(\delta(V))$ by the transport comparison. Invert the small error by a convergent geometric series at a fixed smaller exponent. These statements also hold for shorter groups by a finite choice of constants. Along a history the right sides for the differences are summable by (2).

Equation (10) concerns the individual Schur pivots. A single inverse in all the original link coordinates would also involve transporting the changes of variables between these pivots. No uniform bound for that inverse is claimed here. Nor does a classical minimum or a determinant estimate suffice to bound the quantum measure at a growing number of steps.

