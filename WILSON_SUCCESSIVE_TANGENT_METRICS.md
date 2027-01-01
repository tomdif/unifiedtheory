# A compatible family of tangent metrics for the changing flat actions

27 December 2026 · Proof for review · [Isotropic precision](WILSON_ISOTROPIC_CURVATURE.md) · [Curved recursion](WILSON_STATIONARY_METRIC_TRANSPORT.md)

## 1. The uniform statement

Take the isotropic 79-path Wilson stack at flat pin precision **12** and $c=1/401$, as in [the stationary history](WILSON_STATIONARY_WORDS.md). Write $K_j$ for the Hessian of its regular classical action at depth $j$. It acts on the full four-component link space per color and vanishes on gradients. We use the cover and then periodize on arbitrary rectangular lattices. In the passage from level $j+1$ to $j$, write $A_j$ for the flat stationary derivative on the 15-edge tree per cell with zero rows for those tree links. Let $G$ be the vertex-to-link difference at level $j$. Write $D$ for the array of all first differences of link components at the level where applied. Then $D^*D=\omega I$, $\omega(q)=4\sum_i\sin^2(q_i/2)$.

There are real exponentially local matrices $T_j$, $C_j$, a fixed $\kappa>0$ and fixed $\eta>0$ such that for
$$
              L_j=A_j+GT_j,\qquad B_j=I+\kappa K_j
$$
one has the exact identities and bounds
$$
 \boxed{\begin{aligned}
    \tfrac14 L_j^* B_j L_j+\eta D^*D+C_j^*C_j &= B_{j+1},\\
             I\preceq B_j &\preceq C I .
 \end{aligned}}                                                        \tag{1}
$$
All absolute row and column bounds with some weight $e^{\rho d}$ are uniform in $j$ and in the periods. Use upper-cell distances for matrices between the two levels. In particular the **same** metric is used when a level changes from being the output of one integration to being the input of the next. The inverse of the metric is the corresponding weight on covectors.

The [unweighted estimate from the bare law](WILSON_TRANSVERSE_VELOCITY.md) has the initial Wilson Hessian. Here the input to each single step is the appropriate $K_j$. The cost of the change of norm is bounded once at the ends of a stack.

## 2. Uniform local gauge representatives

We use the following facts from [the isotropic calculation, (1) and §2](WILSON_ISOTROPIC_CURVATURE.md#2-precision-and-the-complex-pole), with $d$ the curl.
$$
       c_0 d^*d\preceq K_j\preceq C_0 d^*d,\qquad
       K_j=d^*(I+H_j)d,\quad H_j(q)=O(|q|^2).                       \tag{2}
$$
The exponential bounds for $H_j,K_j$ are uniform. The pinned one-step Hessian on the tree and its inverse have uniform exponential bounds as well. In fact the quadratic lower bound follows by comparison with the original one-step pinned problem, whose null space on each fiber is precisely the gradients fixing the retained vertices before taking the tree section. Uniform inverse locality follows from the real spectral bound and a common analytic strip. This gives the asserted bounds for $A_j$.

Average the minimizing linear arrays in the original and all signed permutation trees. The result $A_{s,j}$ differs from $A_j$ by a gradient with a potential having uniform exponential bounds. To see this return each rotated minimizer to the original section by solving on just the 15 edges, with zero value at each retained vertex. The rotated lift is a minimizer since $K_j$ and the pin rule have these symmetries. Its return is exactly the unique section minimizer. This is the [tree argument](WILSON_FILTERED_LIFT.md#2-symmetry-and-the-tree-section) with a single subdivision.

In the notation of [the longitudinal filter](WILSON_FILTERED_LIFT.md#3-filtering-the-longitudinal-directions) take $N=2$ and first use $L_j=F_0(GG^*)A_{s,j}$. In particular $F_0(0)=1$ and $F_0$ has at least double zeros at the nonzero values of $\omega(\pi\ell)$ for $\ell\in\{0,1\}^4$. This preserves the form $A_j+GT_j$ by polynomial division. The principal alias at zero is $2I$ in unitary Fourier normalization, or $1/2$ per link for constant input. Indeed a constant lower field of half the value has zero cost, and any other minimizing array has that same harmonic part and no transverse high modes by (2). The high longitudinal modes are killed by $F_0$ there. Thus
$$
             L_j(0)^* L_j(0)=4I.
$$
In link midpoint phases inversion makes $L_j^*L_j$ even, and the uniform locality makes its second derivatives uniformly bounded. Consequently for $w=\omega(q)$
$$
                \|L_j(q)^* L_j(q)-4I\|\le C w.                      \tag{3}
$$
Outer and inner Fourier phases have norm one. Use the bound first near zero and then compactness of the rest of the real zone with uniform kernel estimates.

## 3. Using the action to absorb a transverse loss

For a pure gradient at nonzero momentum the lower solution is a pure gradient on every alias. Indeed the upper potential can be extended to lower vertices, giving zero cost. Apply now the extra polynomial factor $(1-GG^*/16)^m$ on the lower links. Each longitudinal squared amplitude is multiplied by at most $e^{-m w/32}$ since $4\omega(k)\ge w$ at every alias $2k=q$. By (3), for fixed sufficiently large $m$ the new $L_j$ satisfies, on longitudinal vectors,
$$
      \tfrac14\|L_j(q)y_L\|^2\le e^{-w}\|y_L\|^2
                               \le(1-w/20)\|y_L\|^2 .
$$
Here $0\le w\le16$ and the last bound follows by convexity. The new $L_j$ still satisfies (3) with a different uniform constant. Decompose $y=y_T+y_L$ orthogonally. The off-diagonal entries of $L_j^*L_j/4$ in that decomposition are bounded by $Cw$. Using $2C\|y_L\|\|y_T\|\le\|y_L\|^2/40+40C^2\|y_T\|^2$ and (2), we get
$$
        \tfrac14 L_j^*L_j\preceq I-w I/40+C_1 K_{j+1}.               \tag{4}
$$
This includes $q=0$ by continuity.

The contribution of the input precision is controlled by minimization itself,
$$
                  L_j^* K_j L_j=A_j^* K_j A_j\preceq K_{j+1}.        \tag{5}
$$
The added gradient is null in $K_j$. The output precision is the sum of the minimized input and pin quadratic forms. With $\kappa$ chosen so that $3\kappa/4\ge C_1$, (4)–(5) show that
$$
     B_{j+1}-\tfrac14 L_j^*B_j L_j \succeq w I/40.                   \tag{6}
$$
Increasing $m$ after this choice preserves (6), since the additional heat factors decrease the ordinary norm and (5) is unchanged.

## 4. The two local factorizations

Take $\eta=1/80$, $S=B_{j+1}-L_j^*B_j L_j/4-\eta D^*D$. Its symbol is uniformly exponentially local, zero at zero, and at least $w I/80$. In midpoint phases its quadratic Taylor part has the form
$$
             a|q|^2 I+c\,q q^t+d_0\operatorname{diag}(q_i^2)
$$
by signed permutations and reality. All coefficients are uniformly bounded. An additional fixed $h$ in the heat exponent increases only $c$ by $h/32$. The principal squared heat factor subtracts $h q q^t/32$ at quadratic order after the normalization by four. The other aliases have longitudinal part vanishing at least to second order by the zeros in $F_0$, and (5) is unchanged. Thus one common $h$ ensures $c\ge a$. Apply [the matrix factor construction, §§2–4](WILSON_MATRIX_ENERGY_LIFT.md#2-resolving-the-quadratic-part), now with lower constant $1/80$ instead of $1/2000$. Its hypotheses use only this lower bound, the displayed quadratic structure with $c\ge a$, and uniform exponential bounds. Specifically the quadratic part has a strictly positive lift on first-difference tensors by adding a multiple of $\operatorname{tr}(X^2)-(\operatorname{tr}X)^2$. The higher orders divide by a difference on each side, and adding a large multiple of $\omega I-DD^*$ ensures positivity on the complement of the image. All these choices can be uniform here. This gives a real $C_j$ with $S=C_j^* C_j$ and proves (1).

There is also a real uniformly localized factor $P_j$ with
$$
                         K_j=P_j^* P_j .                              \tag{7}
$$
Take $H_j$ Hermitian as permitted in (2). On the image of $d$ the form $I+H_j$ is at least $c_0 I$. Near zero it is positive definite on the whole two-form space. Add $M d_2^* d_2$ there and elsewhere, with $d_2$ the next exterior difference. This adds nothing on the image of $d$ and equals $M\omega I$ on the orthogonal complement away from zero, by the exterior multiplication identity. A large fixed $M$ gives a uniform positive lower bound by Cauchy on the cross term off the small ball. Multiply $d$ on the left by the positive square root of the modified form. The square root is uniformly exponentially local by the same strip and binomial argument as for $C_j$. This proves (7).

For an arbitrary group field $U$ define
$$
                      B_j(U)=I+\kappa P_j[U]^*P_j[U],                \tag{8}
$$
using the [ordered transport substitution](WILSON_COVARIANT_VELOCITY.md#2-substituting-parallel-transports) in the terminal frames. The rows of a two-form array can be assigned to the base of the face. The bounds $I\preceq B_j(U)\preceq C I$ now hold on every field, by orthogonality and absolute summability. The flat value is the original $B_j$. The [next step](WILSON_STATIONARY_METRIC_TRANSPORT.md) corrects (8) to preserve the full identity, including the margin, on the regular classical history.
