# Summing the quadratic curvature terms on an open patch

29 December 2026 · Proof for review · [Score identity](WILSON_LOCAL_ACTION_SCORE.md) · [Price coefficient](WILSON_SECOND_PRICE_COEFFICIENT.md) · [Finite checks](scripts/wilson_second_price_checks.py) · [Record](data/wilson_second_price_checks.json)

Use $L\asymp B^{7/10}$, $g=B^{-1}$, $\epsilon=1/1000$, and the [patch notation and estimates](WILSON_COULOMB_PATCH_MOMENTS.md#1-estimates). We work in a fixed interior subcube and choose the top scale a sufficiently small constant times $L$ to fit all the stencils below. Constants can depend on the support constants of the tests. All sums over scales use powers of two.

## 1. Compactly supported bands

On the infinite grid let $G$ be the scalar Green function for the positive nearest-neighbor Laplacian $\Delta$. Use it on each component separately, as $\Delta_2$ acts componentwise. For a smooth cutoff $\chi$ equal to one near zero and supported on a fixed ball put
$$
       G_s(x)=\chi(x/s)G(x),\qquad \phi_s=\delta_0-\Delta G_s.
$$
We have $\phi_s=O(s^{-4})$ with first differences $O(s^{-5})$ and support of radius $C s$. Indeed each $j$-th difference of $G$ has bound $C_j(1+|x|)^{-2-j}$ by dyadic frequency decomposition of the inverse symbol, as in the [open-grid estimates](WILSON_COULOMB_PATCH_MOMENTS.md#2-open-grid-operators). Away from the cutoff annulus the delta source cancels. The bounded small scales are absorbed by constants.

Fix a face type and a center, suppress them in the notation, and use
$$
 \kappa_1=G_2,\qquad \kappa_s=G_{2s}-G_s\quad (s\ge2),\qquad
 h_s=\Delta_2\kappa_s,\quad \eta_s=d^*\kappa_s,\quad \xi_s=d_2\kappa_s .
$$
Then $\sum_{s\le S}h_s+\phi_{2S}=\delta_0$. Each $h_s$ is a scale-$s$ test. The kernels $\eta_s,\xi_s$ have size $O(s^{-3})$ and first differences $O(s^{-4})$ on supports of radius $C s$. All their translates have the same bounds. By [the score and Bianchi identities (6)](WILSON_LOCAL_ACTION_SCORE.md#3-the-other-half-of-the-hodge-identity),
$$
             F(h_s)=\delta\eta_s+g Q_s+g^2 R_s,\qquad
                          R_s=O_p(s).                           \tag{1}
$$
We prove the bound
$$
                  \boxed{\|Q_s\|_{L^2}\le C s^{-1/50}.}          \tag{2}
$$
The absolute sum of the kernel alone costs $O(s)$. A gain comes from differentiating one curvature factor and using a color cancellation. Another gain comes from smoothing the other factor after interchanging two sums.

## 2. A raw divergence estimate

For raw link and color indices $i$, let $X_i$ multiply the link on the left at speed $g$ in the indicated direction and set $S_i=-X_i\log\rho$, where $\rho$ is the Wilson density relative to product Haar. Thus $X_i^*=S_i-X_i$. For smooth real coefficients $V_i$ depending on the raw links, supported on any finite set of indices, put $\mathcal D V=\sum_i X_i^*V_i$. Then
$$
 \mathbb E|\mathcal D V|^2\le C\left(\sum_i\mathbb E|V_i|^2+
                             \sum_{i,j}\mathbb E|X_j V_i|^2\right).       \tag{3}
$$
Indeed, commute $X_i$ through $X_j^*$ in $\sum_{ij}\mathbb E V_i X_i X_j^* V_j$. The three terms are
$$
  \sum_{ij}\mathbb E\big\{ (X_j V_i)(X_i V_j)
         + V_i (X_i S_j) V_j + V_i [X_j,X_i] V_j\big\}.
$$
The first is bounded by the derivative sum. The second has uniformly bounded absolute row and column sums in its matrix, by $bg^2=1$, bounded plaquette Hessians at unit speed, and bounded incidence. The commutator is zero across different links and is a linear combination of the three same-link fields with coefficients of size $O(g)$ otherwise. Cauchy–Schwarz finishes (3). This proof requires no lower Hessian bound. It applies componentwise to vectors. We apply it only after removing dependence on the free common multiplier of the frame.

## 3. A product at two scales

Let $w_s$ be a four-dimensional scale-$s$ test, $D_x$ either a component type of $a$ or of $F$ at a fixed shift of $x$, retaining its color vector. Let $F_x$ denote any face type at another fixed shift. We estimate
$$
                        Z_s=\sum_x w_s(x)\,D_x\times F_x .
$$
Fixed finite linear combinations are allowed. Choose $u$ dyadic with $s^{4/5}/2<u\le s^{4/5}$ and use (1) at the center of the second factor through scale $u$. Denote the translated $\eta_t$ by $\eta_{t,x}$ and similarly for the other kernels and fields. The smoothed remainder $\phi_{2u}$ contributes
$$
                       O_2(u^{-3/2}+gB^{2\epsilon})               \tag{4}
$$
by the fourth moments in the patch estimates and Hölder. The $g^2 R_{t,x}$ terms contribute $O_2(g^2 t)$ at each $t$.

For the divergence term multiply the vector by $O_*=r_{y_*}^{-1}$ for a fixed vertex $y_*$ of the patch. This rotation does not change its magnitude. With $i=(e,j)$ raw, write $v_i=r_e u_j$ and form
$$
            V_i=\sum_x w_s(x)\eta_{t,x}(e)\,O_*(D_x\times v_i).
$$
It is independent of the free common rotation since the cross product is equivariant. The cutoff convention of [the derivative estimates](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives) makes it a smooth function of the raw links. On its support,
$$
   \|V_i\|_{L^2}+
        \left(\sum_k\|X_k V_i\|_{L^2}^2\right)^{1/2}
                        \le C s^{-4}t.                           \tag{5}
$$
For fixed $e$ the absolute kernel sum over $x$ is at most $C s^{-4}t$. For each summand without the kernel, the first norm and the square sum of derivative norms are bounded. Indeed $X_k D_x$ has leading kernel $\Pi$ or $d$ and remainder bounded in every fixed moment by $C_p g H(x,k)$. Both leading rows have bounded Euclidean norm. Derivatives of $O_*$ and $v_i$ are bounded by $C g K_3$ centered at the root or the respective tail. The squared kernels are summable. Use Hölder on the products and the triangle inequality in the Euclidean sum of $L^2$ spaces. This proves (5). There are $O(s^4)$ indices $i$ since $t\le s$. Thus (3) contributes $O_2(s^{-2}t)$.

For precision about the product rule, the vector $L_e^*1$ is $\sum_j X_{e,j}^*(r_e u_j)$ in the lifted coordinates. Moving $O_*$ and $D_x$ through these adjoints adds the terms
$$
 \sum_{x,i} w_s(x)\eta_{t,x}(e)
       \left\{(X_i O_*)(D_x\times v_i)+O_*((X_i D_x)\times v_i)\right\}.       \tag{6}
$$
The lifted derivative on $V_i$ equals its raw derivative by the invariance just proved. In the second term the leading derivative is a scalar times $v_i$ and vanishes in the cross product. The remainder in (6) costs $O_2(g t^{-2}\log(2+t))$. For fixed $x$, the absolute kernel product is bounded by $Ct^{-3}$ times the sum of $K_3(y_*,e)+H(x,e)$ over a ball of radius $Ct$. This is at most $C t^{-2}\log(2+t)$ uniformly in the root. Changing the cutoffs throughout costs a negligible error.

## 4. Interchanging the two sums

At scale $t$, $Q_{t,x}$ is a finite sum of terms $\sum_y K_{t,x}(y)P_y$, where $P_y$ is a fixed local quadratic product of bounded moments and $K$ is one of the $\eta,\xi$ kernels with fixed relative shifts. For each $y$ the coefficients in $x$
$$
                  w_s(x)K_{t,x}(y)
$$
are $s^{-4}t$ times a scale-$t$ test. This follows by differencing either factor and using $t\le s$. All these tests are interior. The [smoothed link and face estimates (3)](WILSON_COULOMB_PATCH_MOMENTS.md#1-estimates) therefore give
$$
 \left\|\sum_x w_s(x)K_{t,x}(y)D_x\right\|_{L^4}
               \le C s^{-4}t\,(t^{-1/2}+gB^{2\epsilon}L).
$$
Pair against $P_y$ in $L^4$ and sum over at most $C s^4$ choices of $y$. The contribution of $g Q_{t,x}$ to $Z_s$ costs $O_2(g t^{1/2}+g^2B^{2\epsilon}L t)$. No independence between the two factors was used.

Sum over $t\le u$ and include (4)–(6). We obtain
$$
 \|Z_s\|_{L^2}\le C\big(u^{-3/2}+gB^{2\epsilon}
       +s^{-2}u+g+g u^{1/2}+g^2 B^{2\epsilon}L u+g^2u\big).       \tag{7}
$$
The sum of $t^{-2}\log(2+t)$ is bounded. Each $Q_s$ is a fixed linear combination of such $Z_s$ times $O(s)$ by the kernel size and first-difference bounds. After multiplication by $s$ the terms without $g$ cost $O(s^{-1/5})$. For the two largest growing powers,
$$
 g s^{7/5}\le C s^{-1/35},\qquad
 g^2 B^{2\epsilon} L s^{9/5}\le C s^{-19/350}
$$
using $s\le C B^{7/10}$. The remaining powers are smaller. This proves (2), so the quadratic terms have uniformly summable tails over dyadic scales.

