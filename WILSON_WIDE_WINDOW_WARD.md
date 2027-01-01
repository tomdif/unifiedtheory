# Gaussian comparison with the entire averaged velocity in the gauge derivative

29 December 2026 · Proof for review · [Wide residual](WILSON_SECOND_FORCE_TAIL.md) · [Earlier comparison](WILSON_SMOOTH_WINDOW_WARD.md) · [Separated energies](WILSON_EXTENDED_PRICE_WINDOW.md)

## 1. The estimate

Take $S=\lfloor B^{3/4}\rfloor$, $B=\sqrt b$, $g=B^{-1}$ under [the patch conditions](WILSON_CHART_ROWS.md#1-setting-and-scales). In a single open cube of side comparable to $S$ with a fixed root, take any fixed finite collection of variables
$$
               Y=r^2\sum_i w_i u\cdot F_i,\qquad
                |w_i|\le C r^{-4},\qquad |u|=1,\quad 1\le r\le S .
$$
Each support is in an $O(r)$ box. The mutual distances and inside margins permit the compact stencils in [the force proof](WILSON_SECOND_FORCE_TAIL.md#1-construction) with leading radius a sufficiently large fixed multiple of $S$ to cover all relative displacements in their region of equality with the infinite Green function. The smaller radii are comparable to $B^{2/3}$ and $\sqrt B$. We may use the cutoffs of that proof. Let $Z$ be a centered Gaussian list with pairings
$$
   K(Y,Y')=r^4(u\cdot u')\sum_{i,j} w_i w_j'\Pi_{ij},
                       \qquad \Pi=d\Delta^{-1}d^*
$$
using the infinite lattice curl projection on oriented faces. This matrix has bounded norm for fixed list sizes since each $r^2 w$ has bounded Euclidean norm. For each fixed polynomial $P$ and information $\mathcal E$ beyond the working cube with at least one layer of separation we obtain
$$
 \boxed{\displaystyle
    \left\|\mathbb E[P(Y)\mid\mathcal E]-\mathbb E P(Z)\right\|_p
       \le C_{p,P}\left((r/S)^2+g r\log(2r)\right).}                \tag{1}
$$
In particular the joint moments converge to the corresponding Gaussian moments with the displayed lattice pairings uniformly for $r=o(S)$. All scaled readings have bounded moments through $S$.

## 2. Contract before estimating the restoring transformation

Combine the adjoints for $Y$ linearly. The resulting vector $V$ has moving velocities $r^2 h_e$ with $h=v+g w^{(1)}$, where $v$ and $w^{(1)}$ are the averages with weights $w_i$ of the leading and correction vectors in that proof. Then
$$
                          Y=\delta V+O_p((r/S)^2)                   \tag{2}
$$
by the residual estimate and the terminal bound at the large radius. For $J_k(e)=(r+|x-e|_\infty)^{-k}$ about the center of the weights, the coefficient estimates in [the earlier comparison (5)](WILSON_SMOOTH_WINDOW_WARD.md#2-a-vector-field-for-one-reading) give
$$
  |v_e|\le C J_3(e),\quad w^{(1)}_e=O_p(J_2(e)),\quad
  (d w^{(1)})_j=O_p(J_3(j)\log(2+r+|x-j|_\infty)).
$$
These use only $K_3*K_3\le C K_2$ and $K_4*K_3\le C H_3$, and hold at the larger radii. The ordinary open inverse gradient $J=(D_0^*D_0)^\dagger D_0^*$ satisfies the **pointwise identity**
$$
                               J h=0
$$
since every leading or correction row is a compact curl adjoint with coefficients constant in its output link index. This identity holds for the actual field, without differentiating $h$.

Evaluate the restoring infinitesimal parameter for the whole insertion $h$ at once, before multiplying by $r^2$. In the mean-zero convention the log differential has the form
$$
   \dot a_e=h_e-D_0\zeta_e+E_e,\qquad \zeta=J(h+E)=J E,\qquad
       |E_e|\le C g |a_e|(|h_e|+|\zeta_y|+|\zeta_z|)
$$
for $e=yz$, by [the log derivative equation](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives) and linearity. Thus on the cutoffs, using fixed moments for the first factor $a_e$ paired with $h_e$ and the uniform chart bound for the remaining terms,
$$
 \begin{aligned}
   \sup_j\|\zeta_j\|_p
   &\le C_p g\sup_j\sum_e K_3(j,e)(J_3(e)+gJ_2(e))
                  +C g S B^{1/1000}\sup_j\|\zeta_j\|_p\\
   &\le C'_p g(r^{-2}+g/r)
                  +C g S B^{1/1000}\sup_j\|\zeta_j\|_p .
 \end{aligned}
$$
For the convolutions split into the box of radius $r$ around $x$ and its dyadic annuli. The sum of $K_3(j,e)$ over a box of radius $a$ is at most $C a$ for any $j$. The last coefficient tends to zero. This proves
$$
                          \sup_j\|\zeta_j\|_p\le C_p g/r^2 .         \tag{3}
$$
The same bound holds after subtracting $\zeta_o$ to fix the root. Estimating the error of each separate gauge column in absolute value before summing would cost an additional power of $r$.

## 3. The pair contraction

For a second reading $Y'$ with the same scale $r$, compute $D Y'(V)$ at fixed field. First suppress both outside factors $r^2$. In the derivative of a face $F_j$, the frozen-frame term at identity is the vector
$$
                   (dv)_j=\sum_i w_i\Pi_{ji} u .
$$
Here $d d^*G$ in full space is the curl projection and all stencils coincide with the infinite kernel on the required relative displacements. The remaining frozen-frame terms are $O_p(g r^{-3}\log(2r)+g^2 r^{-2})$ by the displayed coefficient estimates, the local derivative formula and bounded moments of the finitely many adjacent log entries. The frame correction is a bracket of $F_j$ with $g(\zeta_j-\zeta_o)$, hence $O_p(g^2/r^2)$ by (3). Cutoff derivatives are negligible. Summing with $w_j'$ and restoring both factors gives
$$
                 D Y'(V)=K(Y,Y')+
                        O_p\left(g r\log(2r)+g^2 r^2\right).        \tag{4}
$$
Since $gr\le C B^{-1/4}$ the last term can be absorbed in the preceding one.

For the fixed moment bound use (2) on the first factor of $\mathbb E Y^{2k}$. The adjoint contributes $(2k-1)\mathbb E[Y^{2k-2}D Y(V)]$, with coefficient bounded in $L^k$ by (4). The residual is bounded in $L^{2k}$ by (2). Hence $z=\|Y\|_{2k}$ obeys $z^{2k}\le C_k(z^{2k-1}+z^{2k-2})$. This supplies all the fixed moments uniformly. Now apply (2) inside a conditional monomial of the list, or test against a bounded exterior multiplier. The velocity differentiates no exterior coordinates. By (4), Hölder and conditional Jensen, the adjoint gives the sum over the Gaussian pairings of the first factor with the others times the conditional expectation of the remaining monomial, with the error of (1). The residual gives an error of the same order. Induction on degree proves (1).

## 4. Comparison with transported variables

For $c\sqrt B\le r\le S$, changing all the face vectors of a reading by transport on the paths of [the segment estimate](WILSON_QUIET_PATHS.md#1-product-estimate), or by moving to a second section of side comparable to $r$ around the reading with common root, costs
$$
                            O_p((r/S)^2+B^{-1/8})
$$
in each scaled reading. Use [the frame bound (2)](WILSON_WIDE_PATCH_CURVATURE.md#1-estimate-and-frame-comparison) and multiply by $r^2$. The same estimate transfers through any fixed polynomial by Hölder. If the gauge roots differ, one may first use a common root for each comparison of squared norms since they are invariant under the change of common color. No assertion comparing individual colors after unrelated field-dependent constant conjugations is required.

