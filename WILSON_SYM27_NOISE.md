# A sharp face inequality and bounded accumulation of pin errors

23 December 2026 · [Exact arithmetic](scripts/wilson_sym27_noise.py) · [Record](data/wilson_sym27_noise.json) · [Flat map](WILSON_SYM27_STIFFNESS.md) · [Nonlinear case with zero mismatch](WILSON_SYM27_ACTION.md) · [Fixed-depth integral](WILSON_SYM27_INTEGRAL.md)

## 1. A bound independent of the number of steps

Use four-dimensional $SU(2)$ links $U_0,\ldots,U_k$ on nested lattices with spacing doubled at each step. Put $V=U_{j+1}$, $U=U_j$ and write
$$
 Z_e=V_e B_e(U)^{-1},\qquad
 W_j=\sum_e (1-\operatorname{Re} Z_e),
$$
where $B$ is the 27-path polar map. There is **no** assumption on how the errors $Z_e$ are generated. Use full periodic lattices or nested cubes $D_j$ of side $L_j$ with $2L_{j+1}\le L_j\le 2L_{j+1}+C_0$ containing a fixed sufficiently large collar of $2D_{j+1}$, as in [the deterministic estimate](WILSON_SYM27_ACTION.md#4-summing-the-nonlinear-error-without-a-loss-per-step). Let $E_j$ be the sum of $d_p=1-\operatorname{Re}(U_j)_p$ over all positive faces based in $D_j$. Include in $W_j$ at least all the links on the faces counted by $E_{j+1}$. Let $H_j$ sum squared nearest-neighbor differences of $\sqrt{d_p}$ within $D_j$, between faces of the same orientation.

For each $\kappa>18$ there are $\eta_*,c,C>0$ independent of the depth and the sizes with
$$
 \boxed{\displaystyle
 \eta=E_0+\kappa\sum_{j<k} W_j\le\eta_*
 \quad\Longrightarrow\quad
 E_k+c\sum_{j<k}H_j\le (1+C\sqrt\eta)\eta .}                         \tag{1}
$$
In particular an arbitrary final defect has a positive minimum energy cost in a surrounding stack, uniformly in depth. For a pin penalty $\alpha\ge4$ the cost on the right of the smallness test is bounded by $\max(1,\kappa/\alpha)$ times the physical action with coefficient $b$ removed. There is no product of that loss over the levels.

We prove that $18$ is the sharp infimum of the coefficient in this small-energy inequality. The proof does not claim that (1) holds at equality $\kappa=18$ with a positive gradient saving. Smallness is imposed on **total** action on a region. This distinction matters as the number of degrees of freedom increases.

## 2. A local sum of squares at the exact penalty threshold

Use the finite face stencil $R=\wedge^2 P$ with subsampling from [the symbol calculation](WILSON_SYM27_STIFFNESS.md#5-a-local-inequality-on-arbitrary-fine-face-fields), so that $d_c P=R d_f$. For arbitrary coarse two-forms $g$ the expression
$$
              \|g\|^2-\|R^*g\|^2-\tfrac1{18}\|\nabla g\|^2             \tag{2}
$$
is a sum of squares of fixed finite stencils. Here $\nabla$ takes all ordinary forward differences. In particular
$$
              \|R f+d_c z\|^2\le\|f\|^2+18\|z\|^2                       \tag{3}
$$
by duality, since $\|d_c^*g\|\le\|\nabla g\|$.

To prove (2) write $r_i=\sin(k_i/2)$, $v_i=r_i^2$, $S=\sum v_i$, $D_r=r\wedge$ on one-forms. Add the positive matrix
$$
          \frac{35}{1296}(S I-D_rD_r^\top)
$$
to $RR^*$ before testing the upper bound. It is one fourth the squared three-form curl multiplier times $35/1296$, so corresponds to local squares. In face row $ij$ it adds a diagonal proportional to $v_k+v_l$ with $k,l$ the other two axes, and subtracts a common multiple of $r_j r_k$ from the shared-index entry against $ik$ in the indicated orientations. This cancels the shared-index entries exactly at the corner $k_{\rm mom}=(\pi,\pi,\pi,\pi)$.

More explicitly, take $m=1152^2$, $a=35m/1296=35840$ and use the integer polynomials $D_i,W_{ij},\mathcal E$ of [the constrained calculation](WILSON_SYM27_STIFFNESS.md#3-exact-reduction-to-integer-polynomials). The new diagonal in units $m$ and the coefficient of $r_j r_k$ in the shared-index entry are
$$
 X=16\mathcal E(D_iD_j-v_i v_j W_{ij}^2)+a(v_k+v_l),\qquad
 C_{ij,ik}=16\mathcal E(D_i W_{jk}-v_i W_{ij}W_{ik})-a.
$$
The disjoint coefficient of $r_i r_j r_k r_l$ is unchanged. Form $Y$ from the four shared and one disjoint entries exactly as in [the original square test](WILSON_SYM27_STIFFNESS.md#5-a-local-inequality-on-arbitrary-fine-face-fields), using the shifted coefficients. Namely replace the coefficients in their own Bernstein bases by their absolute values, multiply by $v_j+v_k$ for a shared pair or $v_i v_j+v_k v_l$ for disjoint pairs, and sum. The integer replay verifies all 81 coefficients in degree two of
$$
                      18(m-X)-4m S-9Y\ge0.
$$
There are two zeros, at the origin and the full corner. As in that test the diagonal cost of each cross term is half its contribution to $Y$. Each Bernstein monomial is a squared modulus of a finite filter, and the factors $r_j,r_k$ with the midpoint phases become forward or backward half differences in the starting-vertex convention. Completing the signed squares proves (2) on arbitrary face data. The added positive matrix is itself retained as a square.

The threshold in (3) cannot be lowered even on exact fine curls. At the full corner the constrained normalized covariance on the three transverse directions is $1/9$. An independent link input with inverse cost $1/\kappa$ adds $16/\kappa$ there, by [the finite penalty calculation](WILSON_SYM27_SOFT.md#1-recursion-and-sharp-penalty-threshold). Equivalently $R\Pi_f R^*$ on the coarse curl image is $1/9$ there, with $\Pi_f$ projection onto fine curls. This follows from $d_c P=R d_f$ by inserting the fine inverse Wilson precision between the curls. Thus any cost with $1/9+16/\kappa>1$ fails on a real periodic test by taking real or imaginary parts. Linearizing a single step of (1) on those link directions and sending the amplitude to zero would imply (3) on these inputs, even after dropping the gradient saving. This proves the infimum assertion.

## 3. The nonlinear step

Let $A=D_{j+1}$, $D=D_j$, $f=\mathbf1_D\operatorname{Im}U_p$, $g=\mathbf1_A\operatorname{Im}V_P$, $z_e=\operatorname{Im} Z_e$ on the selected edges and zero elsewhere. Write $e_p=\sqrt{1-\operatorname{Re}U_p}$, $w_e=\sqrt{1-\operatorname{Re} Z_e}$ and $J=\sum_D e_p^3+\sum_e w_e^3$. Use straight two-step transport along coarse links in the fine field to define coarse differences $\nabla^U$, the transported curl $d^U$ and its adjoint. For example $(d^U z)_{ij}=\nabla_i^U z_j-\nabla_j^U z_i$. Use the same finite-path convention as in [the nonlinear calculation](WILSON_SYM27_ACTION.md#2-passing-a-finite-quadratic-identity-through-parallel-transport) for $R_U$.

On the selected outputs Taylor expansion in a bounded tree gauge gives
$$
  |g_P-(R_U f+d^U z)_P|\le C\sum_{\rm near}(e_p^2+w_e^2),\qquad
  \sqrt{1-\operatorname{Re}V_P}\le C\sum_{\rm near}(e_p+w_e).
$$
The first-order noise contribution is exactly the curl of $z$. These estimates hold also when the local sum is large, by boundedness and the convention at zero polar average. All near sets have bounded size and overlap. Consequently
$$
  \langle R_U f,g\rangle=\|g\|^2-\langle z,(d^U)^*g\rangle+O(J).
$$
Transport the finite squares of (2) as in [§2 of that calculation](WILSON_SYM27_ACTION.md#2-passing-a-finite-quadratic-identity-through-parallel-transport). Paths of the same bounded displacement differ by a sum of nearby face chords, so all errors in comparing products of two transports cost at most $CJ$ by the preceding pointwise bounds and the inequality for three factors. In the same way transport the flat identity $\|\nabla g\|^2=\|d_c^*g\|^2+\|d_{c,2}g\|^2$, where $d_{c,2}$ is the curl of a two-form. This gives
$$
 \|R_U^*g\|^2+\tfrac1{18}\|\nabla^U g\|^2\le\|g\|^2+CJ,\qquad
 \|(d^U)^*g\|^2\le\|\nabla^U g\|^2+CJ .
$$
Here $g$ is extended by zero, so these comparisons also cover boundary terms. Expand $\|f-R_U^*g\|^2$ and apply Young's inequality to the cross term with $z$. The result is
$$
 \|g\|^2+\|f-R_U^*g\|^2+
        (1/18-1/\kappa)\|\nabla^U g\|^2
 \ \le\ \|f\|^2+\kappa\|z\|^2+C_\kappa J .                            \tag{4}
$$
Since each parity of the flat $R^*$ takes constant face arrays to one quarter of the same array, its fine differences are bounded by a fixed finite sum of coarse differences. In the transported version the additional errors in each such subtraction are bounded by $C(\sum_{\rm near}(e+w))^2$. Therefore [the recovery of fine differences](WILSON_SYM27_ACTION.md#3-recovering-the-fine-differences) gives
$$
 H_j\le C(\|f-R_U^*g\|^2+\|\nabla^U g\|^2+J).
$$
Use $|\operatorname{Im}q|^2=2d(q)-d(q)^2$ and the local upper bounds, in particular $\|z\|^2\le2 W_j$. Equation (4) proves
$$
           E_{j+1}+c_\kappa H_j\le E_j+\kappa W_j+C_\kappa J.           \tag{5}
$$

## 4. Summation with a constant independent of depth

By [the four-dimensional cube estimate](WILSON_SYM27_ACTION.md#4-summing-the-nonlinear-error-without-a-loss-per-step),
$$
 J\le C\sqrt{E_j}(H_j+L_j^{-2}E_j)+W_j^{3/2}.
$$
While $E_j\le 2\eta$, absorb the gradient term in (5) by choosing $\eta_*$ small enough. It follows that
$$
 E_{j+1}+\tfrac12 c_\kappa H_j
 \le(1+C\sqrt\eta L_j^{-2}) E_j+(\kappa+C\sqrt\eta)W_j.
$$
Divide by the successive products of the coefficients of $E_j$ and sum. Since $\sum_{j<k}L_j^{-2}\le1/3$, every product is bounded by $1+C'\sqrt\eta$ uniformly. Choosing $\eta_*$ so that the resulting right side stays below $2\eta$ closes the induction and proves (1).

For a single target face take a final unit cube and its backward collars. Even without a smallness restriction its price is bounded by $C(E_0+\sum_j W_j)$ by (1) below the threshold and the trivial bound two above it. Summing over all possible target faces preserves the inequality up to an absolute factor since such backward neighborhoods have bounded overlap at each level. This comparison persists for arbitrary periods large enough to accommodate the chosen cubes, or by working on the periodic cover.

## 5. Reproduction

~~~sh
python3 -B scripts/wilson_sym27_noise.py | cmp - data/wilson_sym27_noise.json
~~~

The certificate checks the sharp polynomial inequality by exact integer arithmetic. The gauge transports and the nonlinear estimates are analytic arguments.
