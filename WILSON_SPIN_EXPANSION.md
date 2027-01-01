# The Wilson spin form on a growing box in the regular gauge

27 December 2026 · Proof for review · [Exact Hessian](WILSON_SPIN_HESSIAN.md) · [Potential law](WILSON_TRANSVERSE_APPROXIMATION.md) · [Cell problem](WILSON_SPIN_CELL_PROBLEM.md)

## 1. Ordinary finite differences and scaling

Take $d=3$ or $4$, $h=1/\sqrt b$, $mh\to L\in(0,\infty)$ and all periods greater than $400m$. Use the gauge and the deterministic subsequence properties of [the potential law §3](WILSON_TRANSVERSE_APPROXIMATION.md#3-deterministic-consequences-on-selected-samples) on a surrounding cube of side $3m$. Take tangent fields on the internal links of the middle cube of side $m$, extended by zero. They are expressed in this same gauge, rotating each $f_i(x)$ by the vertex rotation at $x$. This is an isometry intertwining the forms and the exact horizontal constraint. Include all touching faces. All sums and norms have weight $m^{-d}$. In particular when writing $H$ as a form we take the price with that weight. Eigenvalues use this same weight on fields.

Write $S_\ell$ for ordinary positive unit translation, $\delta_\ell=I-S_\ell$, $q_{\ell i}=\delta_\ell f_i/h$ and $q_0=\sum_i \delta_i^* f_i/h$. Thus $q$ tends distributionally to the negative derivative and $q_0$ to the positive divergence on smooth limits. Put
$$
 (\mathcal A f)_{\ell i}=-2 X_\ell\times f_i,\qquad
                  R f=2\sum_i (S_i^* X_i)\times f_i ,
$$
where $u$ denotes links in the selected gauge and $X=\operatorname{Im}u/h$. Use $Z=\operatorname{Im}P/h$ there. Set the local quadratic field
$$
     Q_{ij}=\sum_{s<t} v_s\times v_t,\qquad
       (v_1,v_2,v_3,v_4)=(X_i,S_i X_j,-S_j X_i,-X_j).
$$
Then on faces in the interior
$$
                Z_{ij}=\delta_j X_i-\delta_i X_j+h Q_{ij}
                                           +O(h^2\mathcal X_*^3),      \tag{1}
$$
where $\mathcal X_*$ bounds the sum of absolute link fields $X$ in a fixed finite neighborhood. Indeed each link quaternion has positive real part for large $b$ and the difference of that real part from one costs $h^2|X|^2$. Expand its imaginary product, using $h\max|X|=o(1)$. We also have $|Z_{ij}|\le C\mathcal X_*$ and $1-\operatorname{Re}P\le C h^2\mathcal X_*^2$.

## 2. Coefficients

For $i<j$ define an edge array for that face type by
$$
              K_{\ell,ij}={\bf1}_{\ell=i}S_i X_j-
                                         {\bf1}_{\ell=j}S_j X_i .
$$
It satisfies $\sum_\ell\delta_\ell^* K_{\ell,ij}=\delta_j X_i-\delta_i X_j$. Define two edge arrays $B^0 f,B^1 f$ with output labels $\ell,k$, by summing the following additions for each $i<j$. Unlisted entries contribute zero.
$$
 \begin{array}{rlrl}
 (B^0 f)_{j i}&\mathrel{+}=Z_{ij}\times(-f_i+2f_j),
 & (B^0 f)_{i j}&\mathrel{+}=Z_{ij}\times(f_j-2f_i),\\
 (B^1 f)_{\ell i}&\mathrel{+}=-4 K_{\ell,ij}\times f_j,
 & (B^1 f)_{\ell j}&\mathrel{+}=4 K_{\ell,ij}\times f_i .
 \end{array}
$$
In the second row sum over $\ell$. Put $B=B^0+B^1$ and $W=\mathcal A+B$. For a site list $v=(v_i)$ define the random quadratic
$$
 \begin{aligned}
 C(v)&=|\mathcal A v|^2+2(\mathcal A v)\cdot(B^0 v)\\
     &\quad+\sum_{i<j}\left\{
       4[(Z_{ij}\cdot v_i)(Z_{ij}\cdot v_j)-|Z_{ij}|^2v_i\cdot v_j]
                         +8Q_{ij}\cdot(v_i\times v_j)\right\}.
 \end{aligned}
$$

## 3. Expansion with a relative error

With a deterministic $\epsilon_b\to0$ along the selected realizations, simultaneously for all such $f$,
$$
 \boxed{\begin{aligned}
  b H_{1,U}(f)&=\|q\|^2+2\langle q,W f\rangle
                      +m^{-d}\sum_x C_x(f_x)
                      +O(\epsilon_b)(\|q\|^2+\|f\|^2),\\
  h^{-1}B_U f&=q_0+R f+e,\qquad
                         \|e\|\le\epsilon_b(\|q\|+\|f\|).
 \end{aligned}}                                                       \tag{2}
$$
The second line also gives the penalty-$\tau$ form by adding $(\tau-1)\|q_0+R f\|^2$ up to the same type of error at fixed $\tau$.

Here are estimates justifying the expansion. The cell norms satisfy
$$
       \|f\|_4\le C(\|q\|+\|f\|),\qquad
       \|f\|_r\le \epsilon\|q\|+C_{\epsilon,r}\|f\|,
                     \qquad 2\le r<4 .                               \tag{3}
$$
Interpolate the zero-extended array multilinearly between cell centers, with mesh $L/m\sim h$. On each mesh cube the continuous $L^r$ norm to the power $r$ is comparable to the weighted sum of corner powers by fixed-dimensional norm equivalence. Its squared gradient integral is bounded by a constant times the scaled edge cost by differentiating the interpolant. Use the ordinary Sobolev embedding into $L^4$ in dimensions three and four on a fixed enlargement and interpolate with $L^2$. The same argument or piecewise constant block averaging proves precompactness of bounded sequences in $L^2$, hence also all $L^r$ for $2\le r<4$.

The scaled transported difference equals $q+\mathcal A f$ up to terms bounded pointwise by $C h(\mathcal X_* |q|+\mathcal X_*^2 |f|)$ with fixed shifts allowed. Expand $\operatorname{Ad}_u v=v+2h X\times v+O(h^2|X|^2 |v|)$ and substitute the initial for the terminal value in the linear term. For $B_U$ use the adjoint shift, giving the coefficient at $x-\hat i$ in $R$. The errors are $o(1)(\|q\|+\|f\|)$ in norm by (3), $h\|\mathcal X_*\|_\infty=o(1)$ and bounded $\|\mathcal X_*\|_{32}$. The coefficients multiplying $f$ have the same bounded 32nd norm, so the main terms are bounded in $L^2$ by $C(\|q\|+\|f\|)$.

In [the exact identity (3)](WILSON_SPIN_HESSIAN.md#3-the-second-spin-contribution) put $F=h Z$ and multiply by $h^{-2}$. First separate $8h^{-1}Z_{ij}\cdot(f_i\times f_j)$. Of the remaining spin terms linear in $F$, the ones with one difference give exactly $2\langle h^{-1}D_U f,B^0 f\rangle$ after replacing $p$ by one. The final quadratic in $F$ gives the displayed $Z$-quadratic in $C$ on setting $c=f_i,r=f_j$. Every resulting error is bounded in absolute sum by a constant times
$$
    (h\|\mathcal X_*\|_\infty+h^2\|\mathcal X_*\|_\infty^2)
                     (\|q\|^2+\|f\|^2)
        + C h\,m^{-d}\sum_x \mathcal X_*^3 |f_x|^2 .
$$
Indeed terms with two differences use the supremum bound, those with one difference and two powers of the field use Cauchy against $\|\mathcal X_* |f|\|_2$, and replacing $p$ by one in the leading term uses the last sum. All these costs vanish relative to the indicated norm by (3).

Finally in the separated term use (1). The quadratic part gives the $Q$-term in $C$ and the error costs the same last sum. For the linear part, discrete summation by parts gives the pairing of $8K_\ell$ with
$$
   h^{-1}\delta_\ell(f_i\times f_j)
      =q_{\ell i}\times f_j+f_i\times q_{\ell j}
                                     -h q_{\ell i}\times q_{\ell j}.
$$
Its first two terms give $2\langle q,B^1 f\rangle$ and the last is negligible by $h\|\mathcal X_*\|_\infty=o(1)$. This proves (2). In particular the $B^1$ term uses the **ordinary** difference $q$, which explains its absence from $C$.

## 4. Uniform lower control

Cauchy, $\|W\|_{32}\le C$ and the quadratic coefficient bound $\|C\|_{16}\le C'$ (using the matrix of the quadratic) together with (3) imply
$$
       b H_{1,U}(f)\ge \tfrac12\|q\|^2-C_0\|f\|^2,\qquad
       |b H_{1,U}(f)|+\|h^{-1}B_U f\|^2\le C_1(\|q\|^2+\|f\|^2).
                                                                         \tag{4}
$$
For the first, take the $L^{32/15}$ interpolation allowance for $f$ small enough before absorbing the mixed product. Thus for every fixed $\tau\ge1$ and also on the horizontal space, bounded norms and energies bounded above imply ordinary discrete $H^1$ control. This fact will allow varying the tested fields with the entire sample.
