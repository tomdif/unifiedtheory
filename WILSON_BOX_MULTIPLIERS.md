# A positive Fourier correction for overlapping four-dimensional updates

27 December 2026 (New York) · Proof and exact coefficients for review · [Local test](WILSON_LOCAL_CUBE_CRITERION.md) · [Propagation](WILSON_BOX_PROPAGATION.md) · [Script](scripts/wilson_cube_threshold_checks.py) · [Rational record](data/wilson_cube_threshold_checks.json)

## 1. The vector inequality

Use a real Hilbert space and finitely supported vectors $u_i$ indexed by $\mathbb Z^4$, with
$$
              \langle u_i,u_j\rangle\ge0
                              \quad \text{if }|i-j|_\infty\ge2.
$$
For $V=\{0,\ldots,n-1\}^4$ choose real positive weights $w_z$ on $V$, extended by zero. Write $D_w=\sum w_z^2$ and $A(d)=\sum_z w_z w_{z+d}/D_w$. Suppose a real positive definite function $R$ on $\mathbb Z^4$ satisfies
$$
  \begin{aligned}
            1+R(0)&=\alpha+\beta,\\
            A(d)+R(d)&=\alpha&&(|d|_\infty=1),\\
            A(d)+R(d)&\le\alpha&&(|d|_\infty\ge2),
 \end{aligned}                                                      \tag{1}
$$
where $\alpha>0$. Then
$$
 \boxed{\displaystyle
   D_w^{-1}\sum_a\left\|\sum_{z\in V} w_z u_{a+z}\right\|^2
            \le \alpha\left\|\sum_i u_i\right\|^2+
                               \beta\sum_i\|u_i\|^2 .}             \tag{2}
$$
Indeed the expansion on the left uses the coefficients $A(i-j)$. Adding $R(i-j)$ increases the form weakly by positive definiteness. Now use (1) with the sign assumption at exactly the distances where an inequality occurs. For nearest sites a pointwise majorization would be insufficient since the inner products may be negative. This is the reason for the correction.

We use sums of short translated squared generators as in [finite-size criteria](https://arxiv.org/abs/1512.00088). For context [product weights for nearest-neighbor bond models](https://arxiv.org/abs/2612.35848) address a different graph. Here one box can interact with **all 80** sites at maximum distance one, including corner displacements. The correction below is designed for this larger set.

## 2. Application to a local dissipation inequality

Let $x=e^s\ge1$ and use $i_0$ for the time coordinate. Put
$$
       B_s=\frac{(\sum_{z\in V}w_z x^{-z_0})^2}
                      {D_w\sum_{z\in V} x^{-2z_0}},
       \qquad
       \Gamma_n(s)=\frac{\beta+54\alpha(\cosh s-1)}{B_s}.            \tag{3}
$$
Under [the local hypothesis](WILSON_LOCAL_CUBE_CRITERION.md#1-a-test-whose-support-stays-bounded-in-space-and-time), take $|h|\le H$ on the fine torus with bounded grid support. We work far enough from any periodic seam to translate every window touching this support. Set
$$
                  u_i=x^{i_0}D_i h,\qquad E_s=\sum_i\|u_i\|^2.
$$
Use an unwrapped grid containing all these updates. The algebra uses zero extension of the finite list of nonzero gradients. For fixed $n$ and large $D$ disjoint boxes at maximum index distance at least two share no plaquette, so their projections commute and $\langle D_i h,D_j h\rangle=\|D_iD_j h\|^2\ge0$.

For each $a$ let $K_a=\sum_{z\in V}D_{a+z}$ and $K'_a=\sum_{z\in V} w_z x^{z_0} D_{a+z}$. Use the [equal-rate argument, (3)](WILSON_BRIDGE_THRESHOLDS.md#2-a-sufficient-test-with-all-rates-equal) on this window. It applies to any finite set of the conditional projections. For fixed $b>0$ it gives
$$
       \|K'_a h\|^2
           \ge 2b\langle h,K'_a h\rangle
                         -(b^2/\gamma)\langle h,K_a h\rangle
                         -\epsilon',                               \tag{4}
$$
with $\overline{\lim}\epsilon'=0$ uniformly in the readings of bound $H$ and in the translates, using [the exterior substitution](WILSON_LOCAL_CUBE_CRITERION.md#2-boundary-readings-and-two-updates). In particular a sequence of local rates tending to zero does not require any division by those rates.

Multiply (4) by $x^{2a_0}$ and sum over the starts whose windows meet the support of the gradients. Take $b=\gamma(\sum w_z x^{-z_0})/(\sum x^{-2z_0})$. The left side becomes the numerator in (2). The main terms on the right become $\gamma D_w B_s E_s$. Applying (2) gives
$$
     \alpha\left\|\sum_i u_i\right\|^2
        \ge (\gamma B_s-\beta)E_s
              - \epsilon'\sum_a x^{2a_0}/D_w .
$$

We need the time-weighted dissipation
$$
     Q_s(h)=\sum_{i,j}x^{2i_0}\langle D_i h,D_j h\rangle
          =\sum_{i,j}\cosh(s(i_0-j_0))\langle u_i,u_j\rangle .
$$
Changing the coefficient one to the hyperbolic cosine costs at most $54(\cosh s-1)E_s$. Nonneighbors only contribute nonnegative corrections, and among the neighbors exactly $2\cdot3^3=54$ change their time index. Bound each inner product below by minus half the sum of squared norms. Consequently
$$
       \boxed{\displaystyle
       Q_s(h)\ge\lambda E_s-\frac{\epsilon'}{\alpha D_w}\sum_a x^{2a_0},
          \qquad \lambda=\frac{B_s}{\alpha}(\gamma-\Gamma_n(s)).}  \tag{5}
$$
Use the reflected weights or replace $s$ by $-s$ for the other direction. In the examples the weights are symmetric, hence $B_{-s}=B_s$. In particular a strict improvement on $\Gamma_n(0)$ permits some positive $s$ by continuity.

## 3. The numerical certificates

All ten examples use $w_z=\prod_{j=0}^3 l_{z_j}$ for symmetric positive integer lists $l$ in the [record](data/wilson_cube_threshold_checks.json). Write
$$
          a_d=\frac{\sum_i l_i l_{i+d}}{\sum_i l_i^2}
                                 \qquad(d\ge0),
$$
with zero extension as above. Then $A(d)=\prod_j a_{|d_j|}$. For $g\in\{-6,\dots,6\}^4$ put
$$
       R_g(d)=\frac1{24}\sum_{\pi\in S_4}\prod_{j=0}^3
                       T_{|d_j|}(g_{\pi(j)}/6),\qquad
        T_0(y)=1,\quad T_1(y)=y,\quad T_{i+1}(y)=2yT_i(y)-T_{i-1}(y).
$$
Each factor equals $\cos(d_j\arccos(g_{\pi(j)}/6))$. Equivalently the product is the mean of characters with independent choices of signs in the four frequencies. Thus each $R_g$ is positive definite and bounded by one in modulus. Permuting only distinct lists gives the same average.

Take $R=\sum_{r=1}^4 c_r R_{g_r}$. The record gives each $g_r$ and exact rational $c_r$. For example at $n=32$ the four lists are
$$
       (-6,-6,3,3),\quad (-6,-6,4,4),\quad
       (-4,-4,-3,-3),\quad (-4,-3,-3,-3).
$$
To reproduce the coefficients solve for $\alpha,c_1,\ldots,c_4$ by equality in (1) at the four sorted absolute nonzero patterns with entries zero or one and at $(0,0,0,2)$. The [replay](scripts/wilson_cube_threshold_checks.py) checks invertibility, positivity and all identities exactly. Set $\beta=1+R(0)-\alpha$. For each $n$ it verifies $a_d$ decreasing through $a_n=0$ and $a_6<1-\beta$. Thus any displacement with a component of modulus at least six satisfies (1), since $R(d)\le R(0)$. The remaining 126 sorted patterns, including the origin, are checked rationally.

The [threshold table](WILSON_LOCAL_CUBE_CRITERION.md#1-a-test-whose-support-stays-bounded-in-space-and-time) rounds $\Gamma_n(0)$ strictly up to a multiple of $.001$. For its mass examples, the code checks (3) with $\cosh s=(x+1/x)/2$ exactly. At $n=32$ the checks give
$$
    .062415<\Gamma_{32}(0)<.062416,\qquad
    .062462<\Gamma_{32}(\log(1001/1000))<.062463 .
$$
The coefficients are sufficient, with no assertion of optimality.
