# Periodic dissipation from a buffered variance inequality

28 December 2026 · Conditional proof for review · [Patch transport](WILSON_TORUS_PATCH_TRANSPORT.md) · [Multipliers and rational data](WILSON_BOX_MULTIPLIERS.md) · [Implication](WILSON_SLAB_PATCH_CRITERION.md)

## 1. Calculation at each window

Use the setup of [the patch lemma](WILSON_TORUS_PATCH_TRANSPORT.md). Fix $J$. Suppose its conclusion holds at every translate with one additive error $e_0$. The projections $D_i$ are on the original joint record with $Y_J$ held fixed. Let $q=P/L$, $K=K_J$, $E=\langle f,K f\rangle$, $|f|\le1$. For $V=\{0,\ldots,n-1\}^4$ choose one weight list of [the Fourier calculation](WILSON_BOX_MULTIPLIERS.md#3-the-numerical-certificates). Write
$$
    S=\sum_V w_z,\quad D_w=\sum_V w_z^2,\quad
    B_*=\frac{S^2}{D_w(n+2)^4},\qquad
    K'_a=\sum_{z\in V}w_zD_{a+z}.
$$
Here $a$ indexes a translated window. Since each $B_{a+z}^+$ lies in its translated $T_a$, the vector $K'_a f$ has conditional mean zero given the exterior of $T_a$ and $Y_J$. Complete the square against the residual after conditioning on that record. For $b>0$,
$$
  \begin{aligned}
    \|K'_a f\|^2
      &\ge 2b\langle f,K'_a f\rangle-b^2 V_{\mathcal Z_N}^J(T_a,f)\\
      &\ge 2b\langle f,K'_a f\rangle
           -\frac{b^2}{\gamma}\left(\sum_{z\in W}\|D_{a+z}f\|^2+e_0\right).
  \end{aligned}
$$
Use $b=\gamma S/(n+2)^4$ and sum on the torus to find
$$
 D_w^{-1}\sum_a\|K'_a f\|^2
           \ge \gamma B_* E-\frac{b^2}{\gamma D_w}q^4 e_0.         \tag{1}
$$

## 2. Periodizing the upper bound

Let $u_i=D_i f$. Two indices at circular maximum distance at least two have disjoint updated regions separated by at least $.46L$. No conditional factor touches both, so their interior kernels are independent given the common exterior and $Y_J$. Hence $D_i,D_j$ commute and
$\langle u_i,u_j\rangle=\|D_iD_j f\|^2\ge0$.

Use the finite autocorrelation $A$, positive definite correction $R$ and coefficients $\alpha,\beta$ of [the multiplier bounds (1)](WILSON_BOX_MULTIPLIERS.md#1-the-vector-inequality). On the torus use the representatives $d$ of least coordinate magnitudes. For $q>2n+12$ the autocorrelation of the weights is exactly $A(d)$, since there cannot be two representatives in the support of $A$. For the correction, cut each coordinate circle at a uniformly random grid location and apply the original kernel $R$ to differences of the representatives in the resulting fundamental cube. Average over these cuts. This gives a translation-invariant positive semidefinite kernel $R_q$, with
$$
   R_q(0)=R(0),\quad |R_q(d)|\le R(0),\quad
   |R_q(d)-R(d)|\le 40 R(0)/q \quad (|d|_\infty\le 5).
$$
Indeed the probability of cutting one of the four shorter arcs is at most $20/q$. For $|d|_\infty\ge6$, the rational tail bound $A(d)\le a_6<1-\beta$ gives $A(d)+R_q(d)\le\alpha$ directly. Thus the only possible errors are supported at the $11^4-1$ short nonzero displacements. Use
$\sum_i|\langle u_i,u_{i+d}\rangle|\le E$
separately at each. Adding the positive semidefinite form and using the sign for nonneighbors now yields
$$
    D_w^{-1}\sum_a\|K'_a f\|^2
        \le \alpha\|K f\|^2+(\beta+C_n/q)E,\qquad
        C_n=40(11^4-1)R(0).                                        \tag{2}
$$
This avoids identifying distant periodic copies of a pair with nonnegative inner product. In particular a negative nearest-neighbor pair across a seam is allowed.

## 3. Thresholds

Consequently if
$$
       \gamma>\frac{\beta}{B_*}
               =\left(\frac{n+2}{n}\right)^4\Gamma_n(0),
$$
then for sufficiently large $P$ we have uniformly
$$
 \boxed{\displaystyle
    \|K f\|^2\ge\lambda\langle f,K f\rangle-C q^4 e_0,\qquad
         \lambda=\frac{\gamma B_*-\beta}{2\alpha}>0.}              \tag{3}
$$
All parameters other than $P,N$ are fixed. The required $q$ can be taken larger than $2n+12$ and $2C_n/(\gamma B_*-\beta)$. Here are sufficient examples using the rational data, with the second column rounded strictly up and the fourth column strictly down.

| Inner side $n$ | Upper bound on $\beta/B_*$ | Choice of $\gamma$ | Lower bound on $\lambda$ |
|---:|---:|---:|---:|
| 24 | .144445 | $1/6$ | .005 |
| 32 | .079545 | $1/10$ | .005 |
| 48 | .034573 | $1/24$ | .001 |
| 64 | .019225 | $1/40$ | .001 |

The threshold is for the variance test on $(n+2)^4$ updates. The proof works for any parameters meeting the strict inequality, even if absent from the table. It bounds dissipation for arbitrary bounded readings with one absolute error. By itself it does not rule out weight at nearly zero rate.
