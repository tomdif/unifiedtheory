# A separated-point expansion with the distance power at every order

29 December 2026 · Proposed proof for review · [Price](WILSON_ALL_ORDER_FACE_PRICE.md) · [Spectrum](WILSON_POLYNOMIAL_WILSON_SPECTRUM.md)

## 1. Statement

Let $X_f=b(1-\operatorname{Re}U_f)$ in a periodic Gibbs state on $\mathbb Z^4$ for isotropic $SU(2)$ Wilson, $B=\sqrt b$. Denote subtraction of the ordinary mean by a circle. Fix $k\ge2$ and a list $\mathbf f=(f_1,\ldots,f_k)$ with
$$
                 m=1+\min_{i<j}|x(f_i)-x(f_j)|_\infty ,
$$
where $x(f)$ is the face base. Repeated faces are allowed. We obtain real coefficients $a_j(\mathbf f)$ independent of coupling and state with
$$
 \begin{aligned}
   |a_j(\mathbf f)|&\le C_{j,k}(1+\log m)^{C_{j,k}}m^{-4k},\\
   a_0(\mathbf f)&=\mathbb E_G\prod_i
                         \left(\tfrac12 |(dG)_{f_i}|^2\right)^\circ ,
 \end{aligned}                                                       \tag{1}
$$
where $G$ has independent colors of covariance $C=P/\lambda$. For any fixed $K\ge1$, $J\ge0$ and lists in a cube of diameter at most $S=B^K$, we claim
$$
 \boxed{\displaystyle
 \left|\mathbb E\prod_i X_{f_i}^\circ-\sum_{j=0}^J b^{-j}a_j(\mathbf f)\right|
       \le C_{J,k,K} m^{-4k} b^{-J-1}(1+\log m)^{C_{J,k,K}} .}        \tag{2}
$$
The same estimate holds in any fixed $L^p$ for the conditional expectation given information beyond a sufficiently large fixed multiple of $B^{K+J+2}$ about the list, with constants also depending on $p$. We give a more local version in §3.

The positive orders have even powers of $g=1/B$. To keep these powers, propagate one product insertion past the length where its individual factors begin to interact. Comparing each random smoothed curl to its leading Gaussian separately need not retain this feature.

## 2. Propagating the product

For each fixed truncation through $g^N$ use the formal constant
$$
                 c(g)=\sum_{2j\le N} c_{2j} g^{2j}
$$
of [the single price](WILSON_ALL_ORDER_FACE_PRICE.md#1-statements). Use the local flow with $\tau=0$ and the single **combined** insertion
$$
                h_s=\left[\prod_i (X_{f_i}-c(g))\right]_s.           \tag{3}
$$
Its field degree at order $n$ is at most $n+2k$. This follows by the same differential equation (6) of [the joint flow](WILSON_JOINT_LOCAL_FLOW.md#2-bare-functions-and-finite-polynomials), with the degree lowered by two in each joining term. It uses the union of $C_{N,k}r$ neighborhoods of the faces, $r=2^s$, by the same induction in order and degree. In estimates on this union, the smoother cutoff of a test field can be taken on the union of fixed enlargements. For instance take one minus the product of one minus each smooth plateau. The number of neighborhoods is fixed. The Gaussian maximum in the [norm estimate (3)](WILSON_JOINT_POWER_COUNTING.md#1-claim-and-norms) uses $O_{N,k}(r^4)$ sites even when the total diameter is much greater. Hence the constants of that estimate are unchanged up to dependence on $k,N$.

Choose $c_*>0$ sufficiently small depending on these orders and put $r_0=\max(1,c_*m)$ and $s_0=\log_2 r_0$. Through $s_0$,
$$
                   h_s=\prod_i ([X_{f_i}]_s-c(g)).                   \tag{4}
$$
For $r_0=1$ this holds at zero. Otherwise the individual ranges are disjoint with separation exceeding the range of $\dot A_s$. Hence the cross terms of $L_{\dot A_s}$ between the factors vanish on that interval. The transport term $\mathcal D_{\dot A_s}(\cdot,F_s)$ on even factors obeys the product rule. Thus the product solves exactly the same triangular polynomial equations, with the same initial value. This proves (4).

Below and at $r_0$ the full $N_r$ norm of (3), including its constant, is $\lesssim_{\log} r^{-4k}$ by (4) and the three estimates for the [single insertion](WILSON_JOINT_POWER_COUNTING.md#4-a-single-plaquette), including convergence of its constants. Here and below $\lesssim_{\log}$ means a fixed power of $1+\log r$ times a fixed constant. Above $r_0$ we claim
$$
 \begin{aligned}
      N_r(h_s-h_s(0))&\lesssim_{\log} m^{-4k}(r_0/r)^2,\\
      |h_s(0)-a(g;\mathbf f)| &\lesssim_{\log} m^{-4k}(r_0/r)^2,\\
               |a(g;\mathbf f)|&\le C(1+\log m)^C m^{-4k}            \tag{5}
 \end{aligned}
$$
coefficient by coefficient, where $a(g;\mathbf f)$ is a limiting formal constant.

For the first line start at $s_0$, induct in $g$ degree and then decreasing field degree. Every nonconstant field degree $l$ is at least two by common color symmetry. The constant is never used in the sources. At length $u\ge r_0$, both the contraction and the product sources are $\lesssim_{\log} m^{-4k}(r_0/u)^2$ by the preceding degrees, the norm estimate and the force bound $O_{\log}(u^{-3})$. The product uses a positive order of the force. Rescaling to $r\ge u$ gains $(u/r)^l$, proving the first line with at most one extra logarithm. This also applies to the initial term at $s_0$ by $r_0\asymp m$. The constant derivative comes only from the contraction of field degree two. Its bound integrates over $s\ge s_0$, giving the other two lines. For each time take the auxiliary torus large enough for all stencils, which stabilize by locality.

The constants have only even powers by sign reversal as in the single insertion and are independent of the truncation once it includes their order. Define $a_j$ by their $g^{2j}$ coefficients. At order zero only the free contraction with $C_s$ remains, with $c_0=3/4$. Taking $s\to\infty$ on each fixed finite list proves the formula for $a_0$ by convergence of the free covariances. This proves (1).

## 3. Actual products and exterior information

Choose $1\le R\le B^{K+J+2}$ with $R\ge m$ and a cube containing the list and all stencils through length $R$, with sufficient fixed margins proportional to $R$. Let $\mathcal E$ be any exterior information. Fix
$$
            D_0=(8k+20)(K+J+3),\qquad
               N=\lceil4D_0+12\rceil,\qquad
               \omega=1/(100(k+1)).
$$
In [the weak comparison](WILSON_JOINT_WEAK_ESTIMATE.md#1-parameters-and-claim) use final exponent $K+J+2$. These parameters may be used on a whole cube of side comparable to $R$ when the diameter is $O(R)$. For a greater total diameter take a cube of side $O(B^{K+J+2})$ containing all the required neighborhoods. The proof of that comparison is unchanged with a larger box, since the chart bounds hold by [the induction](WILSON_POLYNOMIAL_WILSON_CHARTS.md#1-claim), all counts are polynomial and all kernel formulas require only the interior margins.

Here are the details for a product in place of one marked face. Equations (4) and (5) give norm $O((1+\log r)^C)$ at all lengths for every fixed coefficient. The time-zero Taylor remainder is $O_p(B^{-N-1+(N+1+2k)\omega})$, by bounded analyticity of the local exponential coefficients on the cutoff and expansion of the finite product. In the [weak iteration](WILSON_JOINT_WEAK_ESTIMATE.md#2-sizes-after-pairing) the mark derivative row after the shell has norm in every fixed moment at most
$$
                   C_p(1+\log r)^C r^3 B^{2k\omega}
$$
after ordinary pairing substitutions. The residual of the mark has terms of total order $n>N$ with at most $n+2k$ fields. By the norm product estimate and cancellation of $r^3$ against the force, each term costs at most
$$
                 C_p(1+\log r)^C B^{-(1-\omega)n+2k\omega}.
$$
The product of the derivative row with the earlier-force error is treated as in §3 of the weak comparison, costing at most $C_p(1+\log B)^C r^3 B^{2k\omega-\chi N}$, $\chi=1-4\omega$. The largest radius is polynomial with the stated exponent. Thus all integrated and initial errors cost at most $C_p B^{-D_0}$.

At $r=R$ use (5). For positive $n$ the evaluated nonconstant cost gains $B^{-n+(n+2k)\omega}\le1$ compared with the norm bound, again after the pairing substitutions. At order zero the only inputs needed are the individual curls $dY_s$ at the fixed face bases. They have $O_p(R^{-2})$ by (2) of the chart induction and the real bridge. More explicitly at order zero $h_s$ is a contraction of a polynomial in those curls. For $R\ge r_0$, start this contraction at $s_0$, where by (4) each factor consists of its half-square plus a constant of size $O(m^{-4})$. The additional covariance $d(C_s-C_{s_0})d^*$ is bounded entrywise by $C m^{-4}$ by the free symbol bound for $M_{s_0}$. Therefore each monomial with $l\ge2$ remaining curl inputs contributes $O_p(m^{-4k}(m/R)^{2l})$. This proves the needed bound without a sup estimate loss at order zero. The constant tail is covered by (5).

Finally, replacing the deterministic centering $c(g)$ by the ordinary centering for each face costs $O_p(B^{-D_0})$ after conditioning. Indeed (2) of [the price proof](WILSON_ALL_ORDER_FACE_PRICE.md#1-statements) at order $\lfloor N/2\rfloor$ gives the required deterministic accuracy, and even the crude bound $|X_f|\le 2B^2$ for the other $k-1$ factors suffices. The larger radii used for this ordinary mean comparison occur in the infinite lattice. For the constant terms above $J$ use (1). We conclude that
$$
 \left\|\mathbb E\!\left[\prod_i X_{f_i}^\circ\mid\mathcal E\right]
                    -\sum_{j=0}^J b^{-j}a_j(\mathbf f)\right\|_p
   \le C_p m^{-4k}\left[
       (1+\log R)^C(m/R)^2
                   + b^{-J-1}(1+\log m)^C\right] .                  \tag{6}
$$
Taking $R=B^{K+J+2}$ absorbs the first error in the second since $m\le 1+B^K$. This proves (2). At a fixed list the coefficients are uniquely determined by the ordinary expectations. Uniformity for moving lists only applies within each specified polynomial range. In particular a correlation smaller than every order retained in the expansion is not controlled relatively by this estimate.

