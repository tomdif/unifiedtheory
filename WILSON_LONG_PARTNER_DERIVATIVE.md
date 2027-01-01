# The partner derivative on a long Wilson path using local insertions

29 December 2026 · Proof for review · [Local force](WILSON_INNER_FORCE_IN_LARGE_CHART.md) · [Shared paths](WILSON_SHARED_PATH_LOADS.md) · [Other derivative](WILSON_SHORT_SUFFIX_EXPANSION.md)

## 1. The two comparisons

Work under [the scales and estimates (1)–(4)](WILSON_INNER_FORCE_IN_LARGE_CHART.md). The test $w$ has entries at most $C s^{-4}$ in a box of side $C s$. Its working section $P$ has side comparable to $L$ and room for the short and corrected stencils at those faces. Use a larger box $Q\subset P$ of side $O(s)$ containing their insertion coordinates. Put $H_i=I-P_i$, where $P_i$ is one of the following.

* Rotation along a path of length $O(L)$ from the root $o$ to the face base $i$ in the working frame. The path has a time prefix followed by noiseless normalized transverse midpoint products as in [the earlier comparison](WILSON_PATH_INSERTION.md#1-comparison-of-frames), with monotone coordinate segments and the bound $C(1+|i-e|)$ for the suffix length at every occurrence of $e$.
* Change to a second section $P'$ also of side comparable to $L$ and containing the tested faces. Choose a common root $o$ in their intersection. The second section may end at a tested face.

Write $b_i(e)$ for the sum of occurrence counts and a sufficiently large fixed multiple of $K_3(i,e)+K_3(o,e)$, using zero occurrences for a frame change. By the kernel estimates of [the chart differential](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart) and path equivariance
$$
          \|H_i\|_p\le C_p\theta,\qquad |D_e H_i|\le C g b_i(e).
                                                                    \tag{1}
$$
In the second estimate work on the smooth chart and apply the usual negligible cutoff convention. Occurrences at a fixed input are evaluated with the frame frozen. The remaining generator terms are only at endpoints. The bound in (1) holds also for ordinary subproducts on the first type of path with their respective endpoints and occurrence lists.

Fix a unit output vector $z$, a color basis $u_\alpha$ and put
$$
   Y=z\cdot\sum_j w_j H_j F_j,\qquad
   V=\sum_{i,\alpha} w_i (z\cdot H_i u_\alpha) V_{i,u_\alpha}.
$$
The velocity $V_{i,u}$ is from the second approximation in (3) of the local force calculation. Our claim is
$$
              \boxed{\displaystyle D Y(V)=O_{p,\ell}(\theta s^{-4}).}       \tag{2}
$$
This estimates the coefficient when one of the other factors $Y$ receives the derivative from the first adjoint. In $D Y(V)$ the velocity is inserted at its value at the current point.

## 2. Derivatives of the combined velocity

Write $V=\theta s^{-3} r^{-1} h$, so $h$ vanishes outside $Q$, and use $R_e(k)$ and the meaning of a regular envelope from [the shared paths calculation](WILSON_SHARED_PATH_LOADS.md). We have
$$
 \begin{aligned}
    \|h_e\|_p&\lesssim_\ell1,\qquad
    \|(dh)_j\|_p\lesssim_\ell s^{-1},\\
    \|D_k h_e\|_p&\lesssim_\ell B_e(k)+R_e(k),\qquad e,k\in Q        \tag{3}
 \end{aligned}
$$
where $B_e(k)$ is regular. The first bounds follow by summing the coefficient estimates in (4) of the localized force with $s^3 |w_i|$. The third and second power kernels then cost $C$ and $Cs$ respectively. The curl costs $C\ell/s$ for the leading part and $C g\ell$ for the correction. In differentiating $H_i/\theta$, use (1) and the bound $K_3(i,e)+gK_2(i,e)\le C K_3(i,e)$ for the velocity entries in $Q$. This gives $R_e(k)$.

The derivative hitting any log at $l$ of the correction gives the bound
$$
      C_p\ell^C g\sum_{l\in Q} K_3(l,e)
           \big(K_4(l,k)+g K_3(l,k)+g K_3(o,k)\big).
$$
Indeed the previous $K_3(i,l)$ kernel sums to a bounded number with the $s^3|w_i|$ weights. This bound is regular since the unweighted sum costs $C_p\ell^C g s(1+g s)$, and the sum with weight $s K_3(y,k)$ is at most
$$
    C_p\ell^C g s\sum_{l\in Q} K_3(l,e)
                 \big(K_3(l,y)+g K_2(l,y)+g K_2(o,y)\big)
                          \lesssim_\ell 1.
$$
Here $g s\le1$. The same estimates (3) on values and derivatives apply to the inputs $h'_e=P_e h_e$ restricted to $P'$ and zero off the intersection. The extra relative rotation derivative has regular bound $C g(K_3(e,k)+K_3(o,k))$. A curl bound is not needed for $h'$.

## 3. A second derivative through the frame

Let $D_h$ denote the derivative with raw input $r^{-1}h$ and write $Z_y=\zeta_y(h)/s$ with the mean-zero convention of the working frame. For the other frame use $h'$ and the same normalization by $s$. In either case
$$
       \|Z_y\|_p\lesssim_\ell1,\qquad
       \|D_k Z_y\|_p\lesssim_\ell B_y(k)+
                     \frac1s\sum_{e\in Q}K_3(y,e) R_e(k),          \tag{4}
$$
for a regular $B_y$. This follows from [the restricted calculation in §3](WILSON_LONG_PATCH_MOMENTS.md#3-testing-faces) with the added nonregular term of (3). More explicitly $\|\zeta_y(h)\|_p\lesssim_\ell s(1+|y-y_0|/s)^{-3}$ about the center $y_0$ of $Q$. The term in (6) of the large-frame differential from differentiation of the log coefficients therefore has both regular bounds as in that restricted calculation. The direct derivative of $h$ goes through a kernel at most $C K_3(y,e)/s$ on $Q$, with absolute sum bounded. This proves (4). Subtracting $Z_o$ gives the rooted statement with the additional kernel $K_3(o,e)$.

By the exact face derivative we have
$$
            D_h(H_j F_j)
                = H_j\big((d h)_j+O_{p,\ell}(g)\big)+g s C_j F_j,
                                                                    \tag{5}
$$
where $C_j$ satisfies (4) of [the shared paths calculation](WILSON_SHARED_PATH_LOADS.md#2-a-coefficient-test-with-an-averaged-derivative-bound). Indeed the bracket from restoring the frame is a product of $H_j$ and the normalized parameter difference in (4) after removing $g s$. For $D_h H_j/(g s)$ in the frame-change case, use the two endpoint formulas and (4). All rotations multiplying them have regular derivative envelopes, by summing $g K_3$ on $Q$ and taking its products with $s K_3$.

In the path case the frozen part of $D_h H_j/(g s)$ is $1/s$ times the sum over occurrences $e$ in $Q$ of products with one input $h_e$. Before and after the hit there are two subproducts of the path. Their derivatives at $k\in Q$ have regular bounds by (1), since the length **in $Q$** is $O(s)$ even if their original lengths are $O(L)$. Derivatives of the local factors at the hit have regular bounds as well, by smoothness in the bounded number of entries $g a_l$ and the raw log derivative. When the derivative hits $h_e$ itself, the second term from (3) costs at most
$$
                         \frac{C}{s}\sum_{e\in Q} b_j(e)R_e(k).
$$
Thus the full coefficient in (5), including the endpoint terms, meets the hypotheses. All derivative estimates for these products use fixed higher moments when needed. No conditioning on path data is taken.

## 4. Partner cost

In $\sum_j w_j D_h(H_j F_j)$ the first part of (5) has size $O_{p,\ell}(\theta/s)$ by (1) and (3). For the second use (5) of the shared paths calculation, giving $O_{p,\ell}(g)$. Restoring $\theta s^{-3}$ yields
$$
                 D Y(V)=O_{p,\ell}\!\left(
                    (\theta^2+g s\theta)s^{-4}\right)
                    =O_{p,\ell}(\theta s^{-4}).
$$
This proves (2). In particular the square root of the moment coefficient saves a factor $B^{-1/5}$ up to logarithms over the scale $s^{-2}$.

