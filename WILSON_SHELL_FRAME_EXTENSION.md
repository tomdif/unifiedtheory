# Comparing Coulomb frames in nearby fields and extending their relative rotations

30 December 2026 (New York) · Proposed proof for review · [Distance estimate](WILSON_SELECTED_CHART_DISTANCE.md) · [Application](WILSON_SELECTED_SHELL_CHARGE.md)

## 1. What will be differentiated

Let $P_n$ be the open lattice cube of maximum radius $32n$ about zero. In this note $n$ ranges from a dyadic $n_0$ to a dyadic $M$ in factors of two. A field is good on $P_n$ if it admits a Coulomb representative with unscaled principal logs $u=d^*\Theta$, $\|u\|_\infty+\|\Theta\|_\infty\le t$, where $\Theta=T^*u$ on that cube. Take $t\log(2M)$ sufficiently small. The good set is compact by the log and vertex parametrization and contains the identity.

We construct matrices $A_n(x;U)$ for $|x|_\infty\le 4n$, acting from the physical color at $x$ to the root color. They are contractions on **all** input fields and are Lipschitz in the product round metric with constant at most $C(1+\log(n/n_0))$. Suppose there are good $W^n$ on the respective cubes with
$$
               \|U-W^n\|_{\ell^2(P_n)}\le n\eta .
$$
Use product chord norms and counting measure. Write $C_n(x)=\operatorname{Ad}_{h^n_x}$ where $h^n_y W^n_{yz}(h^n_z)^{-1}=\exp u^n_{yz}$. The constant rotations of these frames can be chosen with $C_{n_0}(0)=I$ so that, for $D_n=\{|x|_\infty\le4n\}$,
$$
 \boxed{\begin{aligned}
   \|C_n-C_{n/2}\|_{\ell^2(D_n)}
                        &\le C n^2(\eta+t\log(2M))\qquad(n>n_0),\\
   n^{-2}\|A_n-C_n\|_{\ell^2(D_n)}
                        &\le C\big(n_0\eta+(1+\log M)(\eta+t\log(2M))\big).
 \end{aligned}}                                                       \tag{1}
$$
The first line uses the frames where defined on their full cubes. The second line controls the root mean square over the shell. A single anchor at the root at each new length could cost $n\eta$ at that length. Only the initial length pays this price.

## 2. Stability with a source on the overlap

Compare two good fields $W,W'$ on the same cube, or on two successive cubes with the same center. Write $I$ for their intersection, of diameter comparable to $n$, $p_l=|W_l-W'_l|$ on it and $h_y=h'_y(h_y^{\rm old})^{-1}$ for the transition. Abbreviate $K_j(x,l)=(1+|x-l|_\infty)^{-j}$, using link tails. Write $\bar h$ for the arithmetic mean of the quaternion components. We estimate the oscillation by the link discrepancies and a boundary term.
$$
   |h_y-\bar h|\le C\sum_{l\subset I}K_3(y,l)p_l
                    +C t\log(2n)\,\mathbf1_{\rm unequal\ boxes}.     \tag{2}
$$
There is no boundary error for equal boxes.

Indeed for $l=(y,z)$, $h_z$ differs from $e^{-u'_l}h_y e^{u_l}$ by at most $p_l$. Differentiate $e^{-s u'_l}h_y e^{s u_l}$ in $0\le s\le1$. Its derivative is the initial derivative multiplied on the left and right by unit factors within $Ct$ of identity. Hence
$$
     D h_l=h_y u_l-u'_l h_y+E_l,\qquad
                           |E_l|\le C(t|D h_l|+p_l).
$$
The [open product rule](WILSON_PRIMITIVE_GAUGE.md#1-a-product-rule-on-an-open-cube) writes the two principal terms as an adjoint curl plus an error bounded by $Ct$ times neighboring gradients of $h$. On unequal boxes there is also a $Ct$ error at the artificial boundary, from missing face incidences of the larger primitive.

Apply $DJ$ for the open mean-zero inverse gradient $J$ on $I$, which kills the adjoint curl. By the [boundary kernel estimates](WILSON_OVERLAP_ROTATION.md#2-boundary-kernels-on-the-intersection), writing $\rho$ for the capped distance plus one to the artificial boundary, the resulting inequality is
$$
    |Dh|\le C K_4 p+C t K_4|Dh|
                    + C t\,\rho^{-1}\mathbf1_{\rm unequal\ boxes}.
$$
All bounded shifts cost a fixed factor. The kernel convolution $K_4 K_4\le C\log(2n) K_4$ follows by splitting according to which distance is larger, then summing the other kernel. Also $K_4\rho^{-1}\le C\log(2n)\rho^{-1}$. Iteration absorbs the feedback since the row sum of $Ct K_4$ is below $1/2$ for sufficiently small $t\log(2M)$. This gives $|Dh|\le C K_4 p + C t\rho^{-1}\mathbf1_{\rm unequal\ boxes}$. Apply $J$ to the original decomposition. Using $K_3K_4\le C\log(2n)K_3$, the boundary estimates $K_3\rho^{-1}\le C\log^2(2n)$ and the $K_3$ boundary row sum $C\log(2n)$ proves (2). For the mixed kernel convolution, bound the region where the first distance is at least half the separation by summing $K_4$, and in the remaining ball use the $O(n')$ sum of $K_3$ through the separation $n'$.

On successive cubes the $\ell^2$ operator norm of $K_3$ is $O(n)$ by both absolute sums. The difference of the connections in the intersection has norm at most $2n\eta$. Thus the $\ell^2$ oscillation about the mean is bounded by $C n^2(\eta+t\log(2M))$. Choose a unit quaternion among the values at distance at most the root mean square from the mean, then remove it by a common rotation of the larger frame. Adjoint rotations are Lipschitz in chord distance. Starting with the smallest frame rooted at zero, this proves the first line of (1) successively.

## 3. An extension on each cube

For $x,z\in D_n$ the matrix
$$
                    L^n_{zx}(W)=C_n(z)^\top C_n(x)
$$
is independent of the constant choice of frame by [small primitive uniqueness](WILSON_PRIMITIVE_GAUGE.md#2-uniqueness-without-diameter-times-the-link-norm). From (2) on equal boxes the Frobenius difference between two such matrices is bounded by $C\,d_{zx}(W,W')$ with
$$
       d_{zx}(W,W')=\sum_{l\subset P_n}(K_3(z,l)+K_3(x,l))|W_l-W'_l|.
$$
In fact the change in the relative rotation is bounded by $C|h_z-h_x|$. Extend each real matrix entry to all configurations by the infimum over good $W$ of its value there plus $C\,d_{zx}(U,W)$. By the triangle inequality this agrees on good fields and keeps the Lipschitz constant. Project the resulting matrix onto the operator-norm unit ball in Frobenius distance. This projection is nonexpanding by the two nearest-point variational inequalities in Euclidean space. Denote the result by $\widetilde L^n_{zx}(U)$. Its product round Lipschitz bound is absolute since the rows of $K_3$ have bounded counting $\ell^2$ norms. It obeys
$$
 \|\widetilde L^n_{zx}(U)-C_n(z)^\top C_n(x)\|_{\rm F}
              \le C(F_n(z)+F_n(x)),\qquad
 F_n=K_3|U-W^n|,\quad \|F_n\|_2\le C n^2\eta .                     \tag{3}
$$
Only these bounds and contraction are needed for the skew tensors. No gauge identities will be applied to an extension away from the good set.

## 4. Averaging the anchor at each doubling

Set $A_{n_0}(x)=\widetilde L^{n_0}_{0x}(U)$. Its pointwise error relative to the rooted frame is at most $C n_0\eta$ by the row norm. For $n>n_0$ set
$$
           A_n(x)=\frac1{|D_{n/2}|}\sum_{z\in D_{n/2}}
                                      A_{n/2}(z)\widetilde L^n_{zx}(U).
$$
All products are contractions. Their Lipschitz constants add with coefficient one at each step. To check accumulation of errors use **normalized** root mean squares $e_n$ of $A_n-C_n$ on $D_n$, in Frobenius norm. Inside the average replace $A_{n/2}(z)$ by $C_{n/2}(z)$ at cost at most $e_{n/2}$ at every output by Cauchy–Schwarz. Replace this by $C_n(z)$ using (1)'s first line, then apply (3) and $C_n(z)C_n(z)^\top=I$. This gives
$$
          e_n\le e_{n/2}+C(\eta+t\log(2M)).
$$
It is important that the coefficient of $e_{n/2}$ is exactly one in this norm. The equivalence with $n^{-2}\|\cdot\|_2$ is used only at the end. This proves (1). All differentiations of these matrices below can be taken almost everywhere on a finite product of spheres, with derivative rows bounded by their Lipschitz constants.
