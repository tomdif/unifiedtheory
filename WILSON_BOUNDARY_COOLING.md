# A boundary-preserving block replacement with a surface-order Laplace bound

28 December 2026 · Analytic argument for review · [Gauge chart](WILSON_OPEN_CUBE_GAUGE.md) · [Torus comparison](WILSON_SPARSE_PRICE_ERASURE.md)

## 1. The price retained on a block

For the open cube $Q_t$ of $t^4$ sites in [the open cube calculation](WILSON_OPEN_CUBE_GAUGE.md#1-uniform-estimates-in-the-counting-norms), let $\partial$ be all internal edges with an endpoint on its vertex boundary. Retaining this set ensures that any plaquette meeting more than one tile is unchanged when replacements are made independently inside tiles. Use chord distance on the unit quaternions. Define
$$
      P_t(U)=\min_{V:\, V|_\partial=U|_\partial}
             \left\{S(V)+t^{-2}\sum_{e\subset Q_t}|U_e-V_e|^2\right\}.
                                                                    \tag{1}
$$
Here $S(V)$ sums the unscaled Wilson face prices on the open cube. This is a continuous gauge-invariant function with $0\le P_t\le S(U)$, by compactness with a fixed product of free coordinates and the trial $V=U$.

For any fixed $0<d<1/4$ take $t=\lfloor\beta^d\rfloor$. In the **open** Wilson measure on this tile there is an absolute $\lambda>0$ such that for sufficiently large $\beta$,
$$
              \boxed{\displaystyle
       \log\mathbb E_{\rm open}\exp(\lambda\beta P_t)\le C t^3 .}    \tag{2}
$$
The bound has surface order although the original number of face variables has volume order.

## 2. Comparison with a Gaussian on the slice

Keep the notation $H,D,d_{\rm curl}$ of the gauge argument, writing $d_{\rm curl}$ for the curl to distinguish it from the exponent $d$. Use the slice Gaussian $A$ of density proportional to $\exp(-\|d_{\rm curl} A\|_2^2/2)$ in $H\otimes\mathbb R^3$. This is nonsingular there by the open cube inequality. Put $X=\|A\|_4$. There are absolute constants $c,C>0$ with
$$
            \mathbb E X^2\le Ct^2,\qquad
                         \log\mathbb E e^{cX^2}\le C t^2.          \tag{3}
$$
Indeed $A$ is the inverse of the curl on its image applied to a standard Gaussian on that image. Its $\ell^4$ norm is uniformly Lipschitz in that input by [the open cube estimate (2)](WILSON_OPEN_CUBE_GAUGE.md#1-uniform-estimates-in-the-counting-norms). Each link evaluation has bounded covariance by the same estimate, so summing fourth moments proves the first bound. For the exponential estimate, let $G,G'$ be independent standard Gaussian inputs. By Jensen the exponential moment of the centered Lipschitz function $X(G)-\mathbb E X(G)$ at any real $u$ is bounded by that for $X(G)-X(G')$. Interpolate from $G'$ to $G$ by $\cos(s)G'+\sin(s)G$ through a quarter circle. Its velocity at each $s$ is a standard Gaussian independent of its position. Jensen on the integral of the derivative then bounds this moment by $\exp(C u^2)$, since the directional derivative at each $s$ is conditionally normal with bounded variance. Smooth approximation justifies the calculation at a nonsmooth point. Integrating the resulting Gaussian tail and using the bound on the mean gives (3).

Write $a=A/\sqrt\beta$, $Y=\|d_{\rm curl}A\|_2$ and $T=t^2\log\beta$. Whenever $Y\le C_0 T$ and the chart is small, (4) of the gauge argument gives
$$
       \left|\beta S(e^a)-Y^2/2\right|
                 \le C\left(Y X^2/\sqrt\beta+X^4/\beta\right)
                 \le o(1) X^2 .                                    \tag{4}
$$
The last inequality uses $X\le C Y$ and $T/\sqrt\beta\to0$ for fixed $d<1/4$. The small-action set $S\le T^2/\beta$ is covered by the rooted chart, since $T\log^3(2t)/\sqrt\beta\to0$, and there $Y\le C_0T$ by (1) of that argument. Conversely the Gaussian event $Y\le T$ lies within the chart for all large $\beta$.

Let $Z_{\rm lin}$ be $J_t(0)$ times the Euclidean Gaussian integral on the slice in $a$ coordinates with precision $\beta d_{\rm curl}^*d_{\rm curl}$. The actual open normalizing integral satisfies
$$
                           Z_{\rm open}\ge e^{-Ct^3} Z_{\rm lin}.   \tag{5}
$$
Indeed integrate just the Gaussian region $Y\le T$, $X^2\le C_2 t^2$, of probability at least $1/2$ for large fixed $C_2$ by (3) and $\mathbb E Y^2\le C t^4$. Apply (4), the lower Jacobian bound and injectivity.

## 3. Which components are paid for

For $a$ in the small-action domain of §2, let $y$ be its orthogonal projection in the curl inner product onto the orthogonal complement in the slice of the fields zero on $\partial$. Put $z=a-y$. The number of retained directions is at most $3|\partial|\le C t^3$. The field $e^y$ agrees with $e^a$ on $\partial$, so it is an admissible replacement in this gauge. Return by the same gauge at every site to use it for $U$. By (2) and (4) of the gauge argument,
$$
      \|y\|_4\le C\|d_{\rm curl}y\|_2\le C\|d_{\rm curl}a\|_2=o(1),
           \qquad S(e^y)\le C\|d_{\rm curl}y\|_2^2 .
$$
The exponential on the bounded log ball is Lipschitz. By Hölder with $O(t^4)$ links, $t^{-2}\|z\|_2^2\le C\|z\|_4^2$. Consequently
$$
         \beta P_t(U)\le C\left(\|\Pi d_{\rm curl} A\|_2^2+X^2\right),
$$
where $\Pi$ is the corresponding orthogonal projection in the curl image. The first term is a sum of at most $C t^3$ squared independent standard normals in the Gaussian comparison. Use (4), the upper Jacobian bound and (5) on the region $S\le T^2/\beta$. Its contribution to the expectation in (2) is bounded by
$$
       e^{Ct^3}\,\mathbb E_{\rm Gauss}
       \exp\left(C\lambda\|\Pi d_{\rm curl}A\|_2^2+
                                          (C\lambda+o(1))X^2\right).
$$
Choosing $\lambda$ small, Cauchy–Schwarz, (3) and the elementary normal square integral bound this by $e^{C't^3}$. Independence of the two terms is not required.

On $S>T^2/\beta$, use $\lambda\le1/2$ and $P_t\le S$. The **unnormalized** integral there is at most $\exp(-T^2/2)$ since the original product Haar has mass one. Meanwhile $Z_{\rm open}\ge\exp(-Ct^4\log\beta)$ by restricting every link to a cap of radius $\beta^{-1/2}$ about one. The ratio thus tends to zero. This proves (2).

Neither the comparison Gaussian nor the trial $e^y$ is used as a replacement probability law in later estimates. Equation (2) is an exponential moment of the original block statistic (1).
