# A smooth comparison action and its asymptotic expansion on the entire group

27 December 2026 · Proof for review · [Definition](WILSON_PROTECTED_STACK.md) · [Unmodified action](WILSON_TRUE_COARSE_ACTION.md) · [Expansion method](WILSON_COARSE_DERIVATIVES.md)

## 1. Result

For the stack with any retained subset $F$ use [the comparison prices](WILSON_PROTECTED_STACK.md#1-data-and-comparison) and set
$$
 \mathcal A_b^\circ(D)=-\log\int e^{-L^\circ(U,D)}\,dU_I
                                  +\sum_{h\ \mathrm{pin}}\log w(b\alpha_h).
$$
Thus the constant removed from the pin densities has been restored. Write $M=|\Lambda|$, $m_I=|I|$ counting group links, $H_*^\circ=H^\circ(U_*^\circ,D)$, and $K_*^\circ$ for the classical Hessian in free left logs there. Empty sums and the empty determinant have their usual conventions. For every fixed $m\ge0$ and every fixed derivative order $p\ge1$, for $b\ge P$, one has on **all** data
$$
 \begin{aligned}
 \mathcal A_b^\circ
 &= c_b+bH_*^\circ+W^\circ+
                        \sum_{j=1}^m b^{-j} F_j^\circ+\mathcal R_m^\circ,\\
 c_b&=m_I\log(2\pi^2)+\tfrac{3m_I}{2}\log(b/(2\pi))
                                 +\sum_{h\ \mathrm{pin}}\log w(b\alpha_h),\\
 W^\circ&=\tfrac12\log\det K_*^\circ
           -\tfrac32\sum_{h\ \mathrm{pin}} a_h\log r(t_h(U_*^\circ,D)),\\
 |\mathcal R_m^\circ|&\le MP b^{-m-1},\\
 |\partial_{v_1}\cdots\partial_{v_p}\mathcal R_m^\circ|
     &\le P b^{-m-1}\exp[-\operatorname{diam}(v_1,\ldots,v_p)/P].
                                                                        \tag{1}
 \end{aligned}
$$
The $v_i$ are unit directions at individual links of $D$ in left exponential coordinates, repetitions allowed. $P$ is polynomial in $N=2^J$, independent of $F$, the periods and the values of $D$. Coefficients other than $c_b$ and the remainder depend on $D$ and the chosen discrete parameters but not $b$, and satisfy the corresponding bounds with $b^{-m-1}$ deleted. Terms multiplied by an identically zero cutoff are defined to be zero, including in $W^\circ$. The comparison cutoffs and constants are fixed before taking asymptotics or differentiating.

All coefficients are smooth. On the region where all $t_x<1/4$ in [the data tests](WILSON_PROTECTED_STACK.md#1-data-and-comparison) they are the usual absolute-minimum expansion for the original posterior. In particular, with $F$ empty the entire order-one response at flat output is preserved. The comparison is deliberately nonunique off the regular region. We next give the uniformity details necessary for (1).

## 2. Marked expansions

Apply the local proof of [the posterior jet expansion](WILSON_POSTERIOR_JETS.md) around $U_*^\circ$. The following checks address the changes in the integrand.

* The two sides of [the energy comparison (6)](WILSON_PROTECTED_STACK.md#2-coercivity-and-a-smooth-center) and the sub-Gaussian bound there for the full comparison posterior give moment and local tail bounds as required for the scaled logs. On a small product chart every active mean stays of length at least $1/2$. Inactive terms with length below that range have a neighborhood on which the cutoff vanishes, using the strict margin in the choice of thresholds. At a boundary of cutoff support the derivatives agree with the zero extension. Thus the local price jets in the lower links and data, at any fixed orders, are bounded by polynomials.
* The normalizer contribution to the local negative log after removing constants is now $\sum_h a_h\log(w(b\alpha_h r)/w(b\alpha_h))$. Each active term admits the same differentiated expansion starting with $-\tfrac32 a_h\log r$. Its derivatives in the data also have expansions since the coefficients $a_h$ are fixed smooth functions of the data. The Haar contribution is unchanged. Away from the chart the combined $L^\circ$ and any fixed derivative are sums of local terms bounded by $P b^{k}$ for fixed $k$ depending on the order. This follows by differentiating the smooth normalized tilt, with successive derivatives of its log integral bounded by finite sums of moments of derivatives of the exponent, each of size at most $P b$. The same polynomial bound applies to one $b$ derivative. This bypasses separate differentiation of the absolute value at a zero of the path mean.
* In the integration by parts recursion the inverse of $K_*^\circ$ has absolute row sums at most $P$. The linear part of the classical price in free logs vanishes. The recursion [there, (3)](WILSON_POSTERIOR_JETS.md#2-scaled-variables-and-local-integration-by-parts) and induction on twice the order plus degree therefore give the same fixed-order estimates with the new jets. In a marked derivative one can allow a polynomial-in-$b$ bound off the local chart in place of a polynomial in $N$ alone. The local tails absorb each fixed such power, by Hölder for the remaining marked factors and a union bound over their lists. On the chart the normalized local data derivatives $\partial_{v_C}L^\circ/b$ have expansions starting at order zero. This applies even to a price depending only on data.

For each fixed period, the moving-center calculation of [the regular action proof §2](WILSON_COARSE_DERIVATIVES.md#2-finite-volume-coefficients-and-the-extensive-bound) identifies the coefficients. Indeed the comparison energy bound suppresses the uncharted complement, the Gaussian determinant comes from the free Hessian, and the normalizers contribute the stated $a_h$ multiples. Denote the subsequent coefficients of this stationary expansion by $F_j^\circ$.

For spatially uniform estimates of the value, differentiate the full log integral once in $b$. Apart from the known constant derivative, the observable is
$$
 H^\circ-\sum_{h\ \mathrm{pin}} a_h\,\partial_b
                          \log \chi_b(t_h).
$$
This is a sum of at most $MP$ local terms with the required expansions. The marked estimate through order $b^{-m-1}$ gives error $MP b^{-m-2}$, so uniqueness of the fixed-period expansion and integration to $+\infty$ at fixed $D,N$ yield the value bound. This also bounds the coefficients $F_j^\circ$ by $MP$ using their occurrence at order $b^{-j-1}$. The order-one coefficient follows directly from the polynomial spectral bounds and active mean estimates.

## 3. Derivatives and distances

Differentiate the log integral at fixed lower group links. The resulting cumulant formula of [the regular proof](WILSON_CONDITIONAL_CLUSTERING.md#3-a-derivative-estimate-at-every-fixed-order) uses derivatives of $-L^\circ$. Unlike for an unmodified final likelihood, several data links can belong to the same differentiated term. Any such nonzero term still has a fixed-radius support containing its marks, possibly enlarged to include the data tests and the lift. There are polynomially many choices of a term at any one mark. The marked expansion of the normalized derivatives in §2 therefore gives the expansion of each order-$p$ derivative through arbitrary fixed order $l$ with error $P b^{-l-1}$ by going through order $l+p$ in the individual normalized factors. Coefficients agree at each fixed period with the differentiated stationary coefficients.

For the spatial bound use the comparison block gap and finite propagation as in [the arbitrary-sets inequality](WILSON_CONDITIONAL_CLUSTERING.md#1-arbitrary-sets-in-the-posterior). It bounds the correlation coefficient by $C e^{-d/P}$ on every fixed $D$. Group the marks on the two sides of a split with separation at least the diameter divided by $p-1$ when $p\ge2$ and the diameter is positive. If the distance is larger than twice the fixed support radius, no differentiated term crosses this split. In a mixed cumulant compare with independent sides and telescope moments as in the regular proof. With the global bounds on the differentiated integrand this gives
$$
           |\partial_{v_1}\cdots\partial_{v_p}\mathcal A_b^\circ|
                       \le P b^{k_p} e^{-\operatorname{diam}/P}
$$
for some fixed $k_p$. Small distances and $p=1$ only need the global bounds. Finally [the finite Vandermonde argument](WILSON_COARSE_DERIVATIVES.md#4-recovering-exponential-locality-without-differentiating-the-remainder-estimate) applies on every $D$ for every larger $b$, using $k_p$ in the growth bound and taking $l\ge2m+k_p+2$. It gives (1) with a new polynomial. This proves an action expansion on the entire compact data space **for the comparison law**. The next issue is the difference from the true law.
