# Gauge integration on a periodic Wilson slab of length N

Research draft · [Shorter slab and notation](WILSON_PERIODIC_SLAB.md) · [Orbit method](WILSON_PERIODIC_PRESSURE.md#3-integrating-high-frequency-gauge-directions) · [Application to the gap](WILSON_SHELL_GAP.md)

These estimates replace (S3) and (S7) when $m=N$, the spatial side is $N$, and
$$
 b^{1/6}\le N\le \sqrt b/\ell^{D_*},\qquad
 \ell=\log(2+b),\qquad \sigma=\ell^K/N
$$
for fixed $D_*\ge 20$ and $K\ge10$. The log losses here are $\widetilde O(N^2)$. The comparison of the perturbed Gaussian, the endpoint prices and the gap require additional estimates.

Use the tube from [§2 of the slab calculation](WILSON_PERIODIC_SLAB.md#2-a-periodic-tube-for-the-upper-bound) after removing common seam signs. Its links are $\exp(A_e+z_e/\sqrt b)$ with $|A_e|\le C/N$ and initial $\|z\|_\infty\le\ell^4$. The enlargement to $\ell^{14}$ used below still has link logs bounded by $C'/N$. Write $V=N^3$, $W=(m+1)V$, $H=2\pi^2 b^{3/2}$. The spatial high projection $Q$ retains $\max_i|p_i|>\sigma$ at each time. Its scalar rank per site layer is $v'=V-r$, $r=O(V\sigma^3)=O(\ell^{3K})$. Determinants use one real color. The gradient $D_c$ uses **all** slab sites, including both ends, with head minus tail convention. Write $\Delta_c=D_c^*D_c$. All inverses with $Q$ act just on its range.

## 1. Center a representative in the tube

Set $R=Q\Delta_c^{-1}D_c^*$ and $P_c=D_cR$. The slice $P_c z=0$ is exactly $D_c^*Qz=0$. We use this slice with the divergence penalty.

For site fields use
$$
 \|h\|_*=\max\{\sigma\|h\|_\infty,\ \|D_c h\|_\infty\}.
$$
Then $\|Rz\|_*\le C\ell^4\|z\|_\infty$. The spatial projection costs $O(\ell^3)$ in sup norm by the product of one-dimensional Dirichlet kernel bounds. In the heat integral up to $C_1\ell/\sigma^2$, one difference has absolute row sums $O((1+t)^{-1/2})$ and two have $O((1+t)^{-1})$. The first follows from the unimodal line kernel and its peak bound, then periodization. For two differences split the heat time. The Neumann path uses even reflection across the two half-step boundaries and odd reflection of the corresponding differences. The tail is negligible by the $c\sigma^2$ spectral cutoff and polynomial dimension, taking $C_1$ large.

Choose gauges $\exp(-h_i/\sqrt b)$. The new scaled residual is $z+D_c h+E(h)$. For one edge use the smooth local logarithm
$$
 \Phi(X,a,d)=\log\big(e^{-a}e^X e^{a+d}\big),
 \qquad X=A_e+z_e/\sqrt b,\quad a=h_i/\sqrt b,\quad d=(h_j-h_i)/\sqrt b.
$$
The exact identity $\Phi(0,a,0)=0$ gives $\|\partial_a\Phi\|\le C(|X|+|d|)$. Also $\|\partial_d\Phi-I\|\le C(|X|+|a|+|d|)$ near the origin. The shared site value cannot generate an error without a link field or a site difference.

On the high-site ball $\|h\|_*\le M=\ell^{12}$ all arguments are small. Along each straight segment the derivative bounds give
$$
 \|E(h)-E(h')\|_\infty
 \le C\left(\frac1{N\sigma}+\frac{M}{\sigma\sqrt b}\right)\|h-h'\|_* .
$$
The two terms are bounded by $\ell^{-K}$ and $\ell^{12-K-D_*}$. Since $E(0)=0$, the map $h\mapsto-R(z+E(h))$ contracts on the ball and maps it into itself. Its fixed point gives the required slice. The added gradient is at most $M$ in sup norm, so the enlarged residual remains polylogarithmic.

## 2. Orbit lower bound with a divergence penalty

On the saturation of the initial tube the following holds for the enlarged tube $\mathcal T$ with radius $\ell^{14}$, using probability Haar at every site.
$$
 \int {\bf1}_{\mathcal T}(z^g)
          \exp\!\left(-\tfrac12\|D_c^*Q z^g\|^2\right)dg
 \ \ge\
 H^{-W}(2\pi)^{3(m+1)v'/2}
 (\det_Q\Delta_c)^{-3}
 \exp[-\widetilde O(W/N^2+(m+1)r)] . \tag{S3d}
$$
The determinant power $-3$ comes from squaring the Laplacian in the Gaussian precision. When high gradients are written as $D_ch$, integrating the penalty at fixed other variables gives the same factor by translating $h$ in $\|\Delta_c h+\text{source}\|^2$. Thus the new power cancels in the longitudinal integration.

Start at the centered representative of §1, again calling its residual $z$. Use nearby gauges $\exp(-\eta/\sqrt b)$. The high part of $\eta$ has Gaussian precision $\Delta_c^2$ in each color. Restrict the $3(m+1)r$ low orthonormal coefficients independently to $[-b^{-10},b^{-10}]$. The high variance at any site is at most
$$
 \frac{C}{N^4}
 \sum_{\substack{p\ \mathrm{high}\\0\le j\le m}}
 \left(\Lambda(p)+4\sin^2\frac{\pi j}{2(m+1)}\right)^{-2}
 \le C\log(2N).
$$
Indeed $\Lambda(p)=4\sum_i\sin^2(p_i/2)$. Use bounded normalized Fourier and Neumann cosine entries, then shells of integer radius $l\ge1$ in four dimensions with $O(l^3)$ points and eigenvalue at least $c l^2/N^2$. Restrict the high field to sup norm $\ell^2$. A union bound costs at most a factor two at large $b$. The cutoff respects independent color sign flips and color permutations. The low field is negligible by its Euclidean bound. In this injective exponential chart the Haar factors are at least $H^{-W}\exp[-\widetilde O(W/b)]$. The low coordinate volume costs $O((m+1)r\ell)$ in log.

On this domain the scaled product logarithm gives
$$
 z^g=z+D_c\eta+B(\eta)+F,\qquad
 \|B(\eta)\|_\infty\le\widetilde O(N^{-1}),\qquad
 \|F\|_\infty\le\widetilde O(N^{-2}).
$$
The degree-two terms before rescaling are half the ordered commutators among $-\eta_i/\sqrt b$, $X_e$ and $\eta_j/\sqrt b$. Each omitted term contains a gauge increment after subtracting $X_e$. The part of $B$ linear in $\eta$ consists of skew color blocks and the rest is quadratic.

The reference divergence is zero. In the squared penalty the leading term is $\|\Delta_c Q\eta\|^2$. Its cross term with $D_c^*Q B$ has zero mean in the truncated Gaussian and uniform low variables. All spatial and temporal operators act identically in each color. The linear part contracts a skew block against a scalar color covariance by the cutoff symmetries. The quadratic part gives odd moments. By bounded incidence, $\|Q\|_{2\to2}=1$ and the sup bounds, the squared correction and remaining cross terms are $\widetilde O(W/N^2)$ pointwise. Jensen applied to the change of exponent proves (S3d).

## 3. A larger endpoint chart

At a fixed endpoint let $d$ be the spatial gradient, $\Delta=d^*d$ and $P_s=d\Delta^{-1}Qd^*$. For the scaled residual $a(g)$ the pushforward of $\mathbf1_{\mathcal T}(a(g))\,dg$ by $g\mapsto P_s a(g)$ has density with respect to Euclidean volume on the high gradient space at most
$$
 H^{-v'}(\det_Q\Delta)^{-3/2}
       \exp[\widetilde O(V/N+r+N^{3/2})] . \tag{S7d}
$$

Relative to any one admissible gauge, another admissible gauge has adjacent values at distance $O(1/N)$ by the two link log bounds. On a spatial grid of spacing comparable to $\sqrt N$, record the nearest point in a $1/\sqrt N$ net of $S^3$ at each sampled site. There are $O(N^{3/2})$ sites and polynomially many choices at each. Thus the log count is $O(N^{3/2}\log N)$. Each occupied class lies within $C/\sqrt N$ in sup distance of any chosen representative of that class. Write relative gauges there as $\exp(-h)$, now unscaled, with $\|h\|_\infty\le C/\sqrt N$ and $\|dh\|_\infty\le C/N$. These bounds hold on straight segments between chart parameters, even when the transformed residual leaves the tube.

Use orthonormal high and low site variables and fix the low ones. Let $X_e$ be the link log at the chart center. On high variations $\zeta$ the derivative of the residual before projection is $\sqrt b\,(d+J)\zeta$. The shared and difference derivative estimates of §1 give
$$
 |(J\zeta)_e|\le C N^{-1/2}|(d\zeta)_e|
                    + C N^{-1}(|\zeta_i|+|\zeta_j|).
$$
Set $U=dQ\Delta^{-1/2}$ on the high site space. This is an isometry onto the target, $UU^*=P_s$. The relative derivative is $I+T$ with $T=U^*JQ\Delta^{-1/2}$. Thus $\|T\|\le C(N^{-1/2}+1/(N\sigma))=o(1)$. Integration along the straight segment gives injectivity at fixed low coordinates.

For the determinant, each row of $J$ has only the two incident site blocks, of size $O(N^{-1/2})$. The diagonal of $Q\Delta^{-1}Q$ is uniformly bounded by the three-dimensional inverse frequency sum, so $\|T\|_{\rm HS}^2=O(V/N)$. Expand the derivative through first order in $X_e,h_i,h_j$. Every first-order block is skew in color by differentiation of the commutator terms, including those linear in the shared $h_i$. Both normalizers act as scalars in color, so this contribution to $\operatorname{Tr}T$ vanishes. The remaining row blocks are $O(N^{-1})$. The same diagonal estimate bounds the Hilbert–Schmidt norm of their normalized matrix by $C\sqrt V/N$, hence its trace is $O(V/N)$. The log determinant series gives
$$
 |\log|\det(I+T)||\le |\operatorname{Tr}T|+C\|T\|_{\rm HS}^2=O(V/N).
$$

The reference high Jacobian is $b^{3v'/2}(\det_Q\Delta)^{3/2}$. The unscaled log Haar density is at most $(2\pi^2)^{-V}$, and the $3r$ low coordinates lie in a ball of polynomial radius. Changing variables at fixed low coordinates, integrating them and summing over charts proves (S7d). No global uniqueness of the gauges is used.
