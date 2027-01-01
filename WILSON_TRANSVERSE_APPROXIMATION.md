# Approximating the gauge potential by local functions of curvature

27 December 2026 · Proof for review · [Optimal gauge](WILSON_OPTIMAL_GAUGE.md) · [Tensor averages](WILSON_TILE_MOMENT_LAW.md) · [Spin expansion](WILSON_SPIN_EXPANSION.md)

## 1. The limiting field and the local approximation

Use $h=1/\sqrt b$, $mh\to L>0$ and the cube, periods and gauge of [the regular gauge theorem](WILSON_OPTIMAL_GAUGE.md#1-statement-in-one-common-gauge), for either $d=3$ or $d=4$. Write $X=h^{-1}\operatorname{Im}u$ and $Z=h^{-1}\operatorname{Im}u_p$ for links and faces in this common frame. Let $d_1$ denote the ordinary lattice curl with forward differences, $\Delta$ the positive scalar lattice Laplacian on the $d$ axes with componentwise action. Put
$$
   g_i=e^{ip_i}-1,\qquad t_i=|g_i|^2,\qquad
     w=\sum_{i=1}^d t_i,\qquad
       s_d(p)=\int\frac{dq}{w+\sum_{j=d+1}^4(2-2\cos q_j)} .
$$
All Fourier measures are probability measures. For $d=4$, $s_4=1/w$. Define $\mathcal X$ to be a centered real stationary Gaussian edge field of three independent colors, with one-color spectral matrix
$$
              S_d(p)=s_d(p)\left(I_d-\frac{gg^*}{w}\right).
$$
Values at the single point $w=0$ do not matter. Then $\mathcal Z=d_1\mathcal X$ has precisely the face law in [the tensor averages (1)](WILSON_TILE_MOMENT_LAW.md#1-averages-of-tensors). Indeed the potential of [the four-dimensional local law §4](WILSON_LOCAL_CURL_LIMIT.md#4-the-real-edge-covariance), restricted to the $d$ directions and slice, gives this spectral matrix after projecting off the $d$-dimensional gradient, which leaves the curl unchanged.

For $k=1,2,\ldots$ take the finite-range operators
$$
   L_k(\Delta)=\tfrac1{16}\sum_{r=0}^{k-1}(I-\Delta/16)^r,\qquad
   X^{(k)}=d_1^* L_k(\Delta) Z,\qquad
   p_k(w)=1-(1-w/16)^k .
$$
Set outputs to zero where the required stencil does not fit. Write $\|\cdot\|_q$ for the discrete norm with weight $m^{-d}$, summing directions. Then for $2\le q<64$ and any $\epsilon>0$,
$$
 \boxed{\displaystyle
       \lim_{k\to\infty}\limsup_{b\to\infty}
                 \Pr(\|X-X^{(k)}\|_q>\epsilon)=0 .}                   \tag{1}
$$
The Gaussian version is $\mathcal X^{(k)}=p_k(\Delta)\mathcal X$ since $d_1^*d_1$ has symbol $wI-gg^*$.

## 2. Identifying the missing norm

With probability tending to one all link real parts in this cube are positive, by the regular gauge result. Then
$$
                 \|d_1 X-Z\|_2\le C h\|X\|_4^2=o_{\Pr}(1) .
$$
Use $1-\operatorname{Re}u\le h^2|X|^2$ and expand the plaquette, keeping just its linear imaginary terms. At fixed $k$, discrete summation by parts therefore gives
$$
      \langle X,X^{(k)}\rangle
           =\langle Z,L_k(\Delta) Z\rangle+o_{\Pr}(1).
$$
One can first extend all arrays by zero and use the full lattice identity. The terms changed at the boundary are supported within $O_k(1)$ layers, of fraction tending to zero. Their cost tends to zero by Hölder, tightness of $\|X\|_{64}$ and bounded face moments at each fixed stencil. The same convention applies to squared norms below.

The empirical tensor result applies to both the last pairing and $\|X^{(k)}\|_2^2$. Their limits are $3(d-1)\int p_k(w)s_d(p)\,dp$ and $3(d-1)\int p_k(w)^2s_d(p)\,dp$, respectively, by the Gaussian Fourier representation and its transverse trace. By the last line of [the regular gauge estimate (1)](WILSON_OPTIMAL_GAUGE.md#1-statement-in-one-common-gauge), $\|X\|_2^2\to 3(d-1)\int s_d$ in probability. Thus at fixed $k$
$$
         \|X-X^{(k)}\|_2^2
            \ \xrightarrow{\Pr}\ 3(d-1)\int (1-p_k(w))^2 s_d(p)\,dp .
                                                                         \tag{2}
$$
The right side tends to zero by dominated convergence. For each fixed $k$ the empirical 64th powers of the approximants converge to Gaussian moments bounded independently of $k$, since $0\le p_k\le1$. Interpolate between 2 and 64 to obtain (1).

## 3. Deterministic consequences on selected samples

For every fixed translated list of edges and faces, all linear and quadratic products of $X,Z$ on it have empirical weak limits given by the corresponding Gaussian expectations in the common frame. Indeed replace each $X$ by $X^{(k)}$, use Cauchy and (1) to bound the error, and take $k\to\infty$ in the Gaussian calculation. The same argument applies to higher products whose total degree is strictly below 64 using Hölder and (1). The assertions are in probability with continuous weights in the rescaled cube, as for the tensor result. In particular the empirical $32$nd absolute moments of $X$ converge to finite constants, so in all subsequent deterministic arguments one may keep a **bounded** $\|X\|_{32}$ on a subsequence, without a uniform almost sure bound at exponent 64.

Here is the convention for such arguments. From any starting sequence extract one on which a countable family of tests as in [the tensor argument §3](WILSON_TILE_MOMENT_LAW.md#3-use-with-other-tests) and the asserted limits of these products hold almost surely, by further subsequences. Include all fixed translates and a countable dense family of continuous weights, together with the indicated norm bounds. Linear fields such as $X,Z$ then converge weakly in $L^{32}$ to zero, and quadratic products weakly in $L^{16}$ to their constant expectations. These statements also hold on any fixed inner cube, with the corresponding normalization. Any fixed convolution of $X,Z$ can be used, and limits of such convolutions in Gaussian mean square can be taken **after** the limit in $b$. This supplies ordinary weak convergence in a common gauge for later tests that strongly converge in the dual space.

The conclusion is a spatial average law. It imposes no limit on the joint distribution of gauge-dependent link values at a preselected site.
