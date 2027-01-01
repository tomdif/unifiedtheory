# A Gaussian estimate for the cubic Wilson term on a periodic spatial slab

21 December 2026 · Analytic lemma · [Earlier slab comparison](WILSON_PERIODIC_SLAB.md) · [Periodic pressure](WILSON_PERIODIC_PRESSURE.md) · [Application to the gap](WILSON_SHELL_GAP.md)

**Result.** On the small-field tube, the logarithmic cost of the random-curl terms is at most
$\widetilde O(W/N^2+W/b)$.
The estimate has no inverse power of the spatial frequency cutoff. It uses a scalar Gaussian precision on each link component and independence of the three colors. The proof clips the field and its curl separately at every frequency scale. This preserves exact cancellation of the conditional means.

## 1. Statement and boundary conditions

Space is a periodic cube of side $N$, time is $0,\ldots,m$, $m\ge2$, $V=N^3$, $W=(m+1)V$. Suppose $N,m$ are bounded by a fixed power of $2+b$. A tilde on an estimate allows fixed powers of $\ell=\log(2+b)$. Use counting norms. A prime on an inner product permits a weight between zero and one on each face, equal for all colors. Let $\mathcal D$ be the ordinary spacetime curl, made of forward link differences.

Let $Y$ be a centered real Gaussian link field with independent identically distributed colors. Retain only spatial modes with $\max_i |p_i|>\sigma$, with $p_i=2\pi j_i/N$ taken in principal representatives. One can use $\sigma=\ell^K/N$ for fixed $K$. If all modes are removed the assertion is immediate. The spatial zero mode is absent. In the orthonormal scalar mode bases below, the real coefficients are independent with variance
$$
 \left[4\sum_{i=1}^3\sin^2(p_i/2)+4\sin^2(\tau/2)\right]^{-1}.
$$
Spatial Fourier conjugate pairs are understood in a real sine and cosine basis.

* Spatial link fluctuations vanish at $0,m$. The time modes on $1,\ldots,m-1$ are proportional to $\sin(t\tau)$ for $\tau=\pi j/m$, $1\le j<m$.
* For the **full site divergence**, time links on $0,\ldots,m-1$ use $\sin((t+1)\tau)$ with $\tau=\pi j/(m+1)$, $1\le j\le m$. The ghost values at $-1,m$ vanish. Indeed if $\partial$ takes site values to their $m$ consecutive differences, $\partial\partial^*$ has diagonal two and adjacent entries $-1$, including the two boundary rows. There is no constant temporal mode in this case.
* The same estimate also works for Neumann time links with $\cos((t+1/2)\tau)$, $\tau=\pi j/m$, $0\le j<m$, if that is the Gaussian used instead.

The scalar covariance is a hypothesis. In particular an orthogonal projection penalty and a squared divergence penalty must be distinguished when deriving the Gaussian. The estimates below concern the field **after subtraction of the Gaussian mean**.

Let $u$ be any fixed field of polylogarithmic sup norm, with no frequency restriction. Let $B$ have uniformly bounded incidence from links to faces and from faces back to links. Each block $B_{pe}$ is a real skew $3\times3$ matrix of norm at most $C/N$. Let $C_2$ be a bilinear map whose face entries are sums of bounded multiples of ordered color cross products of link vectors, again with uniformly bounded incidence. The coefficients are fixed independently of $Y$. Set
$$
 F(Y)=\left\langle\mathcal D Y,
       B(Y+u)+b^{-1/2}C_2(Y+u,Y+u)\right\rangle' .
$$
For every event $\mathcal T$ contained in $\{\|Y\|_\infty\le M\}$ with $M=\widetilde O(1)$ and every real $s$,
$$
 \boxed{\mathbb E[\mathbf1_{\mathcal T}\exp(sF(Y))]
     \le \exp\!\left[s^2\widetilde O(W/N^2+W/b)\right].}             \tag{1}
$$
This bounds the restricted integral relative to the unrestricted Gaussian normalization. It involves no division by the probability of the tube. A tube imposed on $Y+u$ suffices by increasing $M$ by $\|u\|_\infty$.

## 2. Frequency shells and pointwise bounds

Use radii $r=\pi,\pi/2,\pi/4,\ldots$ and split each component by
$$
                 r/2<\max(|p_1|,|p_2|,|p_3|,\tau)\le r .
$$
Only $J=O(1+\log N)$ shells can be nonempty by the spatial constraint. Write $X_r=T_r G_r$ for the part of $Y$ on that shell, with independent standard real Gaussian vectors $G_r$. The scalar symbol and the norm of a first difference give
$$
 \|T_r\|_{2\to2}\le C/r,\qquad
 \|\mathcal D T_r\|_{2\to2}\le C .                                 \tag{2}
$$
In fact the time difference on a spatial sine mode costs $2\sin(\tau/2)$ in norm with both end differences included. The curl uses only spatial differences on the time-link variables.

On $\|Y\|_\infty\le M$, one has simultaneously
$$
 \|X_r\|_\infty\le L,\qquad
 \|\mathcal D X_r\|_\infty\le r L,
 \qquad L=C(1+M)\log^4(2+N+m).                                     \tag{3}
$$
To see this, extend the spatial link components oddly in time to period $2m$. Extend the time links oddly about the ghost sites to period $2(m+1)$, or evenly about the two half-step boundaries to period $2m$ for the Neumann version. Extension preserves the sup norm. Each projection is a difference of rectangular low-frequency projections, restricted back to the slab. The extra spatial cutoff is already present on the input.

On a periodic line of length $d$, projection to any consecutive frequency interval has convolution kernel of absolute row sum at most $C\log(2+d)$. Indeed the unnormalized geometric sum at offset $j$ is bounded by $\min(d,C/|\sin(\pi j/d)|)$, with value at zero bounded by $d$, and the kernel divides by $d$. On an interval in $[-r,r]$ the first-difference multiplier $e^{ip}-1$ has supremum and total variation bounded by $Cr$. Summation by parts against the partial interval kernels therefore gives an absolute row sum at most $Cr\log(2+d)$ for the differentiated projection. Tensor the four bounds. This proves (3), including the temporal derivative at both end intervals.

## 3. Clipping without a mean error

Clip each real coordinate of $X_r$ to $[-L,L]$, giving $A_r$. Separately clip the coordinates of $\mathcal D X_r$ to $[-rL,rL]$, giving $Z_r$. Outside the tube we need no equality between $Z_r$ and $\mathcal D A_r$. On the tube both clips are identities by (3).

Process the shells conceptually from small to large radii. For a shell $r$ put
$$
 a=u+\sum_{q<r} A_q,\qquad z=\sum_{q<r}Z_q,\qquad
 H(z,a)=\langle z,Ba+b^{-1/2}C_2(a,a)\rangle'.
$$
The increment is $I_r=H(z+Z_r,a+A_r)-H(z,a)$. Its conditional mean given all smaller shells is **exactly zero**. The terms with one or three shell factors vanish by global sign reversal of $G_r$. A product of two shell factors of distinct colors has zero expectation by changing the sign of just one color of this shell. Every two-factor contraction in a skew color block or in the alternating tensor involves distinct colors. This reasoning includes products of a clipped curl with a clipped link and requires no spatial independence. The clips are odd coordinatewise. As $H(0,u)=0$, the sum of the increments agrees with $F(Y)$ on the tube.

## 4. Concentration and the logarithmic cost

Take $R=1+\|u\|_\infty+(J+1)L$. For fixed smaller shells all link arguments in this increment are bounded by $R$, and all curl arguments by $2rL$ by the geometric series. In counting $\ell^2$ norms the Lipschitz constants with respect to $G_r$ of $A_r$ and $Z_r$ are at most $C/r$ and $C$ by (2) and coordinatewise contraction. The face vector multiplying the curl in $H$ has norm at most
$C\sqrt W(R/N+R^2/\sqrt b)$.
The change of that face vector under a link perturbation $v$ is at most
$C(N^{-1}+R/\sqrt b)\|v\|_2$
by bounded incidence. Its other factor has norm at most $C\sqrt W r L$. Taking the difference in the two factors separately shows that $I_r$ has a global conditional Lipschitz constant bounded by
$$
               K_0=C\sqrt W(R/N+R^2/\sqrt b).
$$
The $1/r$ from the field variation has been canceled by the $r$ on the entire accumulated lower-frequency curl. This is why a fixed external curl is excluded from $F$.

For completeness a centered $K_0$-Lipschitz function $f$ of a standard Gaussian $G$ satisfies
$\mathbb E e^{s f(G)}\le e^{\pi^2s^2 K_0^2/8}$.
Introduce an independent copy $G'$ and use Jensen to bound the left side by the moment of $f(G)-f(G')$. Integrate the derivative of $f(G'\cos t+G\sin t)$ along $0\le t\le\pi/2$ and apply Jensen with the uniform probability measure in $t$. At each angle the velocity is a standard normal independent of the current point. The scalar Gaussian moment gives the displayed bound. Smoothing proves the Lipschitz case by convergence under a linear-growth exponential majorant.

Bound the original restricted moment by the unrestricted moment of $\exp(s\sum_r I_r)$. Integrate **the largest radius first**, conditioning on smaller radii, and iterate. This gives the exponent $\pi^2s^2 J K_0^2/8$, which proves (1). The proof extends to a four-dimensional torus by ordinary periodic projections, excluding the constant mode and allowing a polynomial number of lattice sites.

## 5. The terms with a fixed curl

Write $u=l+h$, with $l$ a low spatial field and $h$ a deterministic interpolation. On the tube the omitted factor $B(Y+u)+b^{-1/2}C_2(Y+u,Y+u)$ has sup norm $\widetilde O(N^{-1}+b^{-1/2})$. Pairing it with $\mathcal D l$ costs at most
$$
 \delta\|\mathcal D l\|_2'^2+
 \delta^{-1}\widetilde O(W/N^2+W/b)
$$
for any fixed $\delta>0$ by Cauchy–Schwarz. Absorption requires retaining that much of the low action. If the only low quadratic term kept is $\|\mathcal D l+c\|_2'^2$ for a fixed curvature $c$, use $\mathcal D l=(\mathcal D l+c)-c$ and pay an additional $O(\|c\|_2'^2)$. If the low quadratic term was dropped entirely this absorption is unavailable.

When $\sum_t\|(\mathcal D h)_t\|_2=\widetilde O(\sqrt V)$, pairing with the interpolation curl costs $\widetilde O(V/N+V/\sqrt b)$ by summing the layer norms. These last bounds concern fixed fields in a slab calculation. Establishing the Gaussian law, the interpolation estimate, the tube, and the gauge normalization are separate requirements for a Wilson gap proof.
