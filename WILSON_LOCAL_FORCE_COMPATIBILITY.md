# A local compatibility test for a proposed Wilson force correction

28 December 2026 · Analytic proof for review · [Paired forces](WILSON_PAIRED_FORCE_ROTATION.md) · [Consequence for paths](WILSON_SINGLE_PATH_OBSTRUCTION.md)

## 1. Sampling many remote sites

Use the four-dimensional periodic $SU(2)$ Wilson law $\mu\propto e^{-\beta S}$ with half-trace price and $\beta\to\infty$. At each marked link $i$ use root site zero, a fixed unit root axis $e$, weights $w_l=1+\min(|x_l-x_i|^2,R^2)$, and a proposed force correction $Z_i$ from the [pair identity](WILSON_PAIRED_FORCE_ROTATION.md#1-an-exact-family-of-subtractions). Use the convention $T_{k,a}(U_k)=aU_k$ in left multiplication frames for taking components. We require the following consequences of that identity, including the diagonal. There is a skew block matrix $B$ such that for scalar functions $a,L$
$$
   \int a\,dL[Z_i]\,d\mu
             =\beta^{-1}\int (D L)^\top B\, D a\,d\mu,\qquad
           \|B_{kl}\|_{\rm op}\le H(1+|x_k-x_l|)^{-2}.             \tag{1}
$$
Use fixed $H$, with blocks zero unless both tails are in the radius-$R$ ball. Here $B$ does **not** include $1/\beta$. The test below does not differentiate $B$. We use (1) for smooth inputs and also for products with a squared Sobolev weight by approximation when $Z_i$ is bounded at fixed mesh.

Take vectors $f_i$ with $|f_i|\le1$,
$$
   F=\sum_i\|f_i\|_2^2>0,\qquad
   \log(16n/F)=O(\beta),\qquad
       \sum_{i,k}w_k\|D_k f_i\|_2^2=o(\beta F),                      \tag{2}
$$
where $n$ counts sites. Sample $(i,U)$ with weights $|f_i|^2/F$ against counting measure times $\mu$. Then choose uniformly one of $N$ distinct sites $x$ prescribed for $i$, at distance at most $C r$ from its root, with $r\to\infty$, $r=o(R)$, periods greater than $4R+8$, and $N\to\infty$. The lists may depend on the correction recipe but are deterministic. Write $\mathbb E_*$ for this joint law. Use the distance of $Z_i$ to the affine set of gauge velocities with $b_0=e$,
$$
 d_i^2=\inf_{b_0=e}\sum_{l=(y,z)}
               |b_y U_l-U_l b_z-(Z_i)_l|^2/w_l,\qquad
                   \mathcal D=F^{-1}\sum_i\mathbb E |f_i|^2 d_i^2 .
$$
Suppose
$$
                            \beta r^2\mathcal D/N\to0 .             \tag{3}
$$
Even $N$ of order $r^3$ will give a useful test. No reconstruction assumption is used in this note.

Use any fixed finite neighborhood of $x$, transporting all colors to $x$ by fixed short local paths. Write $K=d^*d$ on scalar link slots of the infinite lattice, $d$ the ordinary plaquette curl. Use $3\times3$ color blocks in these common frames and suppress identity factors. Suppose each fixed block of $B$ there can be replaced, with error going to zero in probability, by a bounded smooth block $\widehat B$, skew as a matrix of blocks. For each such replacement require
$$
   \sup_U\sum_k (1+|x_k-x|)^{-2}|D_k\widehat B_{lm}|=o(\sqrt\beta)  \tag{4}
$$
uniformly in the samples. Only the finitely many blocks entering a given test require this hypothesis. Constants may depend on the fixed offsets.

Then with $D^B=K\widehat B K$, a finite sum in each entry, for any fixed link offsets $l,q$,
$$
       \boxed{\displaystyle
          \mathbb E_*\big\|6D^B_{lq}-K_{lq} D^B_{ll}\big\|_{\rm HS}^2
                                                       \to0 .}     \tag{5}
$$
The important feature is that (5) is an estimate of a **square**, including the dependence of $\widehat B$ on the links. It cannot be inferred just by checking the mean of a transported rotation.

## 2. Flat patches and force statistics in the selecting law

All fixed plaquettes about $x$ have chords to one tending to zero in this law. Indeed for the union of at most $C_1 N$ specified faces about the samples for one $i$, [sparse erasure](WILSON_SPARSE_PRICE_ERASURE.md#1-erasure-on-arbitrary-periodic-rectangles) bounds the ordinary expectation of the exponential of $\beta$ times their summed price by $(2+\beta)^{C_2N}$. After selection the factor is at most $4n/F$. Jensen bounds the expected sum divided by $N$ by $O(\log(2+\beta)/\beta+1/N)$. Repetitions have bounded multiplicity since the sites are distinct. Short local loops tend to identity by a fixed filling.

Let $X_k=\sqrt\beta\,D_k S$, expressed as a color at $x$ using the short paths, for any fixed list of distinct nearby links. Denote the transporting rotations by $O_k$ and set $T_{ka}=(O_k^\top a)U_k$ for fixed basis colors $a$ at $x$. As the path to a tail may use $k$, the Haar divergence of this vector field is bounded, which is sufficient. Uniformly, $D X/\sqrt\beta$ is bounded and supported in a fixed patch. For any two fixed slots,
$$
       T_{ka} X_{lb}/\sqrt\beta=K_{lk}\delta_{ab}+o_{\Pr_*}(1) .    \tag{6}
$$
Indeed in the local path frames all links of the patch tend to one, and terms differentiating the frames multiply forces tending to zero. At identity the Hessian is $d^*d$ since the quadratic term in $S$ is $\|du\|^2/2$. In particular $K_{ll}=6$. No rate of flatness is needed here.

The joint vectors $X$ are tight. In a single slot integrate $T_{ka}$ against $|f_i|^2 X_{ka}$ and divide by $\sqrt\beta$. Since $\sqrt\beta\,T_{ka}S=X_{ka}$, the bounded differentiated force, the bounded Haar divergence and (2) give
$$
       \mathbb E_* X_{ka}^2\le C+O(1)(\mathbb E_*X_{ka}^2)^{1/2}.
$$
The term differentiating the density uses Cauchy–Schwarz and $\sum_i\|D_k f_i\|^2$ averaged over the samples, bounded by the total in (2). This proves a uniform second moment bound at each fixed offset.

In any joint subsequential limit of $X$ and a finite list of entries of $\widehat B$, $X$ is a centered Gaussian of covariance $K\otimes I_3$ restricted to the list, **independent of those entries**. For a direct proof, integrate $T_{ka}$ on $|f_i|^2 P(\widehat B)\exp(\mathrm i t\cdot X)$ with any polynomial $P$, and divide by $\sqrt\beta$. Differentiation of $f_i$ costs $o(1)$ by (2) and of $P$ costs $o(1)$ by (4). The Haar divergence costs $O(1/\sqrt\beta)$. Equation (6) and boundedness pass through the expectation, as does a single factor $X_{ka}$ by uniform integrability. In the limit the characteristic function with multiplier $P$ therefore solves
$$
          \partial_{t_{ka}}\chi_P=-\sum_l K_{kl}t_{la}\chi_P .
$$
Integrating on rays gives $\chi_P(t)=\chi_P(0)\exp(-t^\top Kt/2)$. Polynomial approximation on the bounded coefficient set gives the assertion, also for singular covariance. The argument also permits any extra bounded smooth coefficients satisfying (4).

## 3. Horizontal tests of the residual

Fix two distinct offsets $l,q$ and put
$$
    L=\tfrac12|X_l|^2,\qquad
    a=\chi_T(X_l,X_q)\, X_l^\top N_0 X_q,\qquad
                      N_0=6D^B_{lq}-K_{lq}D^B_{ll}.
$$
The smooth cutoff is one on the ball of radius $T$, zero outside twice that radius, with derivative bounded by $C/T$ for $T\ge1$. The observable $L$ is exactly gauge invariant, so $dL$ annihilates every gauge velocity. On the support of $a$, $|a|\le C_T$ and $|D L|\le C_T\sqrt\beta$ with finite local support. For any common choice of the parameters $b$ across the $N$ tests for a given root and configuration, the mean absolute pairing is bounded by Cauchy–Schwarz using the bounded overlap of their derivative supports. Infimizing over $b$ and integrating yields
$$
                   |\mathbb E_* a\,dL[Z_i]|
                        \le C_T(\beta r^2\mathcal D/N)^{1/2}=o(1).  \tag{7}
$$
Thus one does not need to estimate the size or derivatives of an optimizing $b$.

Apply (1) to $|f_i|^2 a$ at each test. The term differentiating $|f_i|^2$ is bounded after normalization by
$$
      \frac{C_T}{\sqrt\beta}
          \left(F^{-1}\sum_{i,k}w_k\|D_k f_i\|_2^2\right)^{1/2}
                                                               =o(1).
$$
Indeed each needed row obeys $\sum_k\|B_{lk}\|^2/w_k\le C$ by [the Green row summation](WILSON_GREEN_KERNEL_BOUNDS.md#2-energy-of-the-commutator), or by summing $(1+|x_k-x_l|)^{-4}(1+|x_k|)^{-2}$ in lifted coordinates with origin at the marked root. The term differentiating $N_0$ is $o(1)$ by (4) since the other derivative costs only $C_T\sqrt\beta$. All remaining derivatives are local. In them replace $B$ by $\widehat B$ and the normalized derivatives of $X$ by $K$ using boundedness at fixed $T$ and (6). Along a subsequence as in §2 the result of (7) is
$$
         0=\mathbb E_{\rm lim}\big[
                     (\nabla_X L)^\top D^B \nabla_X a\big] .
$$
Here $D^B$ and $N_0$ denote their limits and derivatives in the displayed expression hold those matrices fixed. Now let $T\to\infty$, using Gaussian moments in the limiting integral only. The result is
$$
  0=\mathbb E_{\rm lim}
         [ X_l^\top D^B_{ll}N_0 X_q+
                             X_l^\top D^B_{lq}N_0^\top X_l]
    =\mathbb E_{\rm lim}\langle 6D^B_{lq}-K_{lq} D^B_{ll},N_0\rangle_{\rm HS}.
$$
The first term uses skewness of $D^B_{ll}$ and the covariance $K_{lq}I_3$, the second uses $K_{ll}=6$. This is the desired squared norm. Since the coefficient list is bounded, every subsequence admits such a further limit and (5) follows. The case $q=l$ is an identity.

The cutoff order matters. The proof does not assume convergence of the untruncated second moments of the actual forces under the selecting law.
