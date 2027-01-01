# Bulk susceptibility in every bounded coupling window

29 December 2026 · Proof for review · [Second price coefficient](WILSON_SECOND_PRICE_COEFFICIENT.md) · [Bulk comparison](WILSON_BULK_SUSCEPTIBILITY.md)

## 1. Short intervals

Let $f(b)$ be the infinite-volume pressure per site for the ordinary $SU(2)$ Wilson law with density proportional to $\exp(-b\sum_f X_f)$. Use $a=9/2$. As in [the scalar response estimate](WILSON_BULK_SUSCEPTIBILITY.md#1-results) set
$$
 \mu=f'',\qquad \kappa(b)=b^2\liminf_{h\downarrow0}
        \frac{f(b+h)+f(b-h)-2f(b)}{h^2},\qquad e(b)=(\kappa(b)-a)_+ .
$$
The second derivative is taken as a measure. For every fixed $H>0$ the conclusion here is
$$
 \boxed{\displaystyle
   \sup_{I\subset [b-H,b+H]}\big\|\,t^2 d\mu(t)-a\,dt\,\big\|_{\rm TV(I)}
                  \longrightarrow0,\qquad
                 \int_{b-H}^{b+H} e(t)\,dt\longrightarrow0.}           \tag{1}
$$
The norm denotes the total variation mass on the indicated interval. In particular this includes any singular part of the pressure curvature. There is no claimed power rate in (1).

Indeed the [price expansion (1)](WILSON_SECOND_PRICE_COEFFICIENT.md#1-statement) for the finite-volume pressures gives
$$
        -f'_\pm(t)=a/t+c/t^2+o(t^{-2}) .                            \tag{2}
$$
For clarity, define $\omega(R)$ as the supremum of $|t^2(-f_n'(t)-a/t-c/t^2)|$ over $t\ge R$ and $n\ge t$. This tends to zero. On any compact interval of such $t$ take $n$ larger than its upper endpoint, integrate the bounds, and pass to the pressure limit. Taking short secants to either side then gives (2), with one common error bound $\omega(b/2)$ on the window for large $b$. No interchange of a derivative with a thermodynamic limit is needed. The pressure exists by the usual tiling estimate, since deleting each face changes the log integral by at most $2t$. Integrating (2) also gives $f(b)=-a\log b+C_0+c/b+o(1/b)$ for a constant $C_0$.

Write $J=[l,r]\subset [b-H,b+H]$. Then
$$
 \mu(J)= f'_+(r)-f'_-(l)
     =\int_J (a/t^2+2c/t^3)\,dt+O(\omega(b/2)/b^2).
$$
In particular
$$
 \left|\int_J t^2\,d\mu-a|J|\right|
         \le C_H\big(|J|/b+\omega(b/2)\big)
$$
by multiplying the total mass estimate by $b^2$ and bounding the change in the weight. By the [lower curvature measure bound](WILSON_BULK_SUSCEPTIBILITY.md#2-how-much-of-the-pressure-is-available),
$t^2\,d\mu\ge(a-C b^{-1/29})\,dt$ there. Thus the negative variation of the difference costs at most $C b^{-1/29}|J|$ and
$$
         \|t^2 d\mu-a\,dt\|_{\rm TV(J)}
         \le C_H\left(b^{-1/29}|J|+\omega(b/2)\right).              \tag{3}
$$
Almost everywhere $\kappa(t)=t^2 d\mu_{\rm ac}/dt$, by triangular differentiation of measures. This proves (1). For the finite pressures the same proof through (3) applies uniformly if the finite lower curvature estimate is available on the whole interval, for example for $n\ge 2b$ by [the direct argument](WILSON_MEAN_DIRECT.md#6-a-separate-refinement-from-the-shared-walls).

## 2. Bare coefficients along any prescribed sequence

Put $\delta(b)=\sqrt{\omega(b/2)+1/b}$. For all large $b$ there is a $t\in[b,b+\delta(b)]$ with
$$
                      e(t)\le C\big(b^{-1/29}+\delta(b)\big).
$$
This follows by dividing (3) by $\delta(b)$ and using the average. One may take $t$ at points of twice differentiability, or use the interval on the left. In particular, given any sequence $b_j\to\infty$, one can take $t_j-b_j=o(1)$ with $e(t_j)\to0$. For any fixed real $\alpha,\beta$,
$$
      \frac{\exp(\alpha t_j)t_j^\beta}{\exp(\alpha b_j)b_j^\beta}\to1 .
$$
This last statement is about the indicated numerical scale function. It assumes no specific formula for a physical correlation length.

For these $t_j$, uniformly over all periodic Gibbs limits at that coupling, all finite supports and all nonzero complex weights on faces, [the bulk covariance estimate (2)](WILSON_BULK_SUSCEPTIBILITY.md#1-results) gives
$$
 \sup_{\nu,w}
 \frac{\left|\operatorname{Var}_\nu(\sum_f w_f t_j X_f)
        -\tfrac32\|P\operatorname{diag}(w)P\|_{\rm HS}^2\right|}{\|w\|_2^2}
                         \longrightarrow0.                         \tag{4}
$$
Here $P$ is the infinite-volume projection on curls. The same conclusion holds in relative measure in every interval of a fixed positive length tending to infinite coupling. It also holds for finitely many prescribed bounded additive shifts simultaneously after one common retuning of size $o(1)$, by applying (3) to each shifted interval and averaging their sum, using $\omega(b/3)$ in place of $\omega(b/2)$ for all shifts.

## 3. What a mass-gap argument would still need

By [the spectral consequence for linear readings](WILSON_BULK_SUSCEPTIBILITY.md#6-consequence-for-ordinary-variance-tests), (4) forces the fraction of ordinary variance in any shrinking interval of tick energies at the origin to vanish for those readings. An arbitrarily small fraction can still support arbitrarily small positive energies. Even a single pole of weight $\varepsilon_j\downarrow0$ at energy $\varepsilon_j^2$ would escape such a test. With a different field normalization that pole could carry finite weight. Neither (4) nor the pressure expansion proves a uniform lower edge on the reconstructed local spectrum or constructs the interacting continuum law. Also (3) gives no fixed-point upper bound for $\kappa(b)$ at every prescribed $b$.

