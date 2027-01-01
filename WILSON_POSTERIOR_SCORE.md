# Removing the conditional interaction from the Wilson purity response

[Purity response](WILSON_PURITY_RESPONSE.md) · [Moving Gaussian observation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/moving.md) · [Finite checks](scripts/wilson_posterior_score.py) · [Record](data/wilson_posterior_score.json) · [Window test](WILSON_RESPONSE_WINDOW.md#5-removing-a-conditional-interaction-without-changing-the-test) · [Signed score](WILSON_REGRESSION_SCORE.md)

For a temporal plaquette sum $X\cdot Y$, split the Wilson step by a Gaussian observation. Regress on its two ends separately, conditional on the observation. The remaining interaction has an **operator bound independent of spatial volume**. On energies $mE=O(1)$ its contribution to the $m$-scaled diagonal score is $O(1/\beta)$. A polynomial in the transfer lets us apply this subtraction to the entire spectrum with a controlled error in the reflected norm. In particular the necessary integrated signal of [purity response (16)](WILSON_PURITY_RESPONSE.md#7-disjoint-bands-and-an-integrated-upper-bound) survives the subtraction, with the same constant.

This is a restriction on where the signal can occur. There is no upper bound here on the remaining regression or the spatial score. The construction uses the finite-volume Perron vector.

## 1. The conditional interaction

Use the ordinary isotropic $SU(2)$ Wilson step at $\beta>0$ on a fixed periodic spatial triple, with probability Haar. Write $X,Y$ for the $M$ spatial links in unit quaternion coordinates on adjacent slices. In temporal gauge the kernel before gauge projection is
$$
 w(X)e^{\beta X\cdot Y}w(Y),\qquad
 w(X)=e^{\beta V(X)/2},
$$
where $V$ is the spatial real plaquette sum. Restrict to gauge-invariant functions to obtain $K$. Equivalently compress both ends by the gauge projection. This is the usual temporal-connector integral, since the unprojected operator commutes with simultaneous gauge transformations. Use $P=K/\rho$, $\rho$ the top eigenvalue, and let $\phi>0$ be the unit Perron vector. In the following pair law put $h=w\phi$,
$$
 d\mathbb P(X,Y)=\rho^{-1}h(X)e^{\beta X\cdot Y}h(Y)\,dX\,dY .
$$
Both marginal laws are $\pi=\phi^2 dX$. On invariant functions the conditional expectation operator is $\phi^{-1}P\phi$. No restriction on momentum or flux sectors is imposed.

For $t\in\mathbb R$ take independent standard normal noise $Z$ in $4M$ real dimensions and set
$$
 a_\pm=\sqrt\beta\,e^{\pm t/2},\qquad g_t=a_+X+a_-Y+Z,\qquad
 x_t(g)=\mathbb E[X\mid g_t=g],\quad y_t(g)=\mathbb E[Y\mid g_t=g].
$$
The two ends are independent conditional on $g_t$. Indeed the Gaussian cross term cancels $\beta X\cdot Y$ and $|X|^2=|Y|^2=M$. Their posterior densities are proportional to $h(X)e^{a_+ X\cdot g}$ and $h(Y)e^{a_-Y\cdot g}$. Subtracting
$$
             (X-x_t)\cdot(Y-y_t)
$$
from $X\cdot Y$ leaves $x_t\cdot Y+X\cdot y_t-x_t\cdot y_t$. This is the orthogonal projection onto sums of functions of $(g_t,X)$ and $(g_t,Y)$, since the residual has zero conditional mean given either pair.

Fix $T>0$. Define $B$ by multiplying the **unprojected** kernel divided by $\rho$ by
$$
 b_T(X,Y)=\frac{1}{2T}\int_{-T}^T
     \mathbb E_Z[(X-x_t(g_t))\cdot(Y-y_t(g_t))]\,dt
$$
and compressing as for $K$. It is bounded and self-adjoint by $t\leftrightarrow-t$ and exchange of ends. All auxiliary quantities are evaluated at the given coupling. They will not be differentiated in $\beta$.

**Claim.** In quadratic form order on the invariant space,
$$
          \boxed{\quad -(I-P^2)\ \le\ 2\beta T B\ \le\ I-P^2,\qquad B\phi=0 .\quad}       \tag{1}
$$
For the proof use [GBR13–15](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/moving.md#2-directional-derivatives-with-no-dimension-loss). Here are details to specify the domain and normalization. For smooth real invariant $f$, set $U_t=\mathbb E[f(X)\mid g_t]$, $W_t=\mathbb E[f(Y)\mid g_t]$ as functions of $g$, and write $\eta_t$ for the observation law. Differentiating the posterior gives
$$
 \nabla U_t=a_+\mathbb E[(X-x_t) f(X)\mid g_t],\qquad
 \nabla W_t=a_-\mathbb E[(Y-y_t) f(Y)\mid g_t].
$$
Conditional independence gives exactly
$$
 2\beta T\langle\phi f,B\phi f\rangle
     =\int_{-T}^T\int\nabla U_t\cdot\nabla W_t\,d\eta_t\,dt .
$$
Writing $m_+=a_+x_t,\ m_-=a_-y_t$, direct differentiation gives
$\partial_t U_t=g\cdot\nabla U_t/2$,
$\partial_t\eta_t=-\operatorname{div}[\eta_t(m_+-m_-)]/2$ and
$\Delta U_t+2m_+\cdot\nabla U_t=0$. For the last identity both numerator and denominator in the posterior solve $\Delta r=M a_+^2 r$. Thus for $F(t)=\int U_t^2\,d\eta_t$,
$$
 F'(t)=\int U_t(g+m_+-m_-)\cdot\nabla U_t\,d\eta_t
       =\int |\nabla U_t|^2\,d\eta_t .
$$
The second equality uses $\nabla\log\eta_t=m_++m_- -g$ and Gaussian integration by parts with the indicated density. All derivatives involved on compact $t$ intervals have Gaussian integrability by boundedness of the spins. At $+\infty$, $g_t/a_+$ estimates $X$ in mean square, so $F(+\infty)=\|f\|_\pi^2$ by optimality of conditional expectation and continuous bounded approximation. At $-\infty$, $a_+g_t\to\beta Y$ in probability and the bounded continuous posterior ratio tends to $\phi^{-1}P(\phi f)(Y)$. Hence $F(-\infty)=\|P(\phi f)\|^2$. The same integrated gradient cost holds for $W_t$ by reflection. Cauchy–Schwarz now proves (1), first on smooth real functions and by density and symmetry on the whole space. The vacuum assertion also follows immediately by taking one endpoint function constant in the gradient pairing.

For a projection $\Pi_\lambda$ onto an eigenvalue $\lambda=e^{-E}>0$ of $P$, this already gives
$$
   m\|\Pi_\lambda B\Pi_\lambda\|/\lambda
               \le \frac{m\sinh E}{\beta T}.                     \tag{2}
$$
Thus on any fixed $mE\le L$ the unfiltered subtraction changes the scaled logarithmic score by $O_L(1/(\beta T))$. The $1/\lambda$ in the score makes a direct sum over the full spectrum problematic. For example take one level at $1$ and $J^m/256$ levels at $1/J$ with $J$ a multiple of $256$. Then $z_m=1+1/256$, $2\log z_m-\log z_{2m}<G$, yet $z_{m-2}=1+J^2/256$ is unbounded. This is a control for using the purity alone.

## 2. A short polynomial filter

For an integer $r\ge1$ define the polynomial $U_{r-1}(\cos u)=\sin(ru)/\sin u$ by continuity at the endpoints, and use
$$
 A=P\,U_{r-1}(P)/r,\qquad D=K'-\rho A B A .
$$
The polynomial notation here is independent of the conditional mean in §1. The insertion $D$ combines a marked step with at most $2r$ additional transfer steps. Polynomial coefficients may be signed. We use $D$ only as a trial insertion. On a diagonal block the fraction of $B$ removed is $A(\lambda)^2$. For $0\le\lambda\le1$,
$$
 |A(\lambda)|\le1,\qquad
 0\le1-A(\lambda)^2\le \tfrac23(r^2+2)(1-\lambda).
$$
Indeed $U_{r-1}(\cos u)/r$ is the average of $\cos((r-1-2j)u)$ over $0\le j<r$. Use $1-\cos(ku)\le k^2(1-\cos u)$ and the mean square $(r^2-1)/3$ of those integers.

Set $L=P^{1/2}U_{r-1}(P)/r$ and $H=L B L$. Then
$$
        A B A=P^{1/2}H P^{1/2},\quad H\phi=0,\qquad
        \boxed{\|H\|\le\delta_r:=\frac1{2\beta T r^2}.}            \tag{3}
$$
In fact (1) sandwiches $2\beta T H$ between $\pm L^2(I-P^2)$ and
$(1-\lambda^2)U_{r-1}(\lambda)^2=\sin^2(ru)\le1$. Only integer transfer powers enter $D$. The filter avoids assuming any earlier-clock moment estimate at the short end.

## 3. Reflected norm and signed response

For any symmetric insertion $J$ on the same space write
$$
 \mu_l(J)=\operatorname{Tr}(K^{l-1}J)/Z_l,\qquad
 V_m(J)=2m[\mu_m(J)-\mu_{2m}(J)],\qquad Z_l=\operatorname{Tr}K^l .
$$
Let $C_m(J)$ be the squared Hilbert–Schmidt norm of
$K^{(m/2-1)/2}(J-\mu_m(J)K)K^{(m/2-1)/2}/\sqrt{Z_m}$ for even $m\ge4$.
Let $C_m^{=}(J)$ retain only the equal-eigenvalue blocks. In particular $V_m(K')=R'_m$. With $z_l=\operatorname{Tr}P^l$ put $p_{l,i}=\lambda_i^l/z_l$ and $q_l=1-1/z_l$. Use multiplicities and index the vacuum by $0$.

The squared norm for $J=\rho ABA$ before centering is
$$
 \frac1{z_m}\sum_{i,j}(\lambda_i\lambda_j)^{m/2}|H_{ij}|^2
      \le\frac{\operatorname{Tr}(P^m H^2)}{z_m}\le q_m\delta_r^2,
$$
by the arithmetic-geometric mean inequality, symmetry and (3). Centering is orthogonal projection and the equal-block projection is also contractive. Therefore, for either $C=C_m$ or $C=C_m^{=}$,
$$
      \left|m\sqrt{C(K')}-m\sqrt{C(D)}\right|
                                  \le m\sqrt{q_m}\,\delta_r .    \tag{4}
$$
No simultaneous diagonalization of the two insertions on degenerate blocks is needed.

Use the spatial cube $2m$ and the [threshold $R_m\le G$](WILSON_PURITY_RESPONSE.md#3-enlarging-the-box-restores-a-margin). The [binary comparison](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods) gives
$z_m-1\le e^{-5.3}$, so $q_m\le q_*=(1+e^{5.3})^{-1}<0.005$. For every excited index,
$p_{2m,i}/p_{m,i}\le e^{-5.3}(1+e^{-5.3})<1$. Since $\mu_l(\rho ABA)=\sum_i p_{l,i}H_{ii}$, we get
$$
          |R'_m-V_m(D)|\le 2m(q_m-q_{2m})\delta_r
                                    \le 2m q_* \delta_r.          \tag{5}
$$
The pairing in [purity response (2)](WILSON_PURITY_RESPONSE.md#1-the-single-clock-inequality) is linear in the centered insertion. In particular $|V_m(D)|\le\chi m\sqrt{C_m^{=}(D)}$ on this threshold set.

## 4. The integrated obstruction

Take any fixed $T>0$, for example $T=1$, and at each $\beta>0$ set
$$
 r=\left\lceil\sqrt{m/\min(\beta,\beta^{1/3})}\right\rceil,\qquad
 u(\beta)=\min(1,\beta^{-2/3}).
$$
Then $m\delta_r\le u(\beta)/(2T)$, including at arbitrarily small positive coupling. Set $D=K'$ at $\beta=0$. For $\beta,m\to\infty$, $r^2/m\to0$ and $A(\lambda)^2\to1$ uniformly on each bounded $mE$ interval. The $m$-scaled error from the entire filtered interaction goes to zero there and in (4)–(5) on the threshold set. For example along the diverging-coupling points of [purity response (12)](WILSON_PURITY_RESPONSE.md#6-a-cumulative-alternative-and-a-necessary-spectral-signal) the same lower bound holds for $m^2 C_m^{=}(D)$. This pointwise statement alone does not assume those points must have diverging coupling.

For the stronger integral conclusion, use exactly the disjoint open bands $E_m$ and range $n_0<m\le N$ of [purity response §7](WILSON_PURITY_RESPONSE.md#7-disjoint-bands-and-an-integrated-upper-bound). Denote by $W_N^D$ the function equal to $m\sqrt{C_m^{=}(D)}$ on the active band and zero otherwise. Write $W_N$ for the original function. These functions are measurable by the equal-block approximation there, continuity of the simple Perron projection at positive coupling, and the countable choices of $r$. By disjointness and (4),
$$
  \boxed{\|W_N-W_N^D\|_{L^2(0,b)}\le
      \frac{\sqrt{q_*}}{2T}\left(\int_0^\infty u(\beta)^2d\beta\right)^{1/2}
      =\frac{\sqrt{q_*}}{T}.}                                    \tag{6}
$$
In particular the compact part below $\beta=1$ costs a bounded amount even if infinitely many bands meet it. No estimate on the individual unmodified responses there is required. At a finite failure $R_N(b)>G$, [purity response (14)](WILSON_PURITY_RESPONSE.md#7-disjoint-bands-and-an-integrated-upper-bound) now implies
$$
 \frac{S}{\chi}\big[\log(N/n_0)-66/n_0\big]
           \le\sqrt b\left(\|W_N^D\|_{L^2(0,b)}+\sqrt{q_*}/T\right).
$$
Consequently under exactly the history, scale, ordered-limit and field hypotheses of [purity response (16)](WILSON_PURITY_RESPONSE.md#7-disjoint-bands-and-an-integrated-upper-bound), with $b=b_{\rm ref}(D_{\rm ticks})\sim\xi\log D_{\rm ticks}$ and $N$ rounded up to even from a fixed positive multiple of $D_{\rm ticks}$, accumulation of positive energies at zero requires
$$
 \boxed{\displaystyle
 \limsup_{D_{\rm ticks}\to\infty}\frac{1}{b}
        \sum_{n_0<m\le N,\ m\ {\rm even}}
        \int_{[0,b]\cap E_m} m^2 C_m^{=}(D)\,d\beta
       \ge \frac{S^2}{\chi^2\xi^2}=0.1715665416\ldots .}            \tag{7}
$$
The use of $D_{\rm ticks}$ here distinguishes the physical resolution from the trial insertion. Equation (6) in fact preserves the normalized upper limit of the squared norm, finite or infinite. It does not show that the whole original signal is at bounded $mE$. The filter can leave the conditional interaction at much higher energies, and the additive projection and spatial plaquettes still need control.

The [script](scripts/wilson_posterior_score.py) checks the posterior identities by numerical quadrature in a two-spin model and the filter and matrix inequalities by rational arithmetic. These are finite controls for the argument, without estimates on the Wilson trajectory.
