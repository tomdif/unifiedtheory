# Moving the scalar vacuum estimate between Wilson boxes

[Reference response](WILSON_VACUUM_RESPONSE.md) · [Leading susceptibility](WILSON_VACUUM_LEADING.md) · [Conditional Gaussian comparison](WILSON_SCALAR_SATURATION.md) · [Dyadic test](WILSON_DYADIC_TEST.md) · [Finite checks](scripts/wilson_vacuum_size.py) · [Record](data/wilson_vacuum_size.json)

For comparable rectangular boxes the leading action variance, a growing interval in central-limit units without Fisher zeros, and stability of the **unsubtracted** dyadic difference follow from the reference susceptibility and **one short pressure bound at the prescribed coupling**. This includes boxes smaller than the reference. The key step uses powers of the complex transfer over long slabs. On vertical lines their even Schatten norms have a Wilson integral with alternating imaginary couplings. The fluctuations in independent interiors damp this integral at the leading Gaussian rate.

## 1. Input and conclusions

Use the periodic isotropic four-dimensional $SU(2)$ Wilson model with normalized product Haar. For a rectangular torus $Q$ with $V_Q$ sites write
$$
 A_Q=\sum_{f\subset Q}\left(1-\tfrac12\operatorname{Tr}U_f\right),
 \qquad Z_Q(z)=\int e^{-z A_Q}\,dU,\qquad f_Q(t)=V_Q^{-1}\log Z_Q(t)
$$
for real $t$ in the last definition. Let $D$ be the mesh resolution in ticks per physical unit, $b\asymp\log D$ the prescribed real coefficient, and $R$ the reference cube of side $P D$. Fix its physical period index $p$ throughout refinement. Use
$$
 L=\lfloor(b/2)^{1/29}\rfloor,\qquad
 h=b\sqrt L/D^2,\qquad
 F(z)=f_R(b)+(z-b)f_R'(b)+\frac{9}{4b^2}(z-b)^2 .
$$

We need two real inputs on the same history.

* The reference satisfies $t^2 f_R''(t)=9/2+O_p(t^{-49/256})$ on a fixed interval about $b$. This is [Leading susceptibility (1)](WILSON_VACUUM_LEADING.md#1-result) under its stated assumptions. In particular for every fixed $M$, uniformly on $|t-b|\le Mh$,
  $$
       |f_R(t)-F(t)|\le C_M D^{-4}.                              \tag{1}
  $$
  Indeed $|b^2 f_R''(t)-9/2|=O(1/L)$ there, and $h^2/(Lb^2)=D^{-4}$.
* For constants $0<c<C$, the comparison boxes have periods in $[cD,CD]$. Assume the short-pressure bound A6 at **$b$ alone** on a cube $S$ of fixed positive physical side up to rounding, with tick side at most $c_*D$ for some $0<c_*<\min(c,P)$, in the form
  $$
            f_S(b)-f_\infty(b)\le K D^{-4}.                       \tag{2}
  $$
  Here $f_\infty$ is the common infinite-volume pressure per site. Normalized pressure decreases in each length by the positive transfer power sums. Thus for any $Q$ with sides at least those of $S$, $f_Q(b)$ and $f_R(b)$ are within $K D^{-4}$ of each other. A single comparison at the center giving this last property suffices.

These are distinct assumptions. In particular the real-trial and gain statements used for the reference give no cross-volume identity for the bare coupling obtained by independent tuning on another torus. We always use the coefficient of $R$, including on smaller boxes. The analytic argument for $R$ uses the fixed penalty of the pinned calendar, the defining half-trace price, and the free-link count $3V_{\rm fine}+V_{\rm coarse}$ in [Leading susceptibility §4](WILSON_VACUUM_LEADING.md#4-the-two-normalization-factors-combine). Its determinant constants cancel in trial differences at that step. A comparison between different volumes would have to track them separately. This note takes the source-based reference estimate as input and supplies no independent verification of the upstream formalization or of (2).

For some $\rho>0$ independent of $D,Q$ the logarithm real at $b$ extends analytically with
$$
 \boxed{\displaystyle
     \sup_{|w|\le\rho} D^4|f_Q(b+hw)-F(b+hw)|\le C_0 .}          \tag{3}
$$
In particular $Z_Q$ is zero-free on this disk in the bare variable. Constants may depend on $p,c,C,c_*,K$. This improves the comparison in [Prescribed band §4](WILSON_PRESCRIBED_BAND.md#4-comparison-boxes-at-the-very-same-coefficient) by recovering the leading constant and using only central pressure information even for smaller rectangles. The proof of (3) also applies to $R$ by increasing the comparison range.

Cauchy's estimates give $|f_Q^{(r)}(b)-F^{(r)}(b)|\le C_r D^{-4} h^{-r}$ for $r\ge1$, in particular
$$
 \left|f_Q'(b)-f_R'(b)\right|\le \frac{C_1}{bD^2\sqrt L},
 \qquad
 \left|b^2 f_Q''(b)-\tfrac92\right|\le C_2/L.                     \tag{4}
$$
For the centered action $b(A_Q-\mathbb E_b A_Q)/\sqrt{V_Q}$ the log moment generating function tends locally uniformly to $9t^2/4$ on every fixed complex $t$ disk. Indeed the shift $-tb/\sqrt{V_Q}$ has size $O(h/\sqrt L)$ there. After removing constant and linear terms, the remainder of the bounded logarithm in (3) contributes $O(1/L)$ by Cauchy, and the quadratic in $F$ gives $9t^2/4$. This yields Gaussian convergence in law and of all fixed moments, uniformly over the indicated rectangles.

## 2. Damping of a signed Wilson action

For this section all periods are comparable to $D$ with arbitrary fixed comparison constants. Split one period into a bounded number of slabs of lengths comparable to $D$. Give each slab a sign $\pm1$. Let $A_\pm$ be the price with each crossing plaquette assigned its slab sign and each static plaquette assigned the mean of the two adjacent signs. The latter convention includes static faces on a switch plane. Constant signs are allowed. For $|t-b|\le Mh$ and $|y|\le Lh$ we claim
$$
 \left|\mathbb E_{t,Q} e^{-iy A_\pm}\right|
 \le \exp\left[-\left(\tfrac94-\frac{C'}L\right)
                    V_Q y^2/b^2\right]+e^{-c'V_Q}.               \tag{5}
$$
Only the ordinary real Wilson law enters the proof of (5).

Pack closed $L$-step four-boxes separately within each slab, starting at its lower layer. In each coordinate discard the final remainder of fewer than $L$ steps. There are $(1-O(L/D))V_Q/L^4$ boxes. Condition on every link except the interiors as in [Scalar saturation §3](WILSON_SCALAR_SATURATION.md#3-free-variables-with-the-boundary-held-fixed). A link in direction $\mu$ is interior when the three coordinates transverse to $\mu$ are strictly interior. All plaquettes touching such a link belong to that box and touch no interior of any other box. In particular a static face on a slab switch is entirely fixed. Thus the conditional interior laws are independent and, up to a conditioned constant, $A_\pm$ is their sum of box prices $\Phi$ with one sign per box. We count all faces in $\Phi$, including boundary-only faces. The overlap is bounded, so $\sum\Phi\le C A_Q$.

Call a box boundary good if it admits some extension with $t\Phi\le L^5$. This event is measurable in the fixed data by compactness. Except on a set of probability at most $e^{-c'V_Q}$, at most a fraction $C'/L$ of boundaries fail this test. Indeed a fraction greater than $a/L$ forces $t A_Q\ge c_1 a V_Q$ for every extension. We have
$$
       \mathbb E_{t,Q} e^{t A_Q/2}=Z_Q(t/2)/Z_Q(t)\le e^{C_1 V_Q}.
$$
For clarity, the cap and chain bounds in [Marked rectangles §2](WILSON_MARKED_RECTANGLES.md#2-moment-on-a-rectangular-torus) use just one long axis for this ratio. Gauge a spanning tree and integrate the other $3V_Q+1$ links in caps of radius $t^{-1/2}$ for the lower bound $e^{-C V_Q}(c_2 t^{-3/2})^{3V_Q+1}$. Retaining only crossing faces along one period $n$, omitting its final layer, gives the upper bound $(C t^{-3/2})^{3V_Q(1-1/n)}$ at $t/2$ by integration of the open chains. Since $(\log t)/n=o(1)$ the ratio follows. Take $a$ sufficiently large and use Markov's inequality.

### Variance at each good boundary

We need a uniform conditional version of the restricted chart argument of [Scalar saturation §7](WILSON_SCALAR_SATURATION.md#7-a-quantitative-version-for-growing-boxes). After gauging a boundary tree and the incoming time edges of the strict interior vertices, $d_L=(3L+1)(L-1)^3$ links remain, with product Haar before weighting. These gauge changes preserve the conditional price law. Given one good extension in this gauge, integrate all free links in chord balls of radius $1/t$ about it. Each cap has mass at least $c_2 t^{-3}$ and the change in $t\Phi$ is at most $C L^4$ by the four-factor triangle inequality on each face. The conditional denominator is therefore at least
$$
       \exp[-L^5-C L^4(1+\log t)]\ge e^{-2L^5},
$$
since $t\asymp L^{29}$. The conditional probability of $t\Phi>4L^5$ is at most $e^{-2L^5}$, uniformly on the good boundaries. This denominator estimate lets us condition on the good boundaries themselves, before multiplying the characteristic functions.

Here are details of the variance comparison with this larger cutoff. Choose the shortest-path boundary tree of depth at most $4L$. After both tree gauges the full tree has depth at most $5L$. By the square swaps of [Scalar saturation (7)](WILSON_SCALAR_SATURATION.md#geometry-and-the-restricted-chart), every link chord is bounded by $CL^2$ times the maximum face chord. The same estimate holds for an additive assignment zero on this tree with linear curl replacing the face chord. Write links as $\exp(x_e/\sqrt t)$ in imaginary quaternion coordinates. If $t\Phi\le4L^5$ all scaled logarithms have size at most $C L^{9/2}$. On any such fixed multiple of that radius,
$$
 \left\|\sqrt t\,(U_f-1)_f-(BX+r)\right\|_2
       \le C L^{11}/\sqrt t\le C L^{-7/2},
$$
by the four-factor expansion, using $L^{29}\le t$. Here $X$ denotes the free scaled logs, $B$ is their linear curl extended by zero on the other links and $r$ the fixed boundary contribution. The event $t\Phi\le4L^5$ lies inside the chart region
$$
                  \mathcal E=\{\|BX+r\|_2\le 8L^{5/2}\}.
$$
Conversely the additive bound puts the entire ellipsoid within the scaled-log radius used above, so it maps injectively into the chart for large $L$. There the price $t\Phi$ differs from $Q_0=\|BX+r\|_2^2/2$ by at most $C/L$. The log Haar Jacobian after removing constants has modulus at most $CL^{13}/t$, by the squared radial sinc factor.

The linear map $B$ is injective by the additive bound. Under density proportional to $e^{-Q_0}$ on the full free space, $BX+r=G+r_\perp$ with $G$ standard normal on the $3d_L$-dimensional range and $r_\perp$ perpendicular to it. A good extension gives $\|r_\perp\|\le2L^{5/2}$. The variance of $Q_0$ is $3d_L/2$. Restriction to $\mathcal E$ costs $O(e^{-c_3L^5})$ in its first two moments by $\mathbb E e^{\|G\|^2/4}=2^{3d_L/2}$. On $\mathcal E$ the normalized conditional Wilson density dominates $e^{-C/L}$ times the normalized restricted Gaussian. Compare variances by minimizing mean squared deviation over constants and use the $C/L$ uniform price error in standard deviation. Finally multiply by the conditional probability of $\mathcal E$, at least $1-e^{-2L^5}$. We obtain on **every** good boundary
$$
    \operatorname{Var}_{t}(\Phi\mid\text{fixed links})
        \ge \left(\tfrac92-C/L\right)L^4/b^2,                    \tag{6}
$$
using $d_L=3L^4+O(L^3)$ and $t/b=1+o(1/L)$.

For two conditionally independent copies $\Phi,\Phi'$ at that boundary, $|\Phi-\Phi'|\le C L^4$. Thus with conditional expectations
$$
 1-|\mathbb E e^{-iy\Phi}|^2
   =\mathbb E(1-\cos(y(\Phi-\Phi')))
   \ge (1-C y^2 L^8)y^2\operatorname{Var}\Phi .
$$
In our range $y^2 L^8=o(1/L)$. Use $1-u\le e^{-u}$ and take square roots. Multiplying the bounds from (6) over the good boxes, using modulus at most one on the others and integrating the exceptional set proves (5).

## 3. Interpolating an axis and the bare coefficient together

We show that, for every fixed $M_0$, all comparison boxes obey
$$
      f_Q(t)\le F(t)+C_{M_0}D^{-4}\qquad (|t-b|\le M_0h).         \tag{7}
$$
If all periods are at least $PD$, this follows from length monotonicity and (1). To shorten the periods without assuming pressure comparisons away from $b$, choose an integer $k$ with $2k/D\to\lambda$ for $c_*<\lambda<c$. Choose a fixed integer $m>1$ with $m\lambda>\max(C,P)$. Use endpoints $2k$ and $2mk$ for each period. For any target $q\in[cD,CD]$ the number $\theta$ defined by
$$
     \frac{k}{q}=\frac{1-\theta}{2}+\frac{\theta}{2m}
$$
belongs to $(0,1)$ and has a uniform positive lower bound $\theta_0$.

Fix the other three lengths, of product $V_\perp$, between $2k$ and $2mk$. Write $Q_l$ for the torus with the remaining period $l$. We use the symmetric one-tick operator $T_z$ in this last direction, with half the static price at each end and the crossing price of the strip in the kernel, integrating its axial links with Haar. It is entire in Hilbert–Schmidt norm by the bounded finite action, and $T_z^*=T_{\bar z}$ by reversal. For real $t>0$ the operator is positive. Indeed the temporal-gauge crossing factors $e^{-t}e^{t u\cdot v}$ are positive kernels on unit quaternions by their tensor-power series. Their product commutes with the orthogonal gauge projection from integrating the axial links, and one sandwiches it by the real static multipliers. Consequently
$$
       \log\|T_t^k\|_{q/k}=kV_\perp f_{Q_q}(t),
$$
where the subscript denotes a Schatten norm. This holds even if $k$ does not divide the target $q$, since the positive operator power in the trace is exactly $T_t^q$.

For $r=2$ or $2m$ and real $t>0$ we also have
$$
 \begin{aligned}
   \|T_{t+iy}^k\|_r^r
     &=\operatorname{Tr}\left[(T_{t-iy}^k T_{t+iy}^k)^{r/2}\right]\\
     &= Z_{Q_{rk}}(t)\,\mathbb E_{t,Q_{rk}} e^{-iy A_\pm}.         \tag{8}
 \end{aligned}
$$
The signs alternate on $k$-tick slabs. Two opposite imaginary half-prices cancel on each switch plane. The left side is nonnegative. We use the modulus of the expectation on the right. Long powers $k\asymp D$ ensure that (5) applies despite these planes.

Suppose we have
$$
 f_{Q_{2k}}(b)\le F(b)+C'D^{-4},\qquad
 f_{Q_{2mk}}(b+a h)\le F(b+a h)+C'D^{-4}
$$
for some real $|a|\le M$. The first bound always follows from (2). We claim the same upper estimate, with a new constant, at length $q$ and coefficient $b+\theta a h$.

On the strip $0\le\Re w\le1$ set $z=b+a h w$ and consider
$$
        \mathcal T(w)=
       \exp[-kV_\perp F(z)-(a w)^4]\,T_z^k .
$$
For $a=0$ the claim follows from (2). Otherwise this analytic family is bounded in Hilbert–Schmidt norm for each fixed lattice on the whole strip. The kernel modulus is bounded using $\Re z>0$ and the scalar exponent has negative quartic growth at large $|\Im w|$. We need bounds **uniform in the lattice** only on the two boundary lines, at their respective exponents $r=2,2m$.

Put $z=t+iy$ and $v=y/h$. From (8) the boundary log norm before the quartic factor is at most
$$
 C''+\frac94 kV_\perp\,y^2/b^2+
        \frac1r\log\left|\mathbb E_{t,Q_{rk}}e^{-iy A_\pm}\right| .
$$
For $|v|\le L$ the second exponential in (5) is negligible, since $V_{Q_{rk}}y^2/b^2=O(L^3)$ while $V_{Q_{rk}}\asymp D^4$. The leading $9/4$ cancels and the result is at most $C'''+C'''v^2$, using $kV_\perp h^2/(Lb^2)=O(1)$. For $|v|>L$ the trivial bound by one gives $C''+O(Lv^2)$. Finally $-\Re(a w)^4\le -v^4+6M^2 v^2$ on both lines. The resulting log norms are bounded above by a constant independent of $D$.

Schatten interpolation gives $\|\mathcal T(\theta)\|_{q/k}\le e^{C_M}$. Explicitly set $s=q/k$ and $s'=s/(s-1)$. For a finite-rank dual test of Schatten $s'$ norm one, keep both singular vector systems fixed and replace each positive singular value $\sigma$ by
$$
              \sigma^{\,s'(1-(1-w)/2-w/(2m))}.
$$
At $\theta$ this is the original test. Its dual boundary norms are one by construction. Apply the scalar three-lines inequality to the trace pairing without conjugating the analytic test, then take the supremum over finite-rank tests. Restoring the two scalar factors and dividing by $kV_\perp\asymp D^4$ proves the claim.

Start with all four periods $2mk$ and use (1) and monotonicity for $|t-b|\le M_0\theta_0^{-4} h$. At each of four steps replace one period by its target $q$ and shrink the guaranteed interval by the factor $\theta_0$. The long endpoint is the preceding rectangle. The short endpoint uses only the central comparison (2). This proves (7).

## 4. Complex stability and the dyadic difference

For $|w|\le1$ the entire function
$$
       \Psi_Q(w)=Z_Q(b+hw)\exp[-V_Q F(b+hw)]
$$
is uniformly bounded. To see this set $t=b+h\Re w,\ y=h\Im w$. By (7), its log modulus is bounded above by
$$
 C+\tfrac94 V_Q y^2/b^2+
                 \log\left|\mathbb E_{t,Q}e^{-iy A_Q}\right|.
$$
Use (5) with constant sign, as in §3. Also $\Psi_Q(0)\ge e^{-C}$ by (2). Cauchy's estimate therefore gives a common $\rho>0$ on which $|\Psi_Q(w)/\Psi_Q(0)-1|\le1/2$. Taking the logarithm single-valued from the center proves (3).

For the [dyadic test (1)](WILSON_DYADIC_TEST.md) use its exact doublings $n_{j+1}=2n_j$, clocks $m_j=(j+1)^2$ and rectangles $Q_j=(m_jn_j,n_j,n_j,n_j)$. Put
$$
   d_j(t)=n_j^4\big(f_{Q_j}(t)-f_{Q_{j+1}}(t)\big).
$$
This is precisely $\Delta_j^{\rm raw}$ at $t=b$, with the price subtraction already canceled. Fix $j,p$ before taking the mesh limit, and choose the constants of §1 to cover both boxes. Then $g(u)=d_j(b+hu)$ is holomorphic and uniformly bounded on $|u|\le\rho$ since $F$ cancels. In particular $|d_j^{(r)}(b)|\le C_{j,p,r}h^{-r}$. For real $|u|\le\rho/2$,
$$
               |g'(u)|^2\le C_{j,p}\,g(u).                        \tag{9}
$$
Indeed $g\ge0$ there and on the larger real interval by length monotonicity. Bound $|g''|\le B$ on $[-3\rho/4,3\rho/4]$ by Cauchy and enlarge $B>0$ so $|g'|/B\le\rho/4$ on the smaller interval. Taylor's upper bound at $u-g'(u)/B$ proves (9). Thus $\sqrt{g}$ is uniformly Lipschitz, by first applying the derivative estimate to $\sqrt{g+\epsilon}$ and sending $\epsilon\downarrow0$.

Two pointwise consequences for $0<s\le \rho h/2$ are
$$
 \begin{aligned}
 \sqrt{d_j(b)}
     &\le \inf_{|x|\le s}\sqrt{d_j(b+x)}+C_{j,p}s/h,\\
 \left|d_j(b)-\frac{1}{2s}\int_{-s}^s d_j(b+x)\,dx\right|
     &\le C_{j,p}(s/h)^2.                                        \tag{10}
 \end{aligned}
$$
The second uses cancellation of the first derivative in the symmetric average. For example take $s=b^{1+1/116}/D^2$, a factor $b^{1/116}$ larger than the usual action central-limit width on fixed physical boxes. Then $s/h\to0$. The prescribed value, minimum and mean in (10) have identical ordered upper limits, first in resolution for each fixed $p,j$ and subsequently in $p$. The same applies to any bare offset of size $o(h)$, used consistently within each difference. Thus the threshold $\limsup_j j\Delta_j\le3/8$ can equivalently be tested on the indicated averages or minima. No exchange with a simultaneous growing $j$ or $p$ is justified.

## 5. The remaining constant term

Pressure derivatives and local analytic stability alone leave a specific ambiguity at the scale of (10). Let $\Phi(Q)$ be the log partition from the half-integer heat example of [Dyadic test §4](WILSON_DYADIC_TEST.md#4-a-gapless-control-with-exactly-the-same-rectangular-symmetry), evaluated at the tick lengths. Multiply the partition of every box by $e^{\Phi(Q)}$, independent of $t$. That example is symmetric with positive transfer power sums in every direction, so tensoring the real transfer spectra preserves length monotonicity. The bulk pressure is unchanged because $\Phi$ is constant under common rescaling. The short cube excess changes by a fixed constant in total log partition at fixed physical length, so (2) still holds with a changed $K$. On any compact set of positive physical lengths $\Phi$ is bounded, by its convergent integral or the transfer formula. Hence (3) also persists with enlarged constants, while the reference curvature, all positive-order pressure derivatives and normalized characteristic functions of the ordinary action are unchanged.

The added dyadic difference tends to $(15/16)h_{\rm heat}(1,1,1)>0$ as $j\to\infty$, by the explicit computation there. This modification changes the Wilson partition, including its normalization at zero bare coupling. It demonstrates a limitation of inference from the local analytic estimates and real pressure ordering alone. It gives no counterexample for the fixed Haar integral. Bounding the actual constant term still requires a comparison sensitive to the absolute finite-size normalization or some other independent control of the dyadic values. The mass-gap criterion remains open.

