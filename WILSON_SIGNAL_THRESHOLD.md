# A sharp exponential upper bound for a spatial difference of Wilson correlations

[Momentum estimate](WILSON_MOMENTUM_UPPER.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Band proof](WILSON_BAND_UPPER.md) · [Checks](scripts/wilson_signal_threshold.py) · [Record](data/wilson_signal_threshold.json) · [Lean](UnifiedTheory/Audit/WilsonSignalThreshold.lean)

For a fixed observation, comparing the exponential rate to zero is a difficult infrared test. Moving the dominant momentum to a fixed nonzero value gives a different test with a **known exponential bound** and an explicit critical value. A gapless model attains this value in the limit. A strict improvement in the exponential rate is the open step.

## 1. A sum of ordinary Wilson correlations

Use the unmodified isotropic Wilson cube, its bare coefficient and the hypotheses of [the momentum estimate, §§1–4](WILSON_MOMENTUM_UPPER.md). Fix a physical step $h>0$. Let $U_h$ translate by $h$ along the first spatial axis. Use the same grid approximation to $h$ for time and space, including for its integer multiples. For a real $|F|\le1$ supported in a fixed spatial box and positive time interval, put $C_F(t,x)=\mathbb E[(\theta F)\tau_{(t,x)}F]$. With $A_n=2^{-n}(1-U_h)^nF$ use
$$
 S_n(F)=C_{A_n}(nh,0)
       =4^{-n}\sum_{j=-n}^n(-1)^j {2n\choose n+j} C_F(nh,jh).
                                                                  \tag{1}
$$
The absolute coefficients sum to one. The positions in (1) lie on a single spatial line, at a single temporal separation. Every $n$ is fixed through the mesh and volume limits. For $w$ bounding the original support size, write $s_n(w)=\limsup_P\limsup_D\sup_F S_n(F)$ in that order. Then
$$
 \boxed{\displaystyle
 0\le s_n(w)\le B^n,\qquad B=\tfrac12 e^{-\pi/2}
                         =0.103939788\ldots .}                    \tag{2}
$$
By the [explicit band estimate](WILSON_BAND_UPPER.md) on the same hypotheses, this improves to $s_n(w)\le C_{w,h}B^n/\sqrt n$.

To see (2), the binomial identity and the positive reflected spectrum give
$$
 S_n(F)=\int \big[e^{-h E}\sin^2(h p_1/2)\big]^n\,d\nu_F
                                                                  \tag{3}
$$
on the actual grid, where $p_1$ denotes the first momentum component. One can pass to a limiting measure separately at each fixed $n$ along any sequence approaching the supremum. Negative energies below $-\varepsilon$ cost at most $e^{-(P/2-nh)\varepsilon}$ in this integral by comparison at the available clock $P/2$. The positive tail above $V$ costs at most $e^{-nh V}$. In every bounded energy interval the momentum tail is tight by (1) of the momentum estimate. Thus the limit is a positive integral of the same multiplier, with mass at most one, supported where $E\ge\|\mathbf p\|_\infty$. This does not require assuming an infinite-volume field reconstruction.

Setting $x=h|p_1|$, the multiplier before the $n$th power is at most $f(x)=e^{-x}\sin^2(x/2)$. At $x>\pi$ the bound $e^{-\pi}<B$ suffices. On $0<x\le\pi$ the log derivative of $f$ is $\cot(x/2)-1$, with unique zero $\pi/2$. This proves (2).

For the polynomial prefactor, discard $hE\ge4$ and $x$ outside $[\pi/4,3\pi/4]$ at exponentially smaller cost by the same strict maximum. In the remaining compact region (2) of the band estimate gives bounded density of the spatial projection since $E\ge\pi/(4h)$. The other two momenta lie in $[-4/h,4/h]$. The second derivative of $\log f$ is at most $-1/2$ there, so
$$
         f(x)^n \le B^n\exp[-n(x-\pi/2)^2/4].
$$
Integration in $p_1$ proves the additional factor. It makes no change to the exponential rate.

## 2. What improvement would rule out the remaining signals?

In a reconstructed relativistic theory assume positive energy, invariance of the joint spectral support under proper orthochronous Lorentz transformations, and convergence of the required correlation pairs to the reconstructed ones for a dense span of bounded local readings. Allow each reading to have its own fixed sup norm and support. For a bounded limiting reading $F$ continue to write $S_n(F)$ for (3) on its reconstructed vector. Let $m_*$ be the infimum of the positive energy spectrum, with $m_*=0$ if it accumulates at zero. The purely static theory can be treated separately.

Set
$$
 R(a)=\max_{x\ge0}e^{-\sqrt{x^2+a^2}}\sin^2(x/2).
$$
Then for any such dense generating class of readings,
$$
 \boxed{\displaystyle
        \sup_F\lim_{n\to\infty}S_n(F)^{1/n}=R(hm_*) .}             \tag{4}
$$
Here the supremum is of the individual limiting rates. It does not require a convergence speed of the lattice approximations uniform in $n$. The left side is zero for the purely static theory.

Indeed for a finite positive spectral measure the $n$th root converges to the essential supremum of the multiplier, by bounding below on every strict upper level set of positive measure. By density the supremum of these rates is the maximum in the sense of supremum over the joint spectral support. Otherwise a nonzero spectral projection above the alleged supremum would annihilate the dense span. Static states have zero multiplier. On a positive-mass orbit, the smallest energy at the specified $p_1$ is achieved at the two other components zero. Lorentz invariance supplies that point and identifies the infimum of the orbit masses with $m_*$. A nonzero massless orbit supplies all nonzero positive null momenta. If only a sequence of masses tends to zero, continuity gives the same supremum by taking their limit. This proves (4). Linear combinations do not need their own independent tests.

The maximizer of $R(a)$ lies in $(0,\pi)$ by folding the sine periodically and choosing the smallest absolute representative. It solves $\cot(x/2)=x/\sqrt{x^2+a^2}$ uniquely. The function $R$ decreases strictly from $B$ to zero, since at every positive maximizing $x$ moving to a smaller $a$ increases the value. Thus **saturation of (2) in exponential rate is exactly what a gapless relativistic local spectrum requires**.

For example, suppose one could establish for some $\delta>0$ independent of the reading, along an unbounded sequence of orders for each reading,
$$
             S_n(F)\le C_F(B e^{-\delta})^n .
$$
Evaluation at $x=\pi/2$ gives a physical exclusion interval with
$$
 \boxed{\displaystyle m_*\ge h^{-1}\sqrt{\pi\delta+\delta^2}.}      \tag{5}
$$
The same implication holds for the upper mesh and volume limits for each support, with the same $\delta$ over supports. If a specified fixed patch already generates a dense span under the reconstruction assumptions, that patch suffices. A constant prefactor improvement or an extra inverse power of $n$ does not meet (5).

An equivalent single-step *quadratic form* test uses $C_F(0,0)$ for the norm squared in the limiting reflected Hilbert space. On a dense **linear** domain it would suffice to have
$$
 \tfrac12\big[C_F(h,0)-\Re C_F(h,h)\big]
              \le B e^{-\delta} C_F(0,0).                         \tag{6}
$$
Indeed this is the bound on the positive operator $e^{-hH}\sin^2(hP_1/2)$ in joint functional calculus. Use continuity to reach its operator norm. This test needs control relative to the reflected norm, even on combinations with very small norm. Estimate (2) after taking the local limit gives (6) with $\delta=0$ by the momentum support property. The prefactor estimate uses the sup norm and cannot be substituted for (6).

## 3. Why an exponential upper bound alone can be misleading

Use the gapless control at the end of [the momentum estimate](WILSON_MOMENTUM_UPPER.md), rescaled to a ball of radius greater than $\pi/(2h)$. Its support contains $(E,\mathbf p)=(\pi/(2h),\pi/(2h),0,0)$ and every neighborhood of that point has positive weight. Equation (3) therefore has limiting root exactly $B$, despite exponential suppression of the scores. For an isolated massive orbit with sufficiently broad momentum support the root is $R(hm)<B$. The [finite replay](scripts/wilson_signal_threshold.py) checks the stencil, the location of the maximum and the rate-to-mass conversion. It also integrates a gapless model to show the approach to the threshold. The missing input is a strict bound for the actual interacting Wilson measure.

## 4. A strict one-step upper bound with a measured norm ratio

There is a quantitative improvement on (6) for a fixed-size observation with enough reflected norm. It uses a spatial transfer of the *original* theory. In particular it gives a necessary cost for any sequence of local readings that would come close to the rate $B$.

Take $G=C_F(0,0)>0$ in the limiting pairing and let $U$ denote the limiting ordinary second moment $\mathbb E|F|^2$ (an upper limit suffices). Require convergence at zero gap and the identification of this norm and the spatial translates there with the limiting spectral representation. This is automatic if one uses a positive fixed time pad inside the definition of the reading and the corresponding fixed-pair convergence, since the pad controls the positive energy tail. Assume the limiting cone of §1. Choose an integer $L>w/h$ so the spatial translates at distance $2hL$ have disjoint projections, with strict slack. For every integer $n\ge1$ put
$$
        D_{L,n}=(L+n/2)^2+n/4 .
$$
Then the actual one-step correlation obeys
$$
 \boxed{\displaystyle
 S_1(F)\le B G\left(1-
       \frac{(1-2^{1-n}U/G)_+}{10D_{L,n}}\right).}                \tag{7}
$$
In particular $n=\lceil\log_2(4U/G)\rceil$ gives a relative deficit at least $1/(20D_{L,n})$. It suffices to take the smallest integer $n$ with $2^{n}\ge4U/G$. For fixed $w/h$ and a bounded ratio $U/G$ the deficit is uniform over all such readings.

**First estimate a spatial alternating sum.** At finite mesh and large $P$, set $g(x)=C_F(0,x)$. In lattice units use the rounded step throughout. The two blocks are disjoint in the spatial reading for $2hL\le x\le2h(L+n)$. We have
$$
 \left|2^{-n}\sum_{j=0}^n(-1)^j{n\choose j}g(2h(L+j))\right|
                    \le 2^{1-n}\mathbb E|F|^2.                  \tag{8}
$$
To see this, wrap a row of the same width around each spatial center, strictly enclosing the support, with the same endpoint convention. For example use width $2d$ for $w<d<hL$. In a basis of the positive spatial transfer the cross trace is a sum of products of entries of the two row operators times the two free powers. Both gap lengths are strictly positive. The sum of absolute values of these terms at any of the indicated separations is at most $\mathbb E|F|^2$. Indeed Cauchy–Schwarz gives the geometric mean of the corresponding two self-reflected traces. In each, replace the other row by the spatially reflected copy, which interchanges its two matrix indices and conjugates. Each is an ordinary Wilson expectation bounded by its ordinary second moment by Cauchy–Schwarz on the fields. The time reflection in the first row does not change that moment.

Split the spectral sum according to the sign of the spatial energy difference. On decreasing terms the absolute $n$th forward difference costs at most the first absolute value, since the factor is $(1-e^{-2h|E_x|})^n\le1$. On increasing terms use the last absolute value by reversing the order. Divide by $2^n$ and take the given limits. This proves (8) without any assumption of a spatial gap. In fact one can replace the two copies of the second moment by the respective geometric means of the self-reflected traces at the two endpoint separations.

**Now read the same sum in time.** Write $x=h|p_1|$, $s=e^{-hE}\sin^2(x/2)$ and let $\rho=\nu_F/G$ be the probability spectral measure. Pointwise on the cone,
$$
                \cos^2 x \le 5(1-s/B).
$$
For $0\le x\le\pi$, put $y=x-\pi/2$. The log curvature estimate in §1 gives $s/B\le e^{-y^2/4}$. Thus $1-s/B\ge y^2/(4+y^2)$ and $\cos^2 x\le\min(1,y^2)$. For $x>\pi$, $s/B\le2e^{-\pi/2}<1/2$. Put $\epsilon=1-S_1(F)/(BG)$. Integration yields $\mathbb E_\rho\cos^2 x\le5\epsilon$.

For $Z=-e^{2ihp_1}$ we have $|1-Z|=2|\cos x|$ and $1-\Re Z^l=|1-Z^l|^2/2\le2l^2\cos^2 x$. Multiply the sum in (8) by $(-1)^L/G$ and take its real part. Its time expansion is $\mathbb E_\rho\mathbb E_J\Re Z^{L+J}$, where $J$ has the binomial law with parameters $n,1/2$. It is at least $1-10 D_{L,n}\epsilon$ since $\mathbb E(L+J)^2=D_{L,n}$. Combining with (8) proves (7).

**Scope.** In particular any sequence at fixed $h,w$ with $\epsilon\to0$ must have $\log(U/G)\ge c/\sqrt\epsilon-O_{w,h}(1)$. This is stronger than just excluding an exact maximizing local vector. The estimate still allows the norm ratio to diverge. For example the gapless dispersion in §3 admits increasingly narrow momentum packets. The power estimate for [arbitrary sparse link observations](WILSON_SPECTRAL_UPPER.md) is relative to ordinary variance. It supplies no upper bound on $U/G$ for a dense family of prepared states.

For a finite-dimensional span of fixed readings with positive definite reflected Gram matrix, the largest generalized eigenvalue of the ordinary Gram matrix relative to the reflected one bounds $U/G$ on the whole span. Equation (7) then holds there with one deficit. A strict estimate on every finite span is consistent with the deficit going to zero as the spans grow. The same issue occurs if the support widths grow. A proof of a **common** deficit for the interacting theory would be needed for (5).

### 4.1. An explicit result for a single cut

For a uniformly bounded real observation of **spatial links at time zero** the ordinary time reflection fixes all its arguments. In this case one can take $G=U$ and $n=2$. In particular for $w<h$, $L=1$ and $D_{1,2}=9/2$. With the one-reference and diagonal inputs of §1,
$$
 \boxed{\displaystyle
 \limsup_P\limsup_D\sup_{|F|\le1}
       \left(S_1(F)-\frac{89}{90}B\,\mathbb E|F|^2\right)\le0.}   \tag{9}
$$
For general fixed $w$ the same statement holds with $89/90$ replaced by $1-1/(20D_{L,2})$. This is a deficit on quadratic forms for a fixed spatial region. It does not replace the spatial support by a periodic box containing every point.

Here are details about the zero-gap limit in (9). For a gauge-invariant spatial reading the ordinary insertion is multiplication on the gauge-invariant cut Hilbert space. At zero separation expand the product using a full intermediate basis. Terms invisible at strictly positive time may be retained at energy $+\infty$, with zero heat multiplier. For a gauge-dependent reading one can use the full cut Hilbert space before the gauge projection, including the null space of the transfer. The outer state is summed with its thermal weight, so it has strictly positive transfer eigenvalue. The intermediate eigenvectors may be chosen to diagonalize the finite spatial translation group, also on the null space. This gives a positive joint measure at zero separation of **total mass exactly $U$**. Equivalently one can first take the conditional gauge average at the cut, since for positive time gaps the gauges on the two cuts can be averaged independently, and its second moment is no larger.

For these marks the proof of the momentum estimate applies at positive separation without any pad. The estimates on the two diagonal rows use only the enclosing box. The potential loss of high energies in a zero-time limit does not require any extra tightness hypothesis. At finite cutoff consider
$$
        \cos^2(h_Dp_1)-5(1-e^{-h_DE}\sin^2(h_Dp_1/2)/B)
$$
in the actual zero-gap measure. For sufficiently large positive $E$, including $+\infty$, this is nonpositive. On $E<-\varepsilon$ its positive part has vanishing integral by comparison at half period. On the remaining compact energy interval the part away from the cone has vanishing weight using (1) of the momentum estimate, including the tail of large momenta. Within a shrinking neighborhood of the cone the positive part goes to zero by uniform continuity. More explicitly one may first allow $E\ge-\varepsilon$ and $\|\mathbf p\|_\infty\le E+2\varepsilon$, cover the remaining bounded-energy region by finitely many strict tests in (1), then let $\varepsilon$ decrease. Thus
$$
       \int\cos^2(h_Dp_1)\,d\nu_F\le5(U-S_1(F)/B)+o(1)
$$
in the ordered upper-bound sense. Apply the proof of (8) with the time reading on this cut and use the binomial estimate **before dividing by $U$**. This yields (9) even for varying readings. It is a relative bound in the limit when the ordinary second moment stays bounded below.

### 4.2. Why the deficit is still local

The gapless measure in §3 tests the integrated spectral inequalities. It need not be the cut measure of an arbitrarily small patch. A separate consistency check is that (9) weakens as $w/h$ grows. A large spatial region can select a very narrow packet around $|p_1|=\pi/(2h)$. For a fixed small region, the span of all single-cut readings need not be dense in the reconstructed Hilbert space. Density of the *union* over regions gives no uniform constant in (9). For readings in a whole time interval the ratio in (7) plays a similar role. These distinctions prevent inferring a mass from $89/90$.

## 5. Weight near the maximum

One can bound the fraction actually close to the maximum, including for readings on a whole time interval. Use the parameters $a,\tau,b,M,C,U$ in the [band bound](WILSON_BAND_UPPER.md). For $0<\lambda\le1/8$ put
$$
 Q_\lambda=\{e^{-hE}\sin^2(hp_1/2)\ge B e^{-\lambda}\},
 \qquad D=\frac{M C U(a/h)^3}{W_b(\pi\tau/(4h))}.
$$
Then
$$
 \nu_F(Q_\lambda)\le32(\pi+1)^2D\sqrt\lambda .
$$
If the stronger relativistic support $E\ge|\mathbf p|_2$ is available, this improves to
$$
 \nu_F(Q_\lambda)\le8\pi(2\pi+1)D\lambda^{3/2}.
$$
Indeed the log curvature bound implies $|x-\pi/2|\le2\sqrt\lambda$ for $x=h|p_1|$ in this set, with $x>\pi$ already excluded. Also $0\le hE-x\le\lambda$. Hence $x\ge\pi/4$, the weight $W_b(\tau E)$ is bounded below by the denominator in $D$, and the total allowed length in $hp_1$ is at most $8\sqrt\lambda$. The remaining two scaled momenta are in a square of side $2(\pi+1)$, or, in the relativistic case, a disk of squared radius at most $(2\pi+1)\lambda$. Apply (2) of the band bound.

In particular, integrating $n e^{-n\lambda}\nu_F(Q_\lambda)$ from zero to infinity gives $S_n/B^n$. The portion above $1/8$ costs at most $U e^{-n/8}$. In the relativistic case this proves $S_n=O_{a,h}(U B^n n^{-3/2})$. The power is attained by the control in §3 for $h=1$ and a ball of radius two with the measure normalized to mass one. Integrating first in the radius gives
$$
 \frac{S_n}{B^n}=\frac1{2n}\int_0^2
           (f(x)/B)^n [1-e^{-n(2-x)}]\,dx
       \sim \frac{\sqrt{2\pi}}{2n^{3/2}}.
$$
For the last step rescale $x-\pi/2$ by $\sqrt n$, use $(\log f)''(\pi/2)=-1$ and dominate by the Gaussian in §1. Thus even this stronger upper bound permits saturation in exponential rate.
