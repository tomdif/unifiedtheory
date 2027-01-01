# An explicit single-link influence and a uniform Wilson gap

[Window test](WILSON_RESPONSE_WINDOW.md) · [Initial comparison](WILSON_LOCAL_SUPPRESSION.md#5-suppression-on-the-initial-coupling-interval) · [Numerical checks](scripts/wilson_link_influence.py) · [Record](data/wilson_link_influence.json) · [Chordal improvement](WILSON_LINK_DIAMETER.md)

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson measure with coefficient $\beta\ge0$ multiplying the real quaternion part per plaquette. All spatial periods are at least five. The following small-coupling result uses no path calculations, continuum hypotheses or assumptions from the companion construction.

For $\alpha>0$ suppose
$$
 \boxed{\displaystyle
  \frac{4\beta}{3\pi}
  \left(12+2\cosh\alpha+4\cosh(\alpha/2)\right)\le1 .}           \tag{1}
$$
Then the all-sector transfer gap in lattice units is at least $\alpha$ on every such spatial triple. A positive choice exists for $\beta<\pi/24$. In particular $\alpha=0.02$ works throughout $0\le\beta\le0.130895$.

For even time $m$ and spatial side $2m$, let $M_i$ be the temporal plaquette sum at step $i$ plus half the two spatial sums at its ends. The bound on the [window observable](WILSON_RESPONSE_WINDOW.md#1-the-upper-bound-to-prove) is
$$
 0\le W_m=m\sqrt{\operatorname{Cov}(M_0,M_{m/2})}
            \le 192\,m^4 e^{-\alpha(m/4-1/2)} .                 \tag{2}
$$
At $\alpha=0.02$ and $m\ge10000$ this is less than $0.000375$. Thus this whole coupling interval contributes zero to all three positive-part tests. Section 4 makes a separate conditional comparison through $0.819$.

## 1. The sharp infinitesimal single-link coefficient

On $S^3$ let $\mu_h(dx)\propto e^{h\cdot x}d\sigma(x)$, with uniform probability $\sigma$. For any two real four-vectors
$$
 \boxed{\|\mu_h-\mu_{h'}\|_{\rm TV}
        \le\frac{2}{3\pi}|h-h'| .}                               \tag{3}
$$
Total variation here is the supremum over events. Differentiate along a unit direction $e$. The largest absolute event derivative equals $\mathbb E[(s-\mathbb E s)_+]$ for $s=e\cdot x$, by the sign of the centered density derivative. The maximum occurs at $h=0$.

**Removing the transverse tilt.** Write $h=ae+h_\perp$, $b=|h_\perp|$. Relative to $(2/\pi)\sqrt{1-s^2}\,ds$ on $[-1,1]$ the projected density is proportional to
$$
             e^{as} \frac{\sinh(b\sqrt{1-s^2})}{b\sqrt{1-s^2}} .
$$
This follows by integrating over the two-sphere at fixed $s$, whose normalized axial projection is uniform on $[-1,1]$. The expression takes its continuous value at zero. The function $L(z)=\log(\sinh\sqrt z/\sqrt z)$ is increasing and concave for $z\ge0$. Indeed for $D(z)=\sum_{j\ge0}z^j/(2j+1)!$, $L'=D'/D$ is a weighted mean of the decreasing ratios $1/[2(2j+3)]$ with weights proportional to $z^j/(2j+1)!$. Differentiating in $\log z$ gives the nonpositive covariance with $j$.

Choose the pure axial tilt with the same mean, possible since the mean increases continuously from $-1$ to $1$ with derivative equal to the variance. Relative to this new law the log density is concave in $s$, being affine plus $L(b^2(1-s^2))$. Its nonnegative set is an interval. Thus the difference of the densities has signs $-,+,-$ in that order, unless identical. A single sign change is excluded by equal masses and equal first moments. Integrating any convex function after subtracting the line through its values at the two changes of sign proves that its expectation under the original law is no larger. This applies to the centered positive part since both means agree.

**Pure axial tilt.** By reflection take nonnegative tilt $a$ and mean $z\ge0$. Write $p$ for the resulting density, extended by zero. For $0<t<1-z$, the logarithm of $p(z+t)/p(z-t)$ starts at zero and has derivative
$$
           2a-h(z+t)-h(z-t),\qquad h(s)=s/(1-s^2).
$$
This derivative is nonincreasing because $h'(s)=(1+s^2)/(1-s^2)^2$ increases with $|s|$. Consequently $p(z+t)-p(z-t)$ has at most one change of sign, from positive to negative, including the remainder of the support. Its integral with weight $t$ is zero by centering. Hence its unweighted integral is nonnegative and its integral with weight $t^2$ is nonpositive, by comparison at the crossing point. This also holds for the symmetric case.

It follows that $\mathbb P(s>z)\ge1/2$ and $\mathbb E[(s-z)^2{\bf1}_{s>z}]\le\operatorname{Var}(s)/2$. Differentiating the centered positive part in $a$ gives
$$
 \frac d{da}\mathbb E[(s-z)_+]
 =\mathbb E[(s-z)^2{\bf1}_{s>z}]-\operatorname{Var}(s)\mathbb P(s>z)\le0.
$$
At zero tilt its value is $(2/\pi)\int_0^1 s\sqrt{1-s^2}\,ds=2/(3\pi)$. This proves (3) by line integration. The hemisphere realizes that derivative at zero.

## 2. Comparison with exponential time weights

A link's conditional density is $\mu_h$, with $h$ a sum of six vectors of length $\beta$ from its incident plaquettes. Changing one other link changes each shared vector by at most $2\beta$. Thus the matrix of total-variation influences is dominated by $p=4\beta/(3\pi)$ per shared face, counting the other three links on each of six faces. Its row sums are $18p<1$ under (1) for $\alpha>0$.

Assign each link the time of its midpoint. The weighted row sums for exponent $\pm\alpha$ in time are as follows, after division by $p$.
* A spatial link has twelve neighbors in spatial faces at the same time, two at displacements $\pm1$, and four at displacements $\pm1/2$. Its factor is $12+2\cosh\alpha+4\cosh(\alpha/2)$.
* A temporal link has six opposite temporal neighbors at displacement zero and twelve spatial neighbors at displacements $\pm1/2$. Its factor is $6+12\cosh(\alpha/2)$.

The difference is $4(\cosh(\alpha/2)-1)^2$. Both weighted sums are thus at most one. The counts refer to oriented link variables, with each reversed occurrence read as the inverse of that variable.

Condition on the links supporting the step at the opposite time. Measure $t$ modulo $m$ from the center of that step. The following periodic function, written on $0\le t\le m$, is at least one on the conditioned links,
$$
           H(t)=e^{\alpha/2}(e^{-\alpha t}+e^{-\alpha(m-t)}).
$$
At free links the sum of neighbor values weighted by the influence matrix is at most $H(t)$. Indeed each exponential satisfies the desired comparison on the line. Folding a neighbor just outside $[0,m]$ back into this interval decreases the displayed two-exponential expression. At $t=-s$ with $0\le s\le1$ the difference from its folded value at $m-s$ is $2e^{\alpha/2}(1-e^{-\alpha m})\sinh(\alpha s)\ge0$, and the other end follows by reflection.

For two choices of the conditioned links, start the free links in their corresponding conditional equilibria. Update a uniformly random free link in both laws using a maximal coupling. By changing neighbors one at a time the new disagreement probability at that site is at most the weighted sum of the old disagreement probabilities. If there are $J$ free links, the maximum positive excess over $H$ in the unconditional disagreement probabilities after one random update is at most its old value times $1-(1-18p)/J<1$. This proves the comparison for expectations of bounded readings by letting the number of updates tend to infinity. No limiting coupling has to be selected.

At the step being tested the bound on each link is $2e^{-\alpha(m/2-1)}$. A plaquette has four links and range two. For spatial volume $V$ the sum $M_0$ has total absolute coefficient $6V$, so its conditional mean has oscillation at most $96V e^{-\alpha(m/2-1)}$. Since $|M_{m/2}|\le6V$, the covariance is bounded by $576V^2 e^{-\alpha(m/2-1)}$. Its nonnegativity follows from the [two-insertion formula](WILSON_LOCAL_SUPPRESSION.md#2-the-entropy-gradient-at-one-integer-clock). Taking $V=8m^3$ gives (2).

## 3. The whole transfer spectrum

Hold the spatial triple fixed. For any real bounded gauge-invariant function $F$ of one spatial cut in a time-$2s$ ring, condition on the opposite spatial cut and use the same comparison with time measured from that cut. At the tested cut the per-link disagreement is bounded by $2e^{\alpha/2}e^{-\alpha s}$. A union bound over its $3V$ links therefore gives
$$
        |\operatorname{Cov}_{2s}(F_0,F_s)|\le
               12V\|F\|_\infty^2 e^{\alpha/2}e^{-\alpha s}.
$$
Use the ordinary symmetric positive transfer in Perron units $P$, top unit eigenfunction $\phi>0$, and any real unit eigenfunction $\psi\perp\phi$ with eigenvalue $\lambda>0$. The continuous strictly positive kernel on a compact space makes $\phi$ bounded below and both eigenfunctions continuous. Gauge projection makes the positive-eigenvalue space invariant under local gauges. Take $F=\psi/\phi$. It is bounded for this fixed spatial volume. The centered insertion between $\phi$ and $\psi$ has matrix element one for every $s$, since subtracting a constant does not affect it. Expanding the two-cut covariance gives a sum of nonnegative squares weighted by $\lambda_i^s\lambda_j^s/\operatorname{Tr}P^{2s}$. The one indicated pair alone gives the lower bound $\lambda^s/\operatorname{Tr}P^{2s}$. Since the trace tends to one, taking $s$-th roots yields $\lambda\le e^{-\alpha}$. The prefactor may depend on the volume and the eigenfunction. Both are held fixed while taking these roots. The resulting rate is uniform and no restriction on electric sectors is imposed.

## 4. Conditional extension of the zero contribution

For $0\le\beta\le0.819$, **under the additional Gemini Route C assumptions** in [the comparison through 0.819](WILSON_SWARM_819.md#1-conditional-result), use [the initial suppression estimate](WILSON_LOCAL_SUPPRESSION.md#5-suppression-on-the-initial-coupling-interval) with $t=m/2-1$, $m\ge10000$. Since $t\ge m/3$,
$$
 \log z_t\le(64/15)(V/t^3)e^{-0.104 t}
             \le 921.6 e^{0.104}e^{-0.052m}<1,\qquad
 z_t-1\le2100e^{-0.052m}.
$$
That estimate gives $C_m\le 288V^2(z_t-1)$, hence $W_m\le8\sqrt{288\cdot2100}\,m^4e^{-0.026m}<10^{-93}$. This removes the entire interval from (1) of the [window test](WILSON_RESPONSE_WINDOW.md#1-the-upper-bound-to-prove) under those hypotheses. No extension to the increasing bare coefficients follows.

The [checks](scripts/wilson_link_influence.py) certify the scalar bounds and test the projected one-link formula numerically. The probability, transfer and large-time arguments above are analytic.

## 5. A trace bound and the signed low-energy signal

The same comparison bounds the entire trace while keeping the spatial volume as a prefactor. With $P$ the transfer in Perron units, $z_s=\operatorname{Tr}P^s$, for every integer $s\ge3$,
$$
              \boxed{\log z_s\le108\pi\beta V e^{-\alpha(s-1)}.} \tag{4}
$$
Here and below we use (1) of this note. The estimate is uniform in the spatial triple. We give a proof because a lower bound on the gap above the vacuum alone would leave open differences of energies between excited states.

In a ring of period $2s$ fix the complete spatial cuts $x,y$ at times $0,s$. Their joint density with respect to product Haar is proportional to $P^s(x,y)^2$ by symmetry and the transfer composition rule. Compare the conditional laws of all remaining links for $(x,y)$ and $(x',y)$, with $y$ held fixed. Use the comparison of §2 with time measured from cut zero, now using
$$
                  H(t)=e^{-\alpha t}+e^{-\alpha(2s-t)}.
$$
The pinned links on the second cut have disagreement zero, so the same argument applies. Every neighbor in a face meeting a link on cut $s$ is at time distance at least $s-1$ from the varying cut. Its disagreement is bounded by $2e^{-\alpha(s-1)}$.

Move one link on cut $y$ along a unit-speed great circle on $S^3$. The log derivative of the joint density is the conditional expectation of $\beta$ times the sum of the derivatives of the six incident real plaquettes. This follows by differentiation of a smooth positive integral on a compact space, with the Haar reference held fixed. Each derivative has magnitude at most one since multiplication by unit quaternions and inversion act isometrically. Its values coincide if all three other links agree. Hence the difference of these log derivatives between $x$ and $x'$ is at most
$$
          6\beta\cdot 2\cdot3\cdot2 e^{-\alpha(s-1)} .
$$
Pass from the squared transfer to the transfer by dividing by two. Move the $3V$ links of $y$ one at a time, each by length at most $\pi$. This proves
$$
 \operatorname{osc}_y\log\frac{P^s(x,y)}{P^s(x',y)}
          \le \Delta:=108\pi\beta V e^{-\alpha(s-1)} .
$$
The strictly positive kernel $Q(x,y)=P^s(x,y)/(\phi(x)\phi(y))$ has row and column means one against $\phi^2$ times Haar. For fixed $x,x'$ the ratio $Q(x,y)/Q(x',y)$ has the same log oscillation and mean one under the probability with density $Q(x',y)$ against that measure. It lies between $e^{-\Delta}$ and $e^\Delta$. Integrating the upper comparison in $x'$ gives $Q(x,y)\le e^\Delta$ everywhere. In particular integration on the diagonal proves (4). The diagonal trace formula follows directly by splitting the power into two positive integer powers and taking the Hilbert–Schmidt pairing.

For a spatial cube of side $L\ge10000$ and $0\le\beta\le0.130895$, set $\alpha=0.02$ and $g=0.0135$. For all integer $s\ge L/2$ the [scalar check](scripts/wilson_link_influence.py) gives
$$
           216\pi\beta e^\alpha L^3 e^{-(\alpha-g)s}\le1 .
$$
Indeed the maximum occurs at the lowest $L$ and $s=L/2$, since $3/L<(\alpha-g)/2$. Thus $\log z_s\le e^{-gs}/2$, so $z_s-1\le e^{-gs}$. By [the signed-band inequality](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period), for a real reading $|F|\le1$ in a slab of width $0\le2w<L$ of the ordinary four-cube,
$$
 \boxed{\displaystyle
 \nu_{F-\mathbb E_L F}((-\infty,0.0135))
                  \le4\exp[-0.0135(L-2w)].}                      \tag{5}
$$
The reading can cover the entire spatial cube. The bound concerns absolute spectral mass. It covers nonpositive energies and pairs of excited levels. It holds at fixed lattice coupling within the displayed interval and gives no estimate on a refining sequence with diverging coefficient.
