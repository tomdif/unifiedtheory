# Using the gap in the real root set to extend the comparison

23 December 2026 AST · Conditional proof for review · [Complex secants](WILSON_SECTOR_SECANT.md) · [Application](WILSON_THIRD_GAP.md) · [Regularized determinant](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md)

## 1. Claim and normalization

Use the assumptions of §4 of the complex secant proof. Thus in normalized units $H$ is the convex, nonnegative, nonincreasing planar leading exponent. The interval $[-A,10T]$ is interior to the available real lengths. The gap is at least one on $[0,10T]$, $H(0)=\epsilon$, and $H\le e^{-T/4}$ on $[T,2T]$. We may take $\epsilon$ to be any sufficiently small fixed positive numerical constant at most $e^{-100}$. As before put
$$
                        M=1+H(-A)/A.
$$
The stronger transition estimate is
$$
 \boxed{\qquad A\le C_* M
       \quad\text{if}\quad A\ge A_*,\quad T\ge T_*(1+\log M).\qquad}  \tag{1}
$$
The constants are absolute once $\epsilon$ is fixed. We can use the relative real decay (5) of the secant proof with its original constants. Reducing the initial $\epsilon$ still satisfies every upper bound used there.

The new step is to apply a harmonic measure test in the **value plane** of every transformed root. On a real interval there is one value close to zero and all others are bounded away. For a complex length seen from that interval with sufficient harmonic measure, the test prevents any root from crossing an intermediate semicircle. This lets the top branch enter the part of the upper half-plane to the left of the starting length. It leads to a first power of the distance ratio in place of the second power in (9) of the secant proof.

## 2. A real maximum and two scales

Assume towards contradiction that $A>K M$ for a sufficiently large numerical $K$ to be chosen. Take $R$ a large fixed number. Put $b=128R$ and let $d$ maximize $x H(x)$ for $0\le x\le b$. Testing at $\epsilon/(2M)$ by convexity gives
$$
  d H(d)\ge\epsilon^2/(4M),\quad d\ge\epsilon/(4M),\qquad
       H(x)\le\epsilon\min(1,d/x)\quad(0<x\le b).                   \tag{2}
$$
For any fixed small $\rho_0>0$ we can arrange
$$
               d<R/10,\qquad R H(R)\le\rho_0 d H(d).              \tag{3}
$$
Indeed take $b\le T/8$. The relative bound gives $H(d)\le 2C e^{-cd/2}H(d)+e^{-T/8}$ since $H(d/2)\le2H(d)$. Also $H(d)\ge\epsilon^2/(4bM)$, so for large $T_*$ the additive error is at most half. This gives an absolute upper bound for $d$. Then $R H(R)\le 2C e^{-c R/2}dH(d)+R e^{-T/8}$. Fix $R$ large enough for both comparisons, and afterwards take $T_*$ large enough for the additive errors.

## 3. The signed root coordinate

Set $a=-A$, $u=\pi/[2(A+b)]$, $\zeta(z)=\cot(u(b-z))$, $\ell(z)=H(b)+m(b-z)$ with $m=(H(-A)-H(b))/(A+b)\in[0,M]$. For the clock $\tau>0$ in these units, write $\lambda$ for a reciprocal zero, including $\lambda=0$ as an auxiliary value. Define
$$
 \mu=e^{-\tau(\ell(z)+\rho)}\lambda,\qquad
 W(z,\lambda)= b\left[\frac{2u\zeta(z)}{\tau}\,
                           \frac{1-\mu}{1+\mu}-m\right],             \tag{4}
$$
where $\rho>0$ is small. By §1 of the secant proof, in the upper half of the strip $a<\Re z<b$ we have $|\mu|<1$ and **every** such $W$ has nonnegative imaginary part. For $\lambda=0$ this follows directly from $\Im\zeta>0$. On the bottom they are real. Here the clock is only auxiliary and may be taken arbitrarily small for each table.

For a real level $E(x)$ the limit as $\rho,\tau\downarrow0$ is
$$
 b\left[m(D(x)-1)+D(x)\frac{H(b)-E(x)}{b-x}\right],
       \qquad D(x)=u(b-x)\cot(u(b-x)).                              \tag{5}
$$
In fact the fraction in (4) is $\tanh(\tau(\ell+\rho-E)/2)$. The convergence is uniform on $0\le x\le24R$ for $E=H$ and for the comparison value $E=H-1$ at each fixed table. On this interval $1/2\le D\le1$ and $1-D\le C b^2/A^2$ when $K$ is large. The error $b m(1-D)$ is at most $C M b^3/A^2$. By taking $K$ sufficiently large in the assumption $A>K M$, and using the lower bound on $d$ in (2), we can make this error at most $\epsilon d/(100R)$. Take $\rho,\tau$ sufficiently small that their total error at both comparison values is at most the same quantity. The term with $\lambda=0$ then exceeds one on that interval. It follows by monotonicity in $E$ and the gap that on $0\le x\le24R$,
$$
  |W_{\rm top}(x)|\le 2H(x)+\epsilon d/(50R),\qquad
           W_{\rm other}(x)\ge 1/3.                                \tag{6}
$$
The latter bound includes arbitrarily low real levels. In particular it does not use a uniform expansion of $\tanh$ at those levels.

## 4. A uniform exclusion test

For a small $h>0$ define an even continuous function $\psi_h$ on the real line, with values in $[0,1]$. Take it zero on $|t|\le h$ and $|t|\ge1/3$, one on $2h\le |t|\le1/4$, and interpolate linearly on the remaining intervals. Let $P_h$ be its Poisson extension to the upper half-plane, with the indicated continuous real values. On the closed upper semicircle of radius $\sqrt h$,
$$
                  P_h(W)\ge 1-C_1\sqrt h .                          \tag{7}
$$
Indeed for small $h$ the contribution of $1-\psi_h$ from $[-2h,2h]$ is at most $C h/\sqrt h$, since its distance to $W$ is at least $\sqrt h/2$. The integral on $|t|\ge1/4$ is at most $C\Im W\le C\sqrt h$ by the inverse square bound. The real endpoints satisfy the same estimate.

The function $V_h(z)=\sup_\lambda P_h(W(z,\lambda))$ is bounded by one and subharmonic on the upper half-strip. For a finite multiset this follows by the harmonic maximum argument, with removability at exceptional points. A local holomorphic root with real transformed value at an interior point has constant real transformed value by the open mapping theorem, so continuity up to the boundary in (7) suffices. More explicitly, one can work off the discrete set of branch points of a local square-free factor and use bounded removability for the maximum. Small reciprocal roots contribute values tending uniformly on compact subsets to the included $\lambda=0$ value. As in the determinant argument, this gives continuity, and the sub-mean inequality follows locally from the finite maximum when it exceeds that value, or from the auxiliary value at equality. The same compact-root argument up to interior pieces of the real interval gives the real boundary values.

Suppose on a bottom interval $I$ all the transformed values have $|W|\le h$ or $|W|\ge1/3$. On $I$ we have $V_h=0$. At an upper point $z$ in any half-disc inside the strip with $I$ on its base,
$$
             V_h(z)\le 1-\omega(z,I),
$$
where $\omega$ is the harmonic measure in the half-disc. Consequently, if $\omega(z,I)>C_1\sqrt h$, **no transformed root has modulus $\sqrt h$**. The estimate uses the gap on the real axis and holds regardless of the number of roots.


## 5. Following the root on an upper half-disc

Take $S=8R$, $\Phi(w)=w+\sqrt{dw}$ on the upper half-disc $|w|<S$ with the principal square root. For $w=r e^{i\theta}$, $0<r<S$, $0\le\theta<\pi$, put
$$
  z=\Phi(w),\qquad \sigma=\max(r,\sqrt{dr}),\qquad
  I_r=[r/4,3\sigma],\qquad h_r=10\epsilon\min(1,d/r).
$$
Here $r$ is a radius in the auxiliary plane. We have $|z|\le2\sigma$, $I_r\subset[0,24R]$, and the half-disc of radius $8\sigma$ centered at zero lies in the strip if $K$ is large. On $I_r$, (2) and (6) give $|W_{\rm top}|\le h_r$ and all other values at least $1/3$.

There is a numerical $c_1>0$ with
$$
       \omega(z,I_r)\ge c_1\min(1,\sqrt{d/r})                       \tag{8}
$$
for $0<\theta<\pi$ in this half-disc. To see it, the Poisson kernel at a bottom point $t$, writing $Y=\Im z$ and $L=8\sigma$, is
$$
   \frac{Y}{\pi}\left(\frac1{|z-t|^2}
                    -\frac{L^2}{|L^2-t z|^2}\right).
$$
This is the upper half-plane kernel minus its reflected value at $L^2/\bar z$, so it vanishes on the circular boundary and has the required bottom data after integration. On $I_r$ the subtracted fraction relative to the first is at most $64\cdot25/(64-6)^2<1/2$. For $\theta\le\pi/3$, $\Re z\in[\sigma/2,2\sigma]$, so $I_r$ contains the interval of radius $\sigma/8$ about $\Re z$. Integration and $Y\le2\sigma$ give an absolute positive lower bound. Otherwise $Y\ge\sqrt{dr}/2$, and integration over $I_r$ gives at least $cY/\sigma$. These yield (8).

Choose $\epsilon$ sufficiently small that $C_1\sqrt{10\epsilon}<c_1$. This is independent of all later choices. Sections 3–4 show that no $W$ lies on the circle of radius $\sqrt{h_r}$ anywhere along that arc. At the positive real point of the arc there is exactly one value inside, counting multiplicity, the top. The auxiliary value $W(z,0)$ is uniformly outside since $u\zeta(z)$ has modulus bounded below by $c/b$ on $|z|\le16R$ and $\tau$ is sufficiently small. The roots near $\lambda=0$ are therefore excluded locally uniformly. The count of the remaining finite multiset is locally constant along the arc and stays one. The same argument with continuous $h_r$ in a neighborhood of each point gives a single simple root varying holomorphically on the upper half-disc. This argument uses the reciprocal zero multiset of a holomorphic determinant, with $D_{\tau,N}(0,z)=1$ in its original zero variable, so there are no reciprocal roots at infinity. The selected transform
$$
                 g_\tau(w)=W(\Phi(w),\lambda_{\rm selected})
$$
has nonnegative imaginary part and is real analytic across the open positive radius by simplicity there. We only need its real values in the limit of small $\rho,\tau$. There is no need to take a logarithm of a complex root on this enlarged domain.

## 6. Comparing two intervals

Map the upper half-disc to the upper half-plane by $J(v)=-v/S-S/v$. As in §2 of the secant proof, $f=g_\tau\circ J^{-1}$ has nonnegative, nondecreasing derivative on $(-\infty,-2)$, by the positive Herglotz measure supported on $[-2,\infty)$. In this case the power in the map is one. If $v_x$ is the positive inverse of $\Phi$ at $x$, then $x/4\le v_x\le x$ for $x\ge d$ and $v_{2R}-v_R\ge R/2$. Thus
$$
  J(v_R)-J(v_d)\le S/v_d\le32R/d,\qquad
  J(v_{2R})-J(v_R)\ge (R/2)(S/(2R)^2-1/S)\ge 1/2 .
$$
Compare the two secant slopes of $f$ on these consecutive intervals, then take $\rho,\tau\downarrow0$ in the real values. With $G$ from (1) of the secant proof, (5) gives
$$
            0\le G(R)-G(d)\le 64(R/d)[G(2R)-G(R)] .                 \tag{9}
$$
Indeed the limiting transformed values are $b(G(x)-m)$, so both the offset and common multiplier cancel.

As before $G(x)=mD(x)-D(x)(H(x)-H(b))/(b-x)$, $D$ is increasing on $[d,2R]$ and $1/2\le D\le1$ there. By (3) and $b=128R$,
$$
      G(R)-G(d)\ge c_2 H(d)/R,\qquad
      G(2R)-G(R)\le C_2[M R^2/A^2+H(R)/R].
$$
For example the lower bound before simplification is $(H(d)-H(R))/(256R)-H(R)/(127R)$, sufficient for $\rho_0\le1/10$. Substitution in (9) gives
$$
                   d H(d)\le C_3[M R^4/A^2+R H(R)].
$$
All constants on this line are independent of $\rho_0$ and $R$. Choose $\rho_0<\min(1/10,1/(2C_3))$ and absorb the last term by (3). Combining with (2) gives $A^2\le C_4 R^4 M^2/\epsilon^2$. This contradicts $A>K M$ for a sufficiently large numerical $K$ and proves (1).

In order, one fixes $\epsilon$ from (8), then $\rho_0$, then $R$ from relative decay, then the lower bound on $T/(1+\log M)$ and the contradiction constant $K$. Only the auxiliary $\rho,\tau$ are chosen after the table is given. The proof uses both the real gap and the integer-multiplicity analytic determinant. It is compatible with gapless rectangular examples that violate the real gap hypothesis.
