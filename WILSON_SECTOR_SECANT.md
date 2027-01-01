# A finite comparison for the derivative of an isolated vacuum level

23 December 2026 AST · Research proof for review · [Square application](WILSON_QUARTER_GAP.md) · [Real secant comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_secant.md) · [Determinant](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md) · [Vacuum tail](WILSON_VACUUM_TAIL.md)

## 1. Complex secants

Fix the two spectator periods of a real rectangular spectral table with the hypotheses of [the isolated-branch argument](WILSON_ISOLATED_BRANCH.md). Use the planar subtraction. An increasing affine change of the length coordinate and a positive rescaling of exponents are allowed. Write $H(x)$ for the real leading exponent in these units. We use nonnegativity, convexity and nonincrease of $H$. In this note $H(z)$, where defined, is a holomorphic continuation of the real top. The clock used in the regularized determinant may be arbitrarily short, as its series starts at a sufficiently large power.

Take two real lengths $a<b$ in the domain, after the above change of coordinate. Put
$$
  u=\frac{\pi}{2(b-a)},\quad \ell(z)=H(b)+m(b-z),\quad
  m=\frac{H(a)-H(b)}{b-a},\qquad
  G(z)=(\ell(z)-H(z))\,u\cot(u(b-z)).                                 \tag{1}
$$
**Sign lemma.** On any connected continuation region in $a<\Re z<b$ meeting a real interval of the top branch,
$$
         \Im G(z)\ge0\qquad(\Im z>0).                                \tag{2}
$$
This sign also holds on any portion reached by continuation of a real level, with $H(z)$ replaced in (1) by the continued exponent and the secant still taken from the real top. No assertion of a single branch on the entire strip is needed.

Here is a proof to specify the orientation and justify using an estimated branch. For each $\tau>0$ use reciprocal zeros $\lambda$ of (GBR1188) at clock $\tau$ in the new units. For real lengths they are the exponentials of $\tau$ times the levels. For complex lengths $|\lambda|\le\exp(\tau H(\Re z))$ by (GBR1191), hence at most $\exp(\tau\Re\ell(z))$. For $\rho>0$ use
$$
   \mu=e^{-\tau(\ell(z)+\rho)}\lambda,\qquad C_\mu=(1-\mu)/(1+\mu).
$$
The real part of $C_\mu$ is positive. The supremum over roots of $|\arg C_\mu|$, including zero in the supremum, is bounded subharmonic as in (GBR1192). On compact sets the small reciprocal roots contribute uniformly vanishing angles. The others form finite analytic multisets locally, with bounded removable exceptions for the maximum at branch points. On the real interval the supremum vanishes. On the two vertical sides its upper limit is at most $\pi/2$. The map
$$
               \zeta=\tan(u(z-a))=\cot(u(b-z))
$$
takes the upper half-strip to the first quadrant, the real interval to the positive ray and the sides to the positive imaginary ray. The maximum principle gives $|\arg C_\mu|\le\arg\zeta$. The corner points and infinity are harmless for bounded subharmonic functions, by mapping to a disc.

For a holomorphic continuation, $\lambda=\exp(\tau H(z))$ is indeed a reciprocal zero for **each** $\tau$, by the real identity and analytic continuation of the determinant. Thus $\zeta C_\mu$ has nonnegative imaginary part. Multiply by $2u/\tau$, pass to $\tau\downarrow0$ at each point and then to $\rho\downarrow0$. This proves (2). In particular the conclusion uses the complex comparison before differentiating at the real axis.

## 2. Derivative comparison on a quadrant

Let $g$ be holomorphic in $0<\arg w<\pi/2$, $|w|<S$ and across its open bottom interval, with real values there and $\Im g\ge0$ inside. Then
$$
 0\le g'(v),\qquad
 g'(v)\le
      \frac{(w/v)^3}{1-(w/S)^4}\,g'(w),\qquad 0<v\le w<S.           \tag{3}
$$
Indeed put $q=(v/S)^2$ in complex coordinates and use the map $J(v)=-q-1/q$ from the quarter disc onto the upper half-plane. The half-disc inside the unit circle has exactly one preimage for each value, since the two roots are reciprocal and $-q-1/q$ has positive imaginary part on the upper half of the unit disc. The bottom maps increasingly to $(-\infty,-2)$. Write $f=g\circ J^{-1}$. Its imaginary part is nonnegative. The half-plane Herglotz representation gives
$$
 f'(\xi)=\beta+\int_{[-2,\infty)}(t-\xi)^{-2}d\mu(t)
                          \quad(\xi<-2),\qquad \beta\ge0,\quad\mu\ge0 .
$$
For detail, the representation follows from the positive harmonic Poisson formula on the disc applied to $\Im f$ after the Cayley map. A mass at infinity gives $\beta\Im\xi$ and real analytic continuation with real values across $(-\infty,-2)$ removes the measure there by the Poisson boundary limit. The displayed derivative follows on this interval by the normal derivative and the Cauchy-Riemann equations. The derivative is nonnegative and nondecreasing. Now $J'(v)=2S^2 v^{-3}(1-(v/S)^4)$, which proves (3). This also covers a real constant.

## 3. A relative form of the vacuum tail

Use the hypotheses (1) in [the vacuum-tail proof](WILSON_VACUUM_TAIL.md) in units $g=1$ based at length zero. Write $T$ for the dimensionless range and $\epsilon=e^{-100}$. In particular the spectral gap is at least one up to $10T$ and $H\le e^{-T/4}$ on $[T,2T]$. The sector and real bounds established there give, for $0\le a\le T$,
$$
 \begin{gathered}
 H(x)\le C_0 e^{-c_0 x}\quad(0\le x\le T),\\
 H\ \text{holomorphic for}\quad
   |z-a|<4T,\quad \Re(z-a)>100\sqrt{H(a)}\,|z-a|,\qquad
                 \Re H(z)\le H(\Re z).                              \tag{4}
 \end{gathered}
$$
The last inequality follows directly from (GBR1191) on this continuation. If $H$ vanishes at an interior point then the top is identically zero there and throughout the interval by monotonicity and simplicity. Below suppose $H(0)>0$.

We will use the following stronger real comparison, with absolute $C,c>0$ and $T$ sufficiently large,
$$
        H(a+x)\le C e^{-c x} H(a)+e^{-T/8}
                 \qquad(0\le a,x\le T/8).                          \tag{5}
$$
To verify it, put $h=H(a)$. If $h< e^{-T/8}$ use monotonicity. Otherwise
$$
                 \Psi(z)=\frac{H(a+z)}{2h-H(a+z)}
$$
has modulus at most one wherever the continuation in (4) is available and $\Re z>0$. On real lengths with $a+z\in[T,2T]$ it has modulus at most $e^{-T/8}$. The following details ensure an opening angle sufficient to use the latter estimate with power proportional to $x/T$.

From the proof of (2) of the vacuum-tail note there is an absolute $A_0\ge1$ with
$H(v)\le e\epsilon e^{-v/A_0}$ for $0\le v\le T$. For $|z|<1.9T$, $\Re z>0$ and $a+\Re z/2\le T$, take the sector in (4) based at $a+\Re z/2$. It suffices that
$$
            \Re z>200\sqrt{e\epsilon}\,|z| e^{-\Re z/(4A_0)} .
$$
The sectors agree on overlaps by vertical projection. For $W=T/A_0$ and $T$ sufficiently large, take
$$
       z=A_0[w+0.01+8\log(1+0.001w)],\qquad
                 \Re w>0,\quad |w|<1.6W .
$$
The bounds on this map in §3 of that note give $|z|<1.7T$, hence $a+\Re z/2<T$, and the strict displayed inequality. The real slit $[1.2W,1.4W]$ maps to $a+z\in[T,2T]$. At real $0<w\le W$ its harmonic measure in the slit half-disc is at least $c_1 w/W$ by scaling and the boundary point lemma, as there. The two-constants bound on $\log|\Psi|$ yields $|\Psi(z)|\le\exp(-c_1 A_0 w/8)$. On the real axis $H(a+x)\le 2h|\Psi(x)|$, and $A_0 w\ge x/2$ at the real inverse for $A_0/2\le x\le T/8$. Monotonicity handles the bounded remaining interval. This proves (5).

## 4. A lower bound on the earlier pressure required for a transition

**Transition lemma.** Use (4)–(5) with $H(0)=\epsilon$. Suppose the table extends left to $-A$ in these units, an interior length in the original coordinates. No gap bound is imposed left of zero. Put
$$
                        M=1+H(-A)/A .
$$
For numerical $A_*,T_*,C_*$, if $A\ge A_*$ and $T\ge T_*[1+\log M]$, then
$$
                             A^2\le C_* M^3 .                        \tag{6}
$$
The constants are existence bounds. The proof does not give usable small numerical thresholds.

Choose a large **fixed** $R\ge1$ below, then take $A,T$ sufficiently large. Set $b=16R$, $a=-A$, and form (1). In this normalization $m\le M$. Convexity gives $H(x)\ge\epsilon-Mx$ for $x\ge0$. Let $d$ maximize $x^2 H(x)$ on $[0,16R]$. Then
$$
         d^2 H(d)\ge c_2/M^2,\qquad
         H(x)\le \epsilon \min(1,d^2/x^2)\quad(0<x\le16R),           \tag{7}
$$
with $c_2=\epsilon^3/8$ by evaluating at $x=\epsilon/(2M)$. By the absolute exponential bound in (4) one cannot directly localize the maximum uniformly when $M$ grows. Instead use (5) at $d/2$ with increment $d/2$. Since $H(d/2)\le4H(d)$,
$$
           H(d)\le4C e^{-cd/2}H(d)+e^{-T/8}.
$$
Here and below $16R\le T/8$. By (7), $H(d)\ge c_2/[(16R)^2 M^2]$. Taking $T_*$ sufficiently large makes the additive error at most $H(d)/2$. Thus $d\le D_0$ for an absolute $D_0$ independent of $R$. Fix $R>10D_0$. Applying (5) at $R/2$ now gives
$$
   R^2 H(R)\le 4 C e^{-c R/2}d^2H(d)+R^2 e^{-T/8}.
$$
Consequently, given any fixed small $\rho>0$, we can arrange
$$
                    R^2 H(R)\le\rho\,d^2 H(d)                       \tag{8}
$$
by fixing $R$ large enough and afterwards $T_*$ large enough. Constants in the comparisons below are independent of $\rho,R$.

### 4.1. A change of variable that preserves the power two

On the quarter disc $0<\arg w<\pi/2$, $|w|<8R$, use
$$
                       z=\Phi(w)=w+\sqrt{dw}
$$
with the principal square root. Its image lies in the upper half of $0<\Re z<16R$, $|z|<16R$. It belongs to the sectors in (4). Indeed at $x=\Re z$ use the base $x/2$. We need only $x>200\sqrt{H(x/2)}|z|$. For $|w|\le d$ one has $x/|z|\ge1/(2\sqrt2)$, since $x\ge\sqrt{d|w|/2}$. For $|w|\ge d$ one has $x^2\ge d|z|/4$ and $\sqrt{H(x/2)}\le2\sqrt\epsilon\,d/x$ by (7). These prove the claim since $\epsilon=e^{-100}$. Hence $g=G\circ\Phi$ has all properties required in (3). The deformation allows a full quarter disc even when $d$ is very small.

For $d\le x\le2R$ let $v_x$ be the positive inverse of $\Phi$. Then $x/4\le v_x\le x$ (evaluate at $x/4$ and $x$), and $v_{2R}-v_R\ge R/2$ by the bound $\Phi'\le2$ for $v\ge v_R\ge d/4$. Integrate (3) over $v_d\le v\le v_R$ and $v_R\le w\le v_{2R}$. Using $\int_{v_d}^{v_R} v^{-3}dv\le1/(2v_d^2)$ yields
$$
          0\le G(R)-G(d)\le C_3(R/d)^2 [G(2R)-G(R)].               \tag{9}
$$

### 4.2. The error in the affine part is quadratic

For real $d\le x\le2R$ put $D(x)=u(b-x)\cot(u(b-x))$. Then
$$
        G(x)=m D(x)-D(x)\frac{H(x)-H(b)}{b-x}.
$$
For $A$ sufficiently large relative to $R$, $1/2\le D\le1$, $D$ is nondecreasing, and $1-D\le C R^2/A^2$. These follow from the Taylor estimate for $v\cot v$ at zero and $\sin v\cos v\le v$. It follows from (8), using $H(b)\le H(R)$, that
$$
 \begin{aligned}
 G(R)-G(d)&\ge c_3 H(d)/R,\\
 G(2R)-G(R)&\le C_4[M R^2/A^2+H(R)/R].
 \end{aligned}
$$
In the first line the $m$ term has favorable sign. The positive term is at least $(H(d)-H(R))/(32R)$ and the loss is at most $H(R)/(15R)$. Thus for $\rho\le1/10$ we may use $c_3=1/50$. In the second line we discard the nonpositive term at $2R$ and bound the change of $D$.

Insert these inequalities into (9). They give
$$
        d^2 H(d)\le C_5[M R^5/A^2+R^2 H(R)] .
$$
First choose $\rho<\min(1/10,1/(2C_5))$ and then take $R,T_*,A_*$ as above. Absorb the second term by (8) and apply (7). This proves (6) with an absolute constant. The two uses of the spectral data were the sector of the isolated leading exponent to the right of the transition and the sign (2) on a strip reaching much farther left. A linear estimate of the affine part's error or a loss in the power in (9) would change (6).
