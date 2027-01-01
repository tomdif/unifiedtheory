# Subtracting the distinguishability of two Wilson periods

Research note · [Finite slab records](WILSON_INCREMENT_DYNAMICS.md) · [Reflected spectral test](WILSON_REFLECTED_INCREMENT.md) · [Companion endpoint bound D24](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/endpoints.md)

**Upper estimate for review.** Consider a strip of physical length $q$ in the Wilson cube of side $P$. Read the same strip with time period shortened to $2q$, keeping the three spatial sides and all couplings fixed. The usual upper bound for shared information is the log thermal trace at $2q$. One can subtract the entire relative entropy between the two strip laws. Up to a vanishing error per physical volume, this gives **equality**. Moreover two finite records just inside the strip recover this subtraction in the mesh limit. A single event of positive limiting probability on the long ring can suffice for an upper bound using a restricted Wilson integral on the short ring.

The short-period trace may count many states which the long-ring observations almost never encounter. The example in §6 has inverse-clock log trace per volume and exponentially decaying shared information. The estimate identifies a missing Wilson calculation. It does not establish that the subtraction is large enough in four-dimensional Yang–Mills theory.

## 1. A finite comparison for one strip

Let $K$ be the ordinary positive symmetric Wilson transfer in Perron units on the spatial cube of $s^3$ sites. Integrate all temporal links as usual. Write $K_j=K^j$, $D_j(x)=K_j(x,x)$, $Z_j=\operatorname{Tr}K_j$, $Y(j)=\log Z_j$. Use Haar probability as reference. In the periodic law of length $s$, take $0<2r<s$ and read the strip from tick zero through tick $r$, including its complete end cuts $X,Y_0$. Write $\mu$ for this strip law and $\nu$ for the same strip under time period $2r$. Separate private channels of the strip can be included in both. Both laws use the same bridge conditional on their endpoints.

At $z=(x,y)$ the endpoint densities, their likelihood ratio, and the information density under $\mu$ are
$$
 \mu(z)=\frac{K_r(x,y)K_{s-r}(x,y)}{Z_s},\qquad
 \nu(z)=\frac{K_r(x,y)^2}{Z_{2r}},\qquad
 \ell(z)=\frac{Z_{2r}}{Z_s}\frac{K_{s-r}(x,y)}{K_r(x,y)},
 \qquad i_r(z)=\log\frac{Z_s K_r(x,y)K_{s-r}(x,y)}{D_s(x)D_s(y)} .
$$
The ratio $\ell$ applies also to the whole strip. Write $I_r=\mathbb E_\mu i_r$, $D_r^{\rm KL}=D_{\rm KL}(\mu\|\nu)$ and $H_j=\mathbb E_s\log K_j(X_0,X_j)$ on the long ring. Direct multiplication gives
$$
 \begin{aligned}
 i_r+\log\ell
   &=Y(2r)+B_r,\qquad
 B_r=\log\frac{K_{s-r}(x,y)^2}{D_s(x)D_s(y)},\\
 I_r+D_r^{\rm KL}
   &=Y(2r)+2(H_{s-r}-H_s),\\
 0\le H_{s-r}-H_s&\le \Delta_r:=Y(s-r)-Y(s),\qquad
 \mathbb E_\mu|B_r|\le4\Delta_r .
 \end{aligned}                                                     \tag{1}
$$
The lower bound on $H_{s-r}-H_s$ is the [Perron transition comparison](WILSON_THERMAL_BOUND.md#6-consequence-for-the-weak-coupling-test). Indeed compare the long-ring conditional law of $X_r$ given $X_0$ with the $r$-step transition $K_r(x,y)\psi(y)/\psi(x)$ for the positive Perron function $\psi$. The averaged divergence is exactly $H_{s-r}-H_s$. For the upper bound, positivity of the transfer gives $K_{s-r}(x,y)^2\le D_{s-r}(x)D_{s-r}(y)$, and $D_{s-r}\ge D_s$ by the spectral expansion. Jensen against the common marginal $D_s/Z_s$ bounds $\mathbb E(B_r)_+$ by $2\Delta_r$. Its mean is nonnegative, proving the last assertion.

In particular every statistic $T$ measured by the same strip channel in the two experiments gives the finite upper bound
$$
 \boxed{\displaystyle
 I_r\le Y(2r)+2\Delta_r-
       D_{\rm KL}(\mu_T\|\nu_T).}                                 \tag{2}
$$
When the long period tends to infinity at fixed spatial regulator, the limit is the stationary chain $\psi(x)K_r(x,y)\psi(y)$. In that case the correction $B_r$ is zero in the limit. For the actual Wilson cubes we keep the long period finite and take the mesh first.

There is a direct probability interpretation of the subtraction in (1). Draw the long-ring endpoints and two independent length-$r$ bridges given them. Use the reflected second bridge to close a period of length $2r$. The resulting law has divergence $D_r^{\rm KL}$ from the ordinary $2r$ Wilson ring by the common conditional bridges. This sharpens D24 by retaining the divergence discarded in D23.

## 2. Recovering the subtraction with finite records

Use $s=PD\in4\mathbb N$, $r=qD$ for fixed physical integers $P,q$, $P>4q$. Take the mesh $D\to\infty$ first. Assume $b/\log D\to11/(3\pi^2)$ and that $Y(j)$ stays bounded at some clock with physical length strictly below $2q$, at the fixed spatial size $P$, as follows from the reference bound for sufficiently large $q$. The bound here may depend on $P,q$. No uniform estimate on a growing spatial family is needed for this step.

Use [the finite Wilson records of §§1–6](WILSON_INCREMENT_DYNAMICS.md) with slab half-width $L=8\lceil K_0\log s\rceil$ ticks, $K_0$ a sufficiently large fixed constant. These read adjoint cells of radius $2^{-20}b^{-1/2}$ and three corrected winding bits. The version encoded after a tree gauge has at most $\exp(C s^3 L)$ values. Use two independent private channels, centered at $h=L+1$ and $r-h$. Thus the records $R=(R_1,R_2)$ are strictly inside the strip. In both experiments use the same partition, gauge prescription, coding probabilities and cutoff, determined by $s,b,L$. We claim
$$
 \boxed{\displaystyle
 \lim_{D\to\infty} \mathbb E_\mu
         \left|\log\ell-\log\frac{d\mu_R}{d\nu_R}(R)\right|=0.}   \tag{3}
$$
In particular (2) at these records differs from $I_r$ by at most $2\Delta_r+o_D(1)$. The proof also needs a comparison of the two ring laws, supplied by their second moment below.

### Move both end cuts inwards

Let $Z=(X_0,X_r)$, $W=(X_h,X_{r-h})$ and $T=K_h\otimes K_h$ on the space of cut pairs. Here $T$ is a nonnegative kernel and a positive self-adjoint contraction. Write $u=K_r$, $v=K_{s-r}$, $w=K_{r-2h}$ as vectors in the two-variable $L^2$ space. Integration over both endpoints gives $Tw=u$, $Tu=K_{r+2h}$ and $Tv=K_{s-r+2h}$. The joint law of $Z,W$ under $\nu$ has density
$$
                  Z_{2r}^{-1}u(z)T(z,w_0)w(w_0)
$$
at $z,w_0$. Under $\mu$ replace $u$ by $v$ and $Z_{2r}$ by $Z_s$. Hence with $c=Z_{2r}/Z_s$,
$$
 \ell=c\,v(Z)/u(Z),\qquad
 \ell_W=\mathbb E_\nu[\ell\mid W]=c\,(Tv)(W)/(Tu)(W).
$$

All these vectors have bounded $L^2$ norms at fixed $P,q$. For either $f=u,v$,
$$
 \langle f,(1-T)f\rangle=O_{P,q}(h/D),\qquad
 \|f-Tf\|_2+\|w-Tu\|_2=O_{P,q}(\sqrt{h/D}).
$$
Indeed for $f=K_j$ the form is $Z_{2j}-Z_{2j+2h}$, and the squared norm of a difference of kernel powers is at most the difference of their squared norms in clock order, by the nonnegative spectrum in $[0,1]$. The trace differences are bounded using slack to the earlier clock and $1-e^{-x}\le x$, then $\sup_{x\ge0}x e^{-c_0 x}<\infty$ for fixed $c_0>0$.

Here is an estimate avoiding lower bounds on $u$ or $Tu$. Directly
$$
 Z_s\,\mathbb E_\nu|\ell-\ell_W|
   =\iint T(z,w_0)\left|v(z)-u(z)\frac{Tv(w_0)}{Tu(w_0)}\right|
                          w(w_0)\,dz\,dw_0 .
$$
Replacing the last $w$ by $Tu$ costs at most $2\langle Tv,|w-Tu|\rangle$ by positivity and symmetry. Then replacing $Tu,Tv$ by $u,v$ in the resulting determinant costs at most $\|v\|_2\|Tu-u\|_2+\|u\|_2\|Tv-v\|_2$. For the remaining integral set $F=(u,v)$, $a=|F|$. Use
$$
 |\det(F(z),F(w_0))|^2\le
     2a(z)a(w_0)[a(z)a(w_0)-F(z)\cdot F(w_0)] .
$$
Cauchy–Schwarz against the nonnegative kernel $T$ bounds the integral of the absolute determinant by
$$
 \sqrt{2\|a\|_2^2}\,
   \sqrt{\langle u,(1-T)u\rangle+\langle v,(1-T)v\rangle}.
$$
This uses $\langle a,Ta\rangle\le\|a\|_2^2$. We have proved
$$
                 \mathbb E_\nu |\ell-\ell_W|
                          =O_{P,q}(\sqrt{h/D}).                   \tag{4}
$$

### From the inward cuts to the records

The screening estimate (1) of the [finite record argument](WILSON_INCREMENT_DYNAMICS.md#1-finite-torus-estimate) applies on the $s^3\times2r$ torus of $\nu$. The cell reflection estimate uses even periods, and for the compressed version the kinetic bound (10) there uses $2r$ temporal layers, giving the same per-cell bound since $2r\ge\log(2+b)$ eventually. All slab geometry fits for large $D$. Write $e_D=o(1)$ for the one-record error. In particular
$$
            I_\nu(W;Z\mid R)\le 2e_D .                            \tag{5}
$$
Indeed each summand in the chain rule is bounded by the information between its middle cut and the whole exterior given its own record, by adjoining the other record and earlier cut to that exterior. The two original endpoints are exterior to both slabs.

Set $\ell_R=\mathbb E_\nu[\ell\mid R]=d\mu_R/d\nu_R$. There is an exact second-moment budget
$$
     \mathbb E_\nu\ell^2=Z_{2r} Z_{2s-2r}/Z_s^2=:M_{P,D,q}=O_{P,q}(1),
$$
by canceling $K_r^2$ in the denominators. For any bound $A>0$, truncate $\ell$ at $A$. By (5) and conditional Pinsker applied to the truncated function of $Z$,
$$
 \mathbb E_\nu\left|\mathbb E_\nu[\ell\mid W,R]-\ell_R\right|
           \le 2M_{P,D,q}/A+A\sqrt{e_D}.
$$
Here the test lies in $[0,A]$ and each removed tail has expectation at most $M_{P,D,q}/A$. By (4) the distance in $L^1(\nu)$ from $\ell$ to its conditional expectation given $W,R$ is at most $2\mathbb E_\nu|\ell-\ell_W|$. First send $D$ then $A$ to infinity.

Thus $\ell-\ell_R\to0$ in $L^1(\nu)$ with both second moments bounded. Since $x\log x$ is continuous at zero with value zero and grows strictly slower than $x^2$ at infinity, truncation gives
$$
 d=\mathbb E_\nu[\ell\log\ell-\ell_R\log\ell_R]\longrightarrow0.
$$
Equivalently $d$ is the relative entropy of $\mu$ against $\ell_R\,d\nu$ on the strip with its private channels. The negative part of its log ratio has expectation under $\mu$ at most $\sqrt{d/2}$ by total variation and Pinsker. This proves (3).

## 3. Upper bound for the actual one-step increments

At a physical clock $a$ write $r=aD$ and let $a\le q$ be integers with $(q+1)D<s$ and $3r\le s$. Use
$$
 J(v,u)=I_s(X_0;X_v\mid X_{v+u}),\qquad
 \mathcal F_a=Y(2r)-\frac{2r}{s}Y(s)
   =\log\frac{Z^{\rm raw}(2r,s,s,s)}
                   {Z^{\rm raw}(s,s,s,s)^{2r/s}} .
$$
These are **ordinary** partition functions with the same coefficient and Haar normalization. Perron factors cancel. For any statistic $T$ of the length-$r$ strip,
$$
 \boxed{\begin{aligned}
 (q-a+1)J(qD,D)&\le\sum_{j=a}^q J(jD,D)\\
 &\le\frac{s-r}{s-2r}\,\mathcal F_a
              -D_{\rm KL}(\mu_T\|\nu_T).
 \end{aligned}}                                                     \tag{6}
$$
Indeed [D251–252](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#1-exact-formulas-on-the-actual-ring) give monotonicity and the exact sum
$$
 H_r-H_{(q+1)D}-(q-a+1)(H_{s-D}-H_s)\le H_r-H_s.
$$
Here $H_j\ge H_s$ by the Perron transition comparison of §1 applied at the complementary lag. Directly from the two densities in §1,
$$
 H_r-H_s=Y(2r)-Y(s)+(H_{s-r}-H_s)-D_r^{\rm KL}.
$$
By convexity of $Y$, $\Delta_r\le r[Y(2r)-Y(s)]/(s-2r)$. Use $Y(s)\ge0$ and data processing to obtain (6). A finite detector therefore improves the upper bound by a specified nonnegative amount without a hypothesis on a coupling derivative or a transfer gap.

For the ordered limits $D\to\infty$ then $P\to\infty$, assume the one-reference pressure and rectangular bounds on the same coefficients as in [the pressure comparison](WILSON_PRESSURE_DYNAMICS.md). In particular $Y(2r)/P^3$ stays bounded for each sufficiently large fixed $a$ and has limit $2a\,p_1(2a)$ on that extraction. Thus $\Delta_r/P^3$ and $[Y(2r)-\mathcal F_a]/P^3$ vanish. Write $j(q)=\limsup_P\limsup_D J(qD,D)/P^3$. Then
$$
  j(q)\le \inf_{a\le q}
    \frac{1}{q-a+1}\limsup_P\limsup_D
         \frac{\mathcal F_a-D_{\rm KL}(\mu_T\|\nu_T)}{P^3},          \tag{7}
$$
where $a$ ranges above the reference threshold. The statistic can be chosen separately for each geometry. Taking $a$ near $q/2$ and dropping the subtraction recovers $O(q^{-2})$ under $p_1(t)=O(t^{-2})$. For the two full finite records of §2 the quantity inside the ordered limits agrees with $I_r/P^3$ up to vanishing error by (1) and (3).

An exact version for $j(q)$ itself uses two separate comparisons, at $a=q$ and $a=q+1$. Write
$$
     B_a=\mathcal F_a-D_{\rm KL}(\mu_{R(a)}\|\nu_{R(a)})
$$
for the records of §2. Then on the stated extraction
$$
     j(q)=\limsup_P\limsup_D\frac{B_q-B_{q+1}}{P^3}.
$$
In fact $J(v,u)=I_v-I_{v+u}+J(s-v-u,u)$ by the chain rule and reflection of the clock. For $v=qD$, $u=D$ or $qD$, the last term divided by $P^3$ vanishes. For example with $m=s/4$ it is at most $u J(m,1)/P^3$ by monotonicity and [D259](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#4-a-one-tick-version-and-the-bound-currently-available). Equation (4) of the [one-tick bound](WILSON_THERMAL_BOUND.md#6-consequence-for-the-weak-coupling-test) bounds $J(m,1)$ by $[Y(\lfloor m/2\rfloor)-Y(s)]/(m-\lfloor m/2\rfloor)$. Use $\lfloor m/2\rfloor\ge 2v$ eventually at each fixed $q$. The two terms $B_q,B_{q+1}$ must be differenced before taking the upper limits.

## 4. One restricted partition or a signed insertion

At $a=q$, take a strip observable $A$ with $|A|\le1$. It may be signed, complex, or use independent randomness. Put
$$
     g(x,y)=\mathbb E[A\mid X_0=x,X_r=y],\qquad
     M_A(x,y)=K_r(x,y)g(x,y),\qquad
     \Xi_0(A)=Z_s^{-2r/s}\operatorname{Tr}(M_A M_A^*).
$$
The same formula can be used with the raw transfer in both places. The trace is a **single period-$2r$ Wilson integral** with $A$ in one half and its reflected conjugate in the other, taking independent private draws. In particular
$$
     \Xi_0(A)=e^{\mathcal F_q}\mathbb E_\nu|g|^2
                 \le e^{\mathcal F_q}\mathbb E_\nu|A|^2 .
$$
Thus if $A$ is an event of measured records the simpler upper bound on the right uses its probability in the short experiment. It does not require data from the reflected half.

Put $p=\mathbb E_\mu|g|^2\ge|\mathbb E_\mu A|^2$. Applying (6) with $a=q$ and a binary channel of success probability $|g|^2$ gives
$$
 \begin{aligned}
 J(qD,D)\le {}&\frac{r}{s-2r}\mathcal F_q+h_2(p)
       +p\log\Xi_0(A)\\
       &+(1-p)\log\left[e^{\mathcal F_q}-\Xi_0(A)\right].
 \end{aligned}                                                      \tag{8}
$$
Use the continuous convention on the zero-probability terms. The binary entropy $h_2$ is in nats. For a detector event one may instead apply (6) directly with $p=\mu(A)$ and $\Xi_0(A)$ replaced by $e^{\mathcal F_q}\nu(A)$. In particular a detector that succeeds with probability approaching one on the long ring pays no extensive charge for the omitted part of the short trace at a fixed clock.

For example, if at each clock in an unbounded sequence the detector satisfies $\mu(A)\to1$ in the ordered limits, it suffices that
$$
 \limsup_P\limsup_D
 \frac{1}{P^3}\log\frac{Z^{\rm raw}(2qD,s,s,s)\,\nu(A)}
                            {Z^{\rm raw}(s,s,s,s)^{2q/P}}
          \le e^{-2m_*q+o(q)}                                      \tag{9}
$$
to exclude energies in $(0,m_*)$ under the analytic and reconstructed-field hypotheses of [the reflected increment test](WILSON_REFLECTED_INCREMENT.md#4-entropy-and-the-limits). The proof uses (8) and the boundedness of $\mathcal F_q/P^3$ at fixed $q$. The same conclusion holds for signed marks with $|\mathbb E_\mu A|\to1$ and $\Xi_0(A)$ inside the logarithm. The full unrestricted log thermal trace can remain much larger.

## 5. Positive probability instead of probability tending to one

Here use the additional spatial ergodicity and moment hypotheses of [the quantile test](WILSON_REFLECTED_INCREMENT.md#5-in-an-ergodic-field-limit-a-single-quantile-suffices). The conclusion from (9) still holds when the detector has only **positive limiting probability** at each selected fixed clock. For a signed mark it suffices that $\limsup_P\limsup_D |\mathbb E_\mu A|>0$ and that (9) hold with $\Xi_0(A)$ inside the logarithm. No uniform lower bound in $q$ is needed.

Indeed $\Xi_0(A)=\mathbb E_\mu[|g|^2 e^{\mathcal F_q-\log\ell}]$. For any $p_0>0$ and $v>0$,
$$
 \mathbb P_\mu\!\left(
   |g|\ge p_0,\quad \mathcal F_q-\log\ell>
      \log\Xi_0(A)+2\log(1/p_0)+v\right)\le e^{-v}.                \tag{10}
$$
If $|\mathbb E_\mu A|\ge 2p_0$, the first event has probability at least $p_0$. By (1) the difference between $i_r$ and $\mathcal F_q-\log\ell$ divided by $P^3$ tends to zero in $L^1$. The random conditional log likelihood at $0,r,2r$ equals
$$
   i_r-i_{2r}+ i(X_0;X_{2r}\mid X_r).
$$
The negative part of $i_{2r}$ has expectation at most $1/e$ by the log-ratio identity. The last term divided by $P^3$ tends to zero in $L^1$ by the reverse increment estimate in §3 and the same negative-part bound. Thus, taking $v=\sqrt{P^3}$ in (10), the conditional information density per volume is at most the proposed rate with positive limiting probability, allowing a fixed factor enlargement of the positive threshold. The cited quantile implication gives the exclusion. This argument also works with $\mathbb E_\mu|A|^2$ uniformly bounded at fixed $q$ instead of $|A|\le1$, provided $\Xi_0(A)$ is finite. To see this use Cauchy–Schwarz on $|g|\ge p_0$ to get a positive probability lower bound.

For the **two-cut** information density this restriction to finite detectors captures its entire lower quantile in the ordered limits. More precisely let
$$
   a_{\rm pair}(q)=\inf\{c\ge0:\limsup_P\limsup_D
                            \mathbb P_\mu(i_r\le c P^3)>0\}.
$$
For every $c>a_{\rm pair}(q)$ there are events of just the two finite records with positive ordered upper probability and $e^{\mathcal F_q}\nu(A)\le e^{cP^3}$. Take
$$
        A=\left\{\log\frac{d\mu_R}{d\nu_R}
                         \ge \mathcal F_q-cP^3\right\}.
$$
Positive probability follows from (1), (3) and an intermediate threshold strictly between $a_{\rm pair}$ and $c$. The short-ring bound follows by integrating the reciprocal record likelihood over $A$. Conversely (10) shows that any such event upper bounds $a_{\rm pair}(q)$ by $c$ up to an arbitrarily small enlargement. This last characterization is for the pair. The three-cut conditional quantile may be smaller because it subtracts information at distance $2q$.

## 6. A strict separation of decay rates

The following finite positive transfers show why the restriction in (9) can matter even when the unrestricted pressure already decays with the clock. They are a comparison family only. They have neither the Wilson spatial action nor its four-axis symmetry.

For each integer $P$ take $P^3$ sites, divided into $P$ lists of $P^2$ sites each. Give every site an active bit and a hidden bit. A bit with parameters $\alpha\in(0,1)$ and $\omega>0$ has transfer at clock $t$ given by
$$
 T(t)=vv^{\mathsf T}+e^{-\omega t}(I-vv^{\mathsf T}),\qquad
                  v=(\sqrt{1-\alpha},\sqrt\alpha)^{\mathsf T}.
$$
Take active parameters $(1/2,m)$ for fixed $m>0$, and hidden parameters $(P^{-6},j/P)$ on list $j=1,\ldots,P$. Use the product transfer with time period $P$. Positive subdivisions of the tick are allowed by the semigroup property. At fixed $q$,
$$
 \lim_P\frac{Y(2q)}{P^3}=\log(1+e^{-2mq})
            +\int_0^1\log(1+e^{-2qx})\,dx.
$$
The integral is of order $1/q$, by the change $u=2qx$. Hence the unrestricted comparison at $a$ of order $q$ only gives a polynomial bound on (7).

Take a single event $A$ on the initial cut. Require all hidden bits in lists $j>J_P=\lceil5\log P\rceil$ to be zero. The long-ring probability of a hidden one at list $j$ is
$$
      \frac{P^{-6}+(1-P^{-6})e^{-j}}{1+e^{-j}}
                         \le P^{-6}+e^{-j}.
$$
Thus $\mu(A^c)=O(P^{-3})$ by a union bound. In the short-period partition restricted to $A$, each such bit contributes $1-P^{-6}(1-e^{-2qj/P})$ in place of its trace $1+e^{-2qj/P}$. The other $P^2 J_P$ hidden bits contribute at most $P^2J_P\log2$ to the log trace. Also $Y(P)/P^3\to0$. Consequently
$$
 \lim_P P^{-3}\log[e^{\mathcal F_q}\nu(A)]
                         =\log(1+e^{-2mq}).
$$
The actual conditional information rate has the same exponential order. Indeed the sum of all hidden one-cut entropies per volume tends to zero, by the displayed marginal bound and Cesàro averaging. They bound the hidden part of the conditional information. For the active bits the ring law on a fixed pair of clocks tends to the stationary law. The chain rule at three cuts gives
$$
 \lim_P P^{-3}J(q,1)
          = d(e^{-mq})-d(e^{-m(q+1)})
          \sim \tfrac12(1-e^{-2m})e^{-2mq},
 \qquad d(x)=\log2-h_2((1+x)/2).
$$
Here the clocks in $J$ are in unit ticks. Thus the restricted test captures an exponential rate missed by the unrestricted trace. Conversely, replacing all hidden biases $P^{-6}$ by $1/2$ leaves **all** traces unchanged, while the hidden increment survives with density
$$
 \int_0^1[d(e^{-qx})-d(e^{-(q+1)x})],dx\asymp q^{-2}.
$$
For this limit, omit a small fraction of lists near zero, use uniform convergence to the stationary law on the rest as $P\to\infty$, then restore the omitted fraction using the bound $\log2$. The integral follows by changing variables separately in the two terms and using $d(e^{-u})=O(e^{-2u})$ at infinity. The example distinguishes these families by the law of an ordinary cut.

## 7. Remaining estimate and replay

Run `python3 -B scripts/wilson_record_upper.py` to reproduce the [finite record](data/wilson_record_upper.json). The [program](scripts/wilson_record_upper.py) checks 27 positive transfer examples, 3,177 configurations of the two original and two inward cuts, 153 increment inequalities and nine choices of size and clock in §6. The matrix entries and the basic likelihood identities use rational arithmetic. Logs and inequality comparisons use floating point. The analysis of the Wilson limits remains a mathematical argument for review.

For Wilson the important unknown is whether a set of positive long-ring probability can carry restricted log partition per volume as small as the right side of (9). The exact subtraction (1)–(3) does not imply this. Without a lower bound on the subtracted relative entropy, or an upper bound on such a restricted integral, the available general estimate on $j(q)$ here remains $O(q^{-2})$. This leaves the continuum low-energy exclusion unproved.
