# Resampling complete spatial columns with no fixed anchor

31 December 2026 · Proof for review · [Column conditioning](WILSON_SHIFT_STIFFNESS.md) · [Alternating sums](WILSON_SHIFT_SPECTRAL.md) · [One spatial shift](WILSON_ONE_SHIFT.md) · [Checks](scripts/check_wilson_shift_columns.py) · [Record](data/wilson_shift_columns.json)

A [single-sweep version](WILSON_RAY_RESPONSE.md) of the angular method uses only changes at adjacent pairs of cuts.

## 1. A test on a single reading of the whole field

On the ordinary all-sector periodic four-dimensional $SU(2)$ Wilson cube, let $L=PD=2n$ and let $\beta$ multiply the half-trace of a plaquette. Use the [four colors of spatial edges](WILSON_LOG_STRIP.md#1-what-can-be-discarded) with no two members of a color in any spatial face. Consider the following stationary step $T$.

1. Redraw all time links given the spatial arrays.
2. Choose a color uniformly and redraw its spatial edges **at every time, including time zero**, given all remaining variables.
3. Redraw all time links given the new spatial arrays.

Step 2 is a product of exact conditional draws of one-dimensional periodic chains of unit quaternions. The time links in steps 1 and 3 need a joint conditional draw. Write $P_t$ for conditional expectation given all spatial links and $P_I$ for conditional expectation given the complement $\mathcal C_I$ of the full spatial columns in color $I$. Then $T=P_t(\sum_I P_I/4)P_t$ is a positive self-adjoint contraction. Its fixed functions are constants by strict positivity relative to product Haar and coverage of every variable.

Assume at large retained $P$ that for all sufficiently late $D$,
$$
 \beta\ge c_0\log L,\qquad \log(2+\beta)=o(D)
$$
with fixed $c_0>0$. Take a fixed integer $K>400000/c_0$ and
$$
   h=K(\lceil4\log(2+\beta)\rceil+5),\quad
   N=\left\lfloor\frac{n-1}{2h}\right\rfloor,\quad r=n-2Nh .
$$
Only use meshes with $N\ge1$. For the explicit spatial reading $F$ of §2 put
$$
  d(F)=1-\frac{\langle F,TF\rangle_0}{\|F\|_0^2},
  \qquad C_F(k)=\frac{\langle F,T^k F\rangle_0}{\|F\|_0^2}.
$$
These use uncentered second moments on the ordinary cube. Under the [one-shift extraction and selected reconstruction hypotheses](WILSON_ONE_SHIFT.md#1-result-and-quantifiers), for any fixed $a>0$,
$$
 \boxed{\displaystyle
   m_{\rm phys}^2
    \ \ge\ \limsup_P\limsup_D (D/h)^2 d(F)
    \ \ge\ \frac1a\limsup_P\limsup_D
       \left[-\log C_F\big(\lceil a(D/h)^2\rceil\big)\right].}       \tag{1}
$$
In particular a bound $C_F\le c<1$ on that clock on cofinal cubes would give $m_{\rm phys}\ge\sqrt{-\log(c)/a}$. If $\beta\asymp\log D$ at fixed period, the clock has order $D^2/(\log\log D)^2$. For **any finite** selected mass, even $D^{2-\epsilon}$ steps for fixed $0<\epsilon<2$ have vanishing relative mean squared effect in that scaling. For zero mass this holds on the full clock in (1). The estimate demanding positive loss there is open.

Below we also give centered tests and a clock of exactly order $D^2$ for a different conditional update. Neither update time is Euclidean time. The earlier [paired updates](WILSON_SHIFT_SWEEPS.md#5-updating-every-raw-pair-without-using-the-rest-of-the-ring) keep an anchor and integrate out both arms of the ring. Here repeated updates can change every link and use the ordinary Wilson law throughout.

## 2. The two moving ends

Use the positive all-sector transfer $Q$, the spatial half-period translation $H$, its unitary $V$ and
$$
 \chi=\frac{\operatorname{Tr}(VQ^L)}{\operatorname{Tr}Q^L},\quad
 \rho=\frac{1-\chi}{1+\chi},\quad p=1+\rho,\quad R=-\log\rho.
$$
We have $0<\rho<1$ by [strict positivity and injectivity](WILSON_SHIFT_FLOW.md#2-moving-the-cut-on-the-actual-periodic-cube). For $0\le j\le N$ use the pair $Z_j=(X_{-jh},X_{r+jh})$ on the same ring. Its inner arc has length $l_j=r+2jh$ and $l_N=n$. With $(x,y)=Z_j$ form
$$
       A_j=Q^{l_j}(x,y),\qquad B_j=Q^{l_j}(x,Hy),\qquad
       W_j=\frac{A_j-B_j}{A_j+B_j}.
$$

To define the scalar normalizations put one seam in the initial inner arc and one seam in the final outer arc. At each seam choose whether to translate one side of that step by $H$. Use signs $\sigma,\tau$ respectively, positive for no translation, fair and independent **before** Wilson weighting. Write $\mathbb E$ for this mixed law. Moving a translation through a transfer is legitimate by commutation. The two equal-sign partitions both give the ordinary partition and the two unequal ones give $\chi$ times that partition. Given all exterior data on the complementary arc to $l_j$, including both endpoints and $\tau$, the mean of $\sigma$ is $W_j$. The exterior data decrease in $j$. Likewise given the entire final inner half including $\sigma$, the mean of $\tau$ is $W_N$. Hence
$$
  \xi_j=\mathbb E W_j^2,\qquad
  1\ge\xi_0\ge\cdots\ge\xi_N=\mathbb E\sigma\tau=\rho,\qquad
  s_j=-\log\xi_j .
$$
Translating the spatial slices between the seams flips both twist signs and translates exactly one member of each pair. This negates all $W_j$. Thus for any function $G$ of the readings unchanged by their simultaneous negation,
$$
             p\mathbb E_0 G=\mathbb E[(1+\sigma\tau)G].
$$
This comparison uses only the spatial marginal, so it requires no choice of representatives for temporal frames at the seams.

Put $g_j=W_j/\sqrt{\xi_j}$, $c_0'=c_N'=1/2$ and $c_j'=1$ elsewhere. Use these same deterministic normalizations on ordinary samples. The readings and estimates are
$$
 \begin{aligned}
 F&=\sum_{j=0}^N c_j' g_j,& F_-&=\sum_{j=0}^N (-1)^j c_j' g_j,\\
 p\|F\|_0^2&\ge\frac{N^2}{2+R/4},&
 p\|F_-\|_0^2&\le R/4+\sqrt R/2 .
 \end{aligned}                                                     \tag{2}
$$

### The alternating sum and the sum with positive coefficients

The [alternating-sum proof](WILSON_SHIFT_SPECTRAL.md#the-alternating-sum) simplifies here. The mixed Gram matrix of $g_j$ is $K_0(s_j,s_l)=e^{-|s_j-s_l|/2}$ by the reverse martingale property. Since $2F_-=\sum_{j<N}(-1)^j(g_j-g_{j+1})$, this gives $\mathbb E F_-^2\le R/4$. In detail, for the step function $a(s)=(-1)^j$ on $[s_j,s_{j+1})$ and zero elsewhere, differencing the kernel gives
$$
         4\mathbb E F_-^2=\int a^2-\tfrac14\iint a(s)a(t)K_0(s,t)\,ds\,dt .
$$
The double integral is nonnegative by writing $K_0(s,t)$ as the inner product of the functions $e^{-(s-u)/2}\mathbf1_{u\le s}$ and $e^{-(t-u)/2}\mathbf1_{u\le t}$ of $u$. Also $\mathbb E W_N^2 F_-^2\le1$. Indeed in the expansion into orthogonal increments $W_j-W_{j+1}$ and $W_N$, every coefficient is an alternating partial sum of $c_j'/\sqrt{\xi_j}$ of magnitude at most $1/\sqrt\rho$ by monotonicity up to the last half weight. Orthogonality persists under the terminal weight $W_N^2$, giving the bound $\mathbb E[W_N^2 W_0^2]/\rho\le1$. Replacing $\tau$ by $W_N$ in the agreement identity and using Cauchy–Schwarz proves the second bound of (2).

For $i\le j$ first replace $\tau$ by $W_N$ and then $\sigma$ by $W_i$. Thus
$$
   p\mathbb E_0 W_iW_j=\xi_j+\mathbb E W_i^2 W_j W_N .
$$
The correction is bounded below by $-\sqrt{\xi_j\rho}$ by Cauchy–Schwarz and by $-\xi_j/8$ using
$b wz\ge(wz-z^2)/2-w^2/8$ for $0\le b\le1$, with $w=W_j,z=W_N,b=W_i^2$. The latter scalar inequality follows by checking both endpoints of the affine expression. With $\delta(s)=e^{-(R-s)/2}$ and $u(s)=(1-\min(1/8,\delta(s)))^{-1}$,
$$
             p\mathbb E_0 g_i g_j\ge K_0(s_i,s_j)/(u(s_i)u(s_j)).
$$
Apply the [kernel Cauchy–Schwarz estimate](WILSON_SHIFT_SPECTRAL.md#the-positive-sum) to this sum. The squared norm of $u$ there is bounded by
$$
 \frac{u(0)^2+u(R)^2}{2}+\int_0^R (u'^2+u^2/4)
 \ \le\ \frac{64}{49}+\left(\frac{32}{49}\right)^2\frac1{64}
        +\frac{120}{49}\frac{1+\log8}{16}+R/4 < 2+R/4 .
$$
Here $u^2-1\le(120/49)\min(1/8,\delta)$ and $|u'|\le(32/49)\delta\,\mathbf1_{\delta<1/8}$ almost everywhere. Since $\sum c_j'=N$, this proves the first bound of (2).

## 3. A bound without a factor for the number of columns

Here we work on the **ordinary** cube, with no seams inserted. Fix a color $I$. Conditional on $\mathcal C_I$, the hidden spatial links form independent chains indexed by $e\in I$. In a common temporal frame each chain has nearest-neighbor exponent $\beta x_t\cdot x_{t+1}$ and single-site exponent $\beta H_t\cdot x_t$, with $H_t$ the sum of four spatial staples. Any closing frame change is a fixed isometry on that chain. No spatial plaquette contains two hidden links.

### The good exteriors

Write $m_0=\lceil4\log(2+\beta)\rceil+5$. Each interval of $h=Km_0$ steps splits into $K$ subintervals of $m_0$ steps. Require at least one clean subinterval for each chain in each such interval around the circle. Clean means the interior staples have $|H_t|\ge3.9$ and successive interior unit directions are within chord distance $0.1$ in that interval's temporal frame. This condition uses only $\mathcal C_I$.

As in [the separator estimate](WILSON_SHIFT_STIFFNESS.md#separators), the failure probability under the ordinary law is at most $L^{-6}$ for all sufficiently large cutoffs. For each failed subinterval some one of at most $5m_0$ actual faces has price greater than $1/5000$. Indeed otherwise the hidden spins are within $0.02$ of the normalized staples and consecutive spins are within $0.02$ of one another. The $K$ candidate lists on that chain are disjoint. Taking the [simultaneous face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at coefficient $1/4$, the union bound over all starting positions and chains gives
$$
   3 L^4(5m_0\,2^{3/4} e^{-\beta/20000})^K\le L^{-6}
$$
by the choice of $K$. No independence of the face prices is used.

For a positive kernel $B$ let $\Omega(B)$ be the supremum of $\log[B(x,y)B(x',y')/(B(x,y')B(x',y))]$. On the successful set, each segment kernel of $h$ steps, with interior variables integrated out, satisfies
$$
  \Omega(B)\le \epsilon_\beta
       =2\beta\left(\tfrac23\,4^{3-m_0}+8e^{-\beta/10}\right)=o(1).
$$
This follows from [the clean subinterval estimate](WILSON_LOG_STRIP.md#3-forgetting-an-endpoint-in-a-clean-run). Multiplication by endpoint weights preserves the ratio. Composition on either side with positive kernels preserves its upper bound by integrating the cross-product inequality. Endpoint frame changes only relabel the variables.

### The two cuts of a single chain

Sample a single chain at the paired times $-jh,r+jh$. The resulting sequence of pairs is Markov in $j$. The two residual arcs of lengths $r,n$ give weights on the first and last pair separately. Between successive pairs the kernel is the product of two $h$-step kernels, one in reverse orientation. Its log cross ratio is at most $2\epsilon_\beta$. All messages from other pairs act as endpoint weights. Integrating the cross-product inequality against another pair shows that the joint density of two consecutive states relative to the product of their marginals lies in $[e^{-2\epsilon_\beta},e^{2\epsilon_\beta}]$. Thus maximal correlation, the norm of conditional expectation on centered functions, is at most
$$
                 q=e^{2\epsilon_\beta}-1=o(1).
$$
Indeed subtract the independent product, then apply Cauchy–Schwarz.

For the complete arrays $Z_j,Z_{j+1}$ at fixed exterior the same bound $q$ holds. The conditional expectation operator is the tensor product over the independent chains. Split each coordinate space into constants and centered functions. Each nonconstant summand of the tensor decomposition has at least one centered factor, so its norm is at most $q$ when $q<1$. This step avoids adding the log cross ratios over all spatial sites.

### Variance comparison

For arbitrary square-integrable functions $b_j(Z_j)$ at a fixed good exterior, center them individually and call the results $f_j$. On the direct sum of centered spaces set $(Pw)_j=\mathbb E_0[w_{j+1}\mid Z_j,\mathcal C_I]$ and $(Pw)_N=0$. Here $P$ denotes an operator only in this paragraph. Its norm is at most $q$. For $w=(1-P)^{-1} f$, the sum $\sum f_j$ is $w_0$ plus the successive differences $w_j-(Pw)_{j-1}$. They are orthogonal by the Markov property, so its squared norm equals $\|w\|^2-\|Pw\|^2$. The triangle bounds on $\|w-Pw\|$ show that this quantity lies between $(1-q)/(1+q)$ and $(1+q)/(1-q)$ times $\sum_j\|f_j\|^2$. Apply the comparison to the two choices of signs to obtain
$$
 \boxed{\displaystyle
    \operatorname{Var}_0\!\left(\sum_j b_j\ \middle|\ \mathcal C_I\right)
       \le B_\beta\operatorname{Var}_0\!\left(\sum_j(-1)^j b_j\
                          \middle|\ \mathcal C_I\right),\qquad
        B_\beta=\left(\frac{1+q}{1-q}\right)^2\longrightarrow1 .}    \tag{3}
$$
The same argument works for any two disjoint moving arms with these step lengths and positive remaining arcs.

## 4. Accumulation in the ordinary dynamics

Since $F$ depends only on the spatial links, $\langle F,(1-T)F\rangle_0$ is the average over colors of $\mathbb E_0\operatorname{Var}_0(F\mid\mathcal C_I)$. Use (3) with $b_j=c_j'g_j$ on each good set. On the exceptional set use $|F|\le N e^{R/2}$. As the exceptional event is exterior-measurable, (2) yields the finite bound
$$
   d(F)\ \le\
   (2+R/4)\left[
      \frac{B_\beta}{N^2}\left(\frac R4+\frac{\sqrt R}2\right)
                  +p e^R L^{-6}\right].                             \tag{4}
$$
For any fixed $m_*>m_{\rm phys}$, the [one-shift necessity](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) gives $R\le m_* P+\log 2$ on all sufficiently large retained periods and then sufficiently late meshes. Apply this first at fixed $P$. After multiplication by $(D/h)^2$ the exceptional term vanishes, $B_\beta\to1$ and $D/(Nh)\to4/P$. The outer upper limit is at most $m_*^2$. Decreasing $m_*$ gives the first inequality of (1). The second follows from $C_F(k)\ge(1-d(F))^k$ by spectral Jensen and $-\log(1-d)=d+O(d^2)$ as $d\to0$. This argument for finite mass suffices, with the second inequality also automatic when the middle upper limit is infinite. The relative stationary mean squared change is $2(1-C_F(k))\le 2k d(F)$, proving the shorter-time assertion.

A component of $F$ along constants survives forever. The comparison uses the uncentered vector for precisely this reason. In particular a spectral gap of $T$ on the centered space alone does not imply the required bound on $C_F$. The next test avoids this issue.

## 5. A centered version

Use the [odd event differences](WILSON_RADIAL_OBSERVATION.md#7-testing-only-the-direction-of-time) $J$ in a fixed local box of time width $wD$. Add symmetric free padding as needed. Put $P>w+2k+2$ for a fixed positive integer $k$ and let $N'=\lfloor kD/h\rfloor$. For this section use
$$
 Z_j=(X_{-wD-jh},X_{jh}),\qquad f_j=\mathbb E_0[J\mid Z_j],
 \quad v_j=\|f_j\|_0^2,\qquad 0\le j\le N'.
$$
These functions are gauge invariant and odd under reflection through the center of the slab. If $v_{N'}=0$ the terminal prediction already vanishes. Otherwise put $R'=\log(v_0/v_{N'})$ and form $F',F'_-$ by the same trapezoidal sums with $g_j=f_j/\sqrt{v_j}$ and $N'$ in place of $N$.

The Markov law across paired cuts gives the exact ordinary Gram $K_0$ at $\log(v_0/v_j)$. Thus the proof of (2) with $u=1$ directly in the ordinary law gives
$$
       \|F'\|_0^2\ge \frac{(N')^2}{1+R'/4},\qquad
       \|F'_-\|_0^2\le R'/4 .
$$
The arcs at either end are positive and (3) applies. Since $|J|\le1$, the exceptional-set bound now gives
$$
    d(F')\le(1+R'/4)
         \left[\frac{B_\beta R'}{4(N')^2}
                        +\frac{L^{-6}}{v_{N'}}\right].               \tag{5}
$$

Let $\gamma(T)$ be the infimum of $d$ over nonzero gauge-invariant functions odd under a time reflection through a slice or between two slices. Take both reflection classes. This uses only a Rayleigh quotient. It is enough to take spatial functions. Under the [bounded-reading and selection hypotheses](WILSON_RADIAL_OBSERVATION.md#5-from-the-decay-of-predictions-to-physical-energy),
$$
  \boxed{\displaystyle
     m_{\rm phys}\ge2\liminf_P\liminf_D (D/h)\sqrt{\gamma(T)} .}     \tag{6}
$$

Indeed take $m_1$ strictly below the right side and positive. For each sufficiently large fixed $k$, a sequence of exceptions $v_{N'}>e^{2-2km_1}$ at arbitrarily large periods with arbitrarily late meshes would have $R'<2km_1-2$. The error in (5) times $(D/h)^2$ tends to zero there. But then $2(D/h)\sqrt{d(F')}$ has upper limit at most $m_1$, since $\sqrt{R'(R'+4)}\le R'+2$ and $N'h/D\to k$. This contradicts the lower bound. At the exact distance $kD$ the prediction norm is no greater by the Markov property. The reflected spectral mass on $[a_0,a_1]\subset(0,m_1)$ is then at most $e^{k a_1}e^{1-km_1}$ for these readings, by the cited argument. Send $k$ to infinity and use its odd-event reduction, bounded approximations and selection. This last passage is conditional on those separate hypotheses. One can restrict the lower estimate to the displayed family of $F'$ by taking the infimum over its nonzero instances at each fixed $w,k$ before the two lower limits, then an upper limit in $k$, requiring a common bound for all fixed boxes.

## 6. A fully local version at spacing one

There is a second update $T_{\rm loc}$ with no growth assumption on $\beta$. It has ten equiprobable choices.

* For the spatial links choose one of the four colors and one of the two time parities. This gives eight classes.
* For the time links choose one of the two spatial vertex parities of the starting point. This gives two classes.

Redraw every link of the chosen class given its complement. No plaquette contains two members of a class, so all the draws in this step are independent. Each has density proportional to $\exp(\beta H\cdot x)$ on $S^3$ for its six-staple vector $H$. All variables can change. The only fixed functions are constants.

Set $h=1$ in the definitions of $N,r,Z_j,F$ and the centered version. Use $d_{\rm loc}$ and $C_{F,\rm loc}$ for this kernel. At any chosen spatial class the hidden variables used by different $Z_j$ are disjoint and conditionally independent, even if the two times of an individual pair have opposite parities. Hence **the conditional variances of the two sums are exactly equal**. A time-link update leaves both functions unchanged. Thus
$$
 \begin{aligned}
 \langle F,(1-T_{\rm loc})F\rangle_0
    &=\langle F_-,(1-T_{\rm loc})F_-\rangle_0
      \le\tfrac45\|F_-\|_0^2 ,\\
 \langle F',(1-T_{\rm loc})F'\rangle_0
    &\le\tfrac45\|F'_-\|_0^2 .
 \end{aligned}                                                     \tag{7}
$$
By the same proof as (1), using only (2) and (7), under the one-shift assumptions,
$$
  \boxed{\displaystyle
    m_{\rm phys}^2
      \ \ge\ \tfrac54 \limsup_P\limsup_D D^2 d_{\rm loc}(F)
      \ \ge\ \frac{5}{4a}\limsup_P\limsup_D
                  [-\log C_{F,\rm loc}(\lceil a D^2\rceil)] .}       \tag{8}
$$
Under the separate hypotheses for (6), $m_{\rm phys}\ge\sqrt5\liminf_P\liminf_D D\sqrt{\gamma(T_{\rm loc})}$. There is no exceptional-set term here. The same result holds if the spatial classes are combined by time parity and each entire parity is drawn jointly, with total probability $4/5$, since given the complement the spatial slices of one parity are independent.

Equation (7) has a useful interpretation. For each local update, the unchanged-sign sum and its rapidly alternating counterpart cost exactly the same in expected squared change. The mass test asks whether this common cost is at least of order $D^{-2}$ times the large squared norm of the unchanged-sign sum. Spatial locality and the clock calculation give the upper comparison. A lower estimate for the actual Wilson field remains missing.

## 7. A deterministic test in order D sweeps

One can also use local reflections with no redraws. Treat a link $x$ as a unit quaternion and write $H_x$ for its six-staple vector in the same coordinates. Within a spatial color and a time parity apply simultaneously
$$
      x\longmapsto 2\frac{x\cdot H_x}{|H_x|^2} H_x-x .
$$
Use $-x$ if the staple vanishes. Conditional on the complement each map is orthogonal, involutive and fixes $x\cdot H_x$. Thus the operation preserves the action and the full law. No two updated links share a plaquette. In a sweep update the four spatial colors in order at **even** times, then all four at **odd** times. One may insert separate time-link operations between these two batches or between sweeps, for example doing the two time-link classes in sequence by the same rule. Each separate operation must preserve the ordinary law and those on time links keep $F$ unchanged.

Let $U_0$ have the ordinary law, let $U_k$ be the resulting field after $k$ complete sweeps, and use $F$ at spacing one as in §6. Write
$$
       A_F(k)=\mathbb E_0[F(U_0)F(U_k)]/\|F\|_0^2 .
$$
Under the same hypotheses as (8), for each fixed $a>0$,
$$
 \boxed{\displaystyle
     m_{\rm phys}\ \ge\ \frac1{4a}\limsup_P\limsup_D
                    \arccos A_F(\lceil aD\rceil).}                 \tag{9}
$$
No running-coupling assumption is needed. It suffices for **one** such trajectory rule to yield $A_F\le c<1$ on cofinal cubes, giving mass at least $\arccos(c)/(4a)$.

To prove it, let $\mathcal B$ denote all time links and the spatial arrays outside the current time parity. The spatial arrays at the active parity are conditionally independent across time. By disjointness of the cut pairs, $\mathbb E_0\operatorname{Var}_0(F\mid\mathcal B)=\mathbb E_0\operatorname{Var}_0(F_-\mid\mathcal B)\le\|F_-\|_0^2$. Throughout one batch $\mathcal B$ stays fixed. Its initial and final fields are both ordinary. Subtract the same conditional mean from the two readings and use the triangle inequality. The $L^2$ norm of the difference is at most $2\|F_-\|_0$. This costs the same for any number of operations within the batch.

On the joint trajectory probability space normalize every successive reading by $\|F\|_0$. For unit vectors the angle is twice the arcsine of half the chord distance. Apply the triangle inequality for angles over the two batches of each sweep to obtain
$$
       \arccos A_F(k)\le 4k\arcsin\big(\min(1,\|F_-\|_0/\|F\|_0)\big).
$$
For finite mass, (2) with $h=1$ gives $\limsup_P\limsup_D D\|F_-\|_0/\|F\|_0\le m_{\rm phys}$ exactly as in (4), with no exceptional term. This proves (9).

More generally the entire batch may be any stationary coupling keeping $\mathcal B$ fixed. The proof uses no reversibility of the composite rule. It does require stationarity at each batch boundary. A configuration-dependent decision to take whichever move changes $F$ most would need a separate invariance proof. The reflections themselves conserve the action, so no ergodicity on the full field space is asserted. Their effect on this one reading is the open question.

The [ordered noncommutative update](WILSON_SHIFT_RAYS.md) is an alternative stationary operation within each batch. It attains the same sharp small-interval coefficient on two refining two-dimensional $SU(2)$ cylinders and isolates the extra rotations in four dimensions.

## 8. The factor one quarter is sharp in a two-state control

Consider a time ring with $X_t=\pm1$, $H X_t=-X_t$, transition kernel $Q(x,y)=(1+\lambda xy)/2$ and $\lambda=e^{-\mu/D}$ for a fixed $\mu>0$. This is the transfer of a ferromagnetic chain with $\tanh\beta=\lambda$. It has physical gap $\mu$, $\rho=\lambda^L$ and $R=\mu P$. There are no spatial plaquettes in this control. For $h=1$ one has $W_j=\lambda^{r+2j}X_{-j}X_{r+j}$ and therefore $g_j=X_{-j}X_{r+j}$.

A site reflection leaves its spin unchanged when the neighbors agree and flips it when they disagree. Write $z_t=X_t X_{t+1}$. Every site update just exchanges its two adjacent bonds. One even-then-odd sweep moves the original even bonds by $-2$ ticks and the original odd bonds by $+2$. The initial bonds are independent signs with mean $\lambda$ conditioned on their product being one. For a bond set $B$ this gives
$$
       \mathbb E_0\prod_{t\in B}z_t
             =\frac{\lambda^{|B|}+\lambda^{L-|B|}}{1+\lambda^L}.
$$
This parity conditioning is important at fixed physical period.

Now $g_j$ is the bond product on the interval $[-j,r+j)$. For the mixed-time product $g_i(U_0)g_j(U_k)$ use the symmetric difference of the first interval and the inverse image of the second under the two parity translations. Take $k=\lceil aD\rceil$ and first $D\to\infty$ with $P>4a$. Put $T_0=P/4$, $x=i/D$, $y=j/D$. Both intervals have limiting radii at most $T_0$ and the center displacement on either parity has magnitude $2a$. Each parity contributes half the continuum symmetric-difference length, with an error of $O(1/D)$ in physical units. Since $2a<P/2$ and $x+y\le P/2$, the possible overlap can be computed on the line. Thus the combined length is
$$
        b_a(x,y)=2\max\{|x-y|,\min(x+y,2a)\}.
$$
The same expression at $a=0$ gives the equal-time length. Riemann summation gives $\lim_D A_F(k)=J_a/J_0$, where
$$
 J_a=\int_{[0,T_0]^2}
       \left(e^{-\mu b_a(x,y)}+e^{-\mu(P-b_a(x,y))}\right)\,dx\,dy .
$$

In the outer limit the second term contributes $O(1)$ because $b_a\le2(x+y)$ and $P=4T_0$. Replacing $\min(x+y,2a)$ by $2a$ changes the first integral only on a triangle of bounded area at fixed $a$. Divide by $T_0$ and integrate in $u=|x-y|$ to obtain
$$
 \begin{aligned}
 \lim_{P\to\infty}J_a/T_0
  &=2\int_0^\infty e^{-2\mu\max(u,2a)}\,du
      =\mu^{-1}(1+4\mu a)e^{-4\mu a},\\
 \lim_{P\to\infty}\lim_{D\to\infty} A_F(\lceil aD\rceil)
  &=(1+4\mu a)e^{-4\mu a}.
 \end{aligned}                                                     \tag{10}
$$
The right side equals $1-8\mu^2a^2+O(a^3)$. Its arccosine divided by $4a$ tends to $\mu$ as $a\downarrow0$. Thus (9) recovers the **entire** gap of this control, whose shift rate is known directly, and the coefficient cannot be increased in an argument covering these rings. The bond permutation depends on the two-state chain. We have no such permutation law for interacting Wilson plaquettes.

## 9. Checks and open step

~~~sh
python3 -B -W error scripts/check_wilson_shift_columns.py | diff -u data/wilson_shift_columns.json -
~~~

The [Lean replay](UnifiedTheory/Audit/WilsonShiftColumns.lean) verifies finite algebra, including invariance of the squared change under sign flips given orthogonality. It does not verify the hypotheses on the Wilson law or the continuum passage. The diagnostics use finite transfer matrices, including nontrivial interactions within a slice, and independent conditioned chains. They test the two signed seams, both ordinary norms, the variance comparison and the local update identity. The replay also checks the trajectory formula by full enumeration on two-state rings. On small four-dimensional $SU(2)$ arrays it checks plaquette separation, action conservation, unit norms and reversal of the ordered operations. Those arrays are arbitrary fields and the checks do not estimate an equilibrium correlation. No limit or infrared estimate is inferred from these examples.

The concrete target in (8) or (9) is one uncentered correlation bounded away from one for a fixed $a$ on cofinal retained cubes. For the centered alternative one can instead try to exclude odd functions with energy $o(D^{-2})$ for the local kernel on the specified boxes. Proving such an exclusion, or the corresponding estimate for complete columns, requires additional control of the interactions among different colors. None of the conditional bounds in this note supplies it.
