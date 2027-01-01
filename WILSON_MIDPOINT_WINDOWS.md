# Transferring two observation intervals to the open Wilson strip

31 December 2026 (New York) · Conditional proof for review · [Midpoint trace](WILSON_MIDPOINT_TRACE.md) · [Product comparison](WILSON_INTERIOR_PATCH_PRODUCT.md) · [Ordinary ring](WILSON_POSTERIOR_RESPONSE.md) · [Checks](scripts/check_wilson_midpoint_windows.py) · [Record](data/wilson_midpoint_windows.json) · [Lean](UnifiedTheory/Audit/WilsonMidpointWindows.lean)

## 1. Result and exact hypotheses

Use the [open strip experiment](WILSON_MIDPOINT_TRACE.md#1-statement), including its end weights, Perron normalization, reference coefficient $b\asymp\log N$, spatial sides $2N$, all sectors and $S=(2N)^3$. For specificity take $8\mid N$, $k=N/4-1=2l+1$, $T=N-k$. Assume
$$
                           z(N/8)=O(1).                              \tag{1}
$$
The time-$k+1$ ring used below has spatial sides $2N$, unchanged coefficient and the same gauge-projected transfer. Its aspect ratio differs from the one in the original response test. Let $0<c<1/\sqrt3$ be fixed and put
$$
 s_+=b(1-c\sqrt{\log N/S}).
$$
We prove the following two limits for the **whole left end** $A$ in the strip,
$$
 I(A;O_{s_-})=o(1), \qquad I(A;O_b)-I(A;O_{s_+})=o(1).               \tag{2}
$$
The first holds for $s_-=o(b/\sqrt S)$ via the elementary finite sign comparison in §3. More generally it only requires vanishing squared prediction of the one bounded feature (6) on the shorter ring at $s_-$. The second uses no signed source assumption. Both intervals shrink.

For any fixed $0<\tau\le1$, (2) and [the entropy derivative](WILSON_MIDPOINT_TRACE.md#3-the-response-and-its-dependence-on-a-distant-wall) give
$$
 \int_{[0,s_-]\cup[s_+,b]} T_\tau(\kappa_s)\,ds=o(1).                \tag{3}
$$
Indeed the integral is bounded by $2/\tau$ times the sum of the two quantities in (2). The same holds for the directional integrand defining $G_\tau^\sharp$, even with $1/\tau$. The squared overlap integral involves a higher moment. Its **test** also works on the shorter interval, by a different argument. From the trace argument (5)–(6) we have
$$
 D(0)-D(s_-)\le I(A;O_{s_-}),\qquad
 D(s_+)-D(b)\le I(A;O_b)-I(A;O_{s_+}).
$$
Apply [the stronger overlap inequality](WILSON_MIDPOINT_TRACE.md#6-a-test-from-two-independent-predictions) only over $[s_-,s_+]$. Its left side on that interval still bounds $2\sqrt2(\sqrt{D(s_-)}-\sqrt{D(s_+)})$ from above. By (2) this last expression differs from the one for the full interval by $o(1)$. Consequently (12) of the trace argument holds for the shorter integral up to $o(1)$ under its numerical hypotheses. This does not assert that the omitted overlap itself is small. See the [subsequent overlap estimates](WILSON_MIDPOINT_INTERIOR.md) for direct bounds under their stated assumptions.

In particular under (1) and $\limsup U_{N/2}\le1$, a limsup of $.374$ for the **remaining** directional integral at $\tau=.163$, or $.23529$ for the remaining overlap integral, would imply the [finite rate](WILSON_JOINT_SHIFT_MOMENTS.md#1-four-finite-implications) $.41542/N$ on every spatial side at least $4N$. There is strict slack in the numerical implication. To allow $\limsup U_{N/2}\le1$, use $y\le\sqrt{xU_{N/2}}$ in [the profile bound](WILSON_MIDPOINT_TRACE.md#5-a-larger-tail-fraction-and-a-bound-using-individual-directions) and take a convergent subsequence of $x,y$ if the conclusion fails. The proof below leaves the interior estimate, the pressure hypotheses and continuum construction open.

## 2. A single positive measure for the comparison

Write $B(x,y)=a(x)a(y)e^{b x\cdot y}$ for the ordinary raw middle transfer in the common frame and $v,M$ for the strip weights and normalization. Define
$$
 \begin{aligned}
 d(x)&=\sqrt{Q^{2l}(x,x)}, &
 \chi_x(r)&=Q^l(r,x)/d(x),\\
 \beta_x&=\langle v,\chi_x\rangle, &
 u(x)&=(Q^l v)(x)=d(x)\beta_x .
 \end{aligned}
$$
The row $\chi_x$ is a positive unit vector in slice $L^2(dr)$ and $0<\beta_x\le1$. All these quantities are gauge invariant. Introduce the unnormalized positive measure
$$
 dH(x,y)=d(x) B(x,y)d(y)\,dx\,dy .
$$
Its mass is at most $z(k-1)$ by the transfer contraction. The periodic middle step of time $k+1$, in the common frame, has probability law $\Pi$ with density $B(x,y) Q^k(x,y)/z(k+1)$. By Cauchy–Schwarz on the two kernel rows at time $k/2$, or directly using the spectral sum,
$$
 0\le Q^k(x,y)\le\sqrt{Q^k(x,x)Q^k(y,y)}\le d(x)d(y).
$$
It follows that
$$
 H=z(k+1)\Pi+E,\qquad E\ge0,\quad
 \epsilon:=E(1)\le z(k-1)-z(k+1)=O(1/N).                          \tag{4}
$$
For the last estimate $q^{k-1}(1-q^2)\le C q^{N/8}/N$ for all $0\le q\le1$ and large $N$. The strip middle measure is $\beta_x\beta_y\,dH/M$ and $M\ge z(N)/z(T)$ is bounded away from zero by (1).

We will compare conditional densities of $A$ relative to $\nu(dr)=v(r)^2 dr$. Write $f_s$ for the density given $O_s$, and $f_0$ for its marginal density. The second moment calculation at the end of [§3 of the trace argument](WILSON_MIDPOINT_TRACE.md#3-the-response-and-its-dependence-on-a-distant-wall) gives
$$
      \mathbb E\int f_b^2\,d\nu=z(k)/M=O(1).
$$
For any two strengths $s<t$ couple them by generating $O_s$ from $O_t$ by multiplying by $\sqrt{s/t}$ and adding independent Gaussian noise of variance $1-s/t$. The single-strength laws are unchanged, $f_s=\mathbb E[f_t\mid O_s]$ and the same second moment bound holds at every strength. With $\delta_{s,t}=\mathbb E\int|f_t-f_s|d\nu$,
$$
  0\le I(A;O_t)-I(A;O_s)\le
                    \sqrt{12(1+2z(k)/M)\,\delta_{s,t}}.              \tag{5}
$$
Indeed the difference equals the difference of the expected integrals of $f\log f$ against $\nu$. For $x\ge y\ge0$,
$|x\log x-y\log y|\le (x-y)(1+|\log x|)$ with the continuous interpretation at zero. Since $\sqrt x|\log x|\le 1+x$, this is at most $2(1+x+y)\sqrt{x-y}$. Apply Cauchy–Schwarz.

For a sharper rate clip the logarithm to $[-L,L]$ before multiplying by its argument, with $L>0$. The resulting function is $(1+L)$-Lipschitz. The error at $x$ is bounded by $e^{-1-L}(1+x^2)$, by maximizing $x\log(e^{-L}/x)$ below $e^{-L}$ and $\log(xe^{-L})/x$ above $e^L$. Thus (5) also holds with right side
$$
 (1+L)\delta_{s,t}+2e^{-1-L}(1+z(k)/M).
$$

## 3. The initial interval uses one bounded feature

The Hilbert feature of the shorter periodic step is
$$
                   F(x,y)=\chi_x\beta_y,\qquad \|F\|\le1.           \tag{6}
$$
For an observation $O_s$ appended to either $H$ or $\Pi$ by the same Gaussian channel, set
$V=\mathbb E_\Pi\|\mathbb E_\Pi[F\mid O_s]-\mathbb E_\Pi F\|^2$.
Integrating out the rest of the strip gives the joint measure of $A,X,Y$ as
$$
          M^{-1}v(r) F(x,y)(r)\,dr\,dH(x,y).
$$
Let $J(dh)$ be the vector measure obtained by averaging $F$ against $H$ and the channel, retaining the output $h$. Its scalar projection $\langle v,J(dh)\rangle/M$ is the true strip output law $\mu_s$. If $p$ is the output law under $\Pi$, then
$$
 \|J-J(1)p\|_{\rm var}
       \le z(k+1)\sqrt V +2\epsilon .
$$
Here $J(1)$ denotes total vector mass and the norm integrates the Hilbert norm of the density, with no factor $1/2$. This follows from (4), using $\|F\|\le1$ for the remainder. Multiplication by $v$ maps slice $L^2$ into $L^1$ with norm at most one. Hence the joint probability of $A,O_s$ is within $(z(k+1)\sqrt V+2\epsilon)/M$ in $L^1$ of the product of the strip marginal of $A$ and $p$. Marginalizing bounds $\|\mu_s-p\|_1$ by the same amount. Thus
$$
          M\delta_{0,s}\le 2z(k+1)\sqrt V+4\epsilon.                \tag{7}
$$
This proves the initial claim by (5) whenever $V=o(1)$. The argument changes the product reference to the correct output law. It does not divide by a pointwise lower bound for the periodic return kernel.

For the elementary range, the [independent sign comparison](WILSON_INTERIOR_PATCH_PRODUCT.md#3-small-observations-become-signs-on-temporal-plaquettes-plus-an-error) gives $V\le C S s^2/b^2$ on this ring as well. Here is why the dimensions are admissible. Its channel replaces each spatial edge by a sign with an independent degree label and averages fresh vertex frames. The degree-two diagonal signs have mean $(1+W_e)/32$ and selection probability $O(s^2)$. Their information cost relative to $W_e=1$ is bounded by $C S s^2/b^2$ by the [rectangular one-face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound). Higher even tree signs and cyclic components together cost $C S s^4/b^2$ by the same component argument. The short loops use only the spatial graph of side $2N$, the frame average uses the temporal links of one step, and the face bound holds for every rectangular torus. No aspect-dependent pressure comparison is used there. The [interior Ward refinement](WILSON_INTERIOR_PATCH_PRODUCT.md#8-refining-the-weak-intervals-by-conditioning-on-separated-boxes) gives $s_-=o(b^2/(\sqrt S\log^2(2b)))$ under its interior estimate. Its boxes fit since $b^{1/4}\log b=o(N/4)$. With the additional one-layer signed-source condition (16) there at exponent $0\le\gamma\le1$ on **this** shorter ring, it gives $s_-=o(b^{(2+\gamma)/4}S^{-1/4})$. No signed-source bound from the time-$N$ ring has been assumed on the new shape.

## 4. The last interval recovers a normalized kernel row

Append the channel $O_s$ to $H$ to get the finite measure $H_s$. Under normalized $H_b$, $X,Y$ are conditionally independent with the same law given $O_b$ by cancellation of the interaction. Let $\widehat\chi$ be the conditional mean of $\chi_X$ there. Then
$$
 \begin{aligned}
 \int\|\chi_X-\widehat\chi(h)\|^2 dH_b
    &=H(1)-\int\langle\chi_X,\chi_Y\rangle\,dH\\
    &=H(1)-z(k)\le z(k-1)-z(k)=O(1/N).                            \tag{8}
 \end{aligned}
$$
The second identity uses $d(x)d(y)\langle\chi_x,\chi_y\rangle=Q^{k-1}(x,y)$ and gauge averaging on the middle step.

Use the rescaled output $h=\sqrt{b/s}\,O_s$ at $s=b(1-\delta)$ and keep the old predictor $\widehat\chi(h)$. Write its unnormalized squared error under this law as $\eta_s$. For fixed $p>1$ with $p\delta<1$, the ratio of the new Gaussian density to the old at fixed $X,Y$ has $p$-th moment $((1-\delta)^p/(1-p\delta))^{6S}$. The conditional means of these Gaussians agree. The squared loss is at most four, so Hölder's inequality and (8) give
$$
 \eta_s\le C_p N^{-(1-1/p)}
      \exp\left\{\frac{6S}{p}
                [p\log(1-\delta)-\log(1-p\delta)]\right\}.
$$
For $s_+\le s\le b$ the exponent is at most $3(p-1)c^2\log N+o(1)$ by Taylor expansion. Taking $p=1/(\sqrt3 c)>1$ yields
$$
                    \eta_s\le C_c N^{-(1-\sqrt3 c)^2}.              \tag{9}
$$

We still need prediction of the **entire conditional law of the end**. In the strip the density of $A$ relative to slice Haar given $X=x$ is $v\chi_x/\beta_x$. Given $X$ the past up to $A$ is independent of the output channels. As a candidate law given the rescaled output take $v\widehat\chi(h)/\widehat\beta(h)$ with $\widehat\beta=\langle v,\widehat\chi\rangle>0$. For any fixed $x,h$,
$$
 \beta_x\left\|\frac{v\chi_x}{\beta_x}
             -\frac{v\widehat\chi}{\widehat\beta}\right\|_1
 \le\|v(\chi_x-\widehat\chi)\|_1+
         |\beta_x-\widehat\beta|
 \le 2\|\chi_x-\widehat\chi\|_2 .
$$
The factor $\beta_x$ is present in the strip law $\beta_x\beta_y\,dH/M$ and $\beta_y\le1$. Thus the mean $L^1$ error of this candidate against the conditional law at $X$ is at most $2\sqrt{H(1)\eta_s}/M$, without a lower bound on either pointwise normalizer.

Couple $O_b,O_s$ by degradation as in §2. Given both, the conditional density of $A$ is the one given $O_b$. Take conditional expectations of the last error first given both, and separately given $O_s$. By contraction and the triangle inequality the two conditional laws differ in mean $L^1$ by at most twice that error. Changing from Haar densities to densities relative to $\nu$ does not change their $L^1$ distance. Consequently
$$
                M\delta_{s,b}\le 4\sqrt{H(1)\eta_s}.               \tag{10}
$$
Equations (5), (9) and (10) prove the second claim in (2) with error $O_c(N^{-(1-\sqrt3 c)^2/4})$.

Using the clipped estimate after (5), take $L=\tfrac12(1-\sqrt3 c)^2\log N$. This improves that rate to $O_c(N^{-(1-\sqrt3 c)^2/2}\log N)$.

## 5. Verification and scope

~~~sh
set -eo pipefail
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B -W error scripts/check_wilson_midpoint_windows.py | diff -u data/wilson_midpoint_windows.json -
python3 -B -W error scripts/check_wilson_midpoint_windows.py --lean
~~~

The [finite diagnostics](scripts/check_wilson_midpoint_windows.py) use 252 positive transfer examples and 756 readouts including exact, noisy and completely erased outputs. They test (4), (5), (7), (8), (10), and check the Gaussian moment calculation separately. The [ten Lean deductions](scripts/CheckWilsonMidpointWindows.lean) concern scalar inequalities, including changes of normalization and the Hölder exponent. The measure comparisons, Wilson hypotheses and uniform limits are analytic arguments for review.
