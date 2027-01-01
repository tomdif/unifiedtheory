# The Wilson pressure difference from two sampled bands

[Dyadic tests](WILSON_DYADIC_TRANSPORT.md) · [Sampling at a thermal clock](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/pins.md) · [Finite checks](scripts/wilson_coarse_pressure.py) · [Record](data/wilson_coarse_pressure.json)

## 1. Result and inputs

The pressure cost of doubling a period can be read from an integral on two bands of the **same** Wilson ring. After blocking the bands, the measured cost can still give a sharp upper bound on the original pressure cost. We give a quantitative comparison, including the loss from changing the amount of information in each observation. A power of the coarse transfer is never identified with a power of the fine transfer.

Use the ordinary four-dimensional periodic $SU(2)$ Wilson action, probability Haar measure and positive transfer including gauge projection. A physical unit contains $D=D_N$ ticks. In a comparison use the exact same Wilson coefficient throughout. Write $Z$ for a raw integral. If a particular side of length $R$ ticks is used as time, hold its three spectators fixed and put
$$
     C_a(R)=\log Z(R)-a^{-1}\log Z(aR),\quad
     K=T/\|T\|,\quad z(t)=\operatorname{Tr}K^t,\quad Y(t)=\log z(t).
$$
Here $a\ge1$ with $aR$ integral, and $R$ will be even. $C_a$ is unchanged by a common bulk subtraction and $C_a=Y(R)-a^{-1}Y(aR)$. The raw or subtracted log partition generally differs from $Y$.

For a probability law $q$ of two records admitting a density relative to a product reference, let $M_q$ have kernel the pointwise square root of its joint density in product reference measures. Use the marginals if convenient. Define
$$
 \begin{aligned}
   \mathcal C_m(q)&=-2\log\|M_q\|_{2m},\\
   e^{-2\mathcal C_2(q)}
     &=\int\sqrt{q(x,y)q(x',y)q(x',y')q(x,y')}\,dx\,dx'\,dy\,dy'.
 \end{aligned}                                                    \tag{1}
$$
The norm is Schatten, $m\ge2$ an integer. The formulas do not depend on the dominating product reference. In particular $\mathcal C_m\ge0$ since $\|M_q\|_2=1$. Write $\mathcal C_\infty=-2\log\|M_q\|_{\rm op}$.

The finite inequalities in §§2–3 are unconditional. The application in §§4–6 uses the following analytic inputs.

* For a selected cube alone use the posterior exchange [V14–17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md) under its sampling, repair, calendar and divisibility hypotheses. For the rectangular application use the stronger geometry assumptions of [D68–69](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/pins.md), in particular [E62](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/entropy/rounding.md) on the rectangles being compared. This requires a fixed physical reference with its estimates at **the exact bare coefficient in use**, uniformly through the limits. If the coefficient depends on the ambient period, such control at the same coefficient needs a separate matching argument or assumption. Tuning the rectangle independently would invalidate the comparison.
* Use the one-reference pressure bound [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) and the common rectangular extraction of [Dyadic test](WILSON_DYADIC_TEST.md). Use the field hypotheses there only for the mass-gap implication. The additional unrestricted estimate at the end uses [A77](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#5-restoring-finite-periods).

These inputs are taken conditionally. This note does not verify the upstream construction. The result is an alternative pressure test and a finite approximation to the actual increment. It does **not** bound the remaining observed integral at the required large physical sizes.

To state the main comparison, take $L=L_j=2^j L_0$ with $L_0$ a sufficiently large multiple of eight. Use clock multiples $m_j=j$ or $m_j=(j+1)^2$. Start with the box $(m_j L,L,L,L)$ in physical units. Double the three spatial sides successively, then lengthen time by $a_j=2m_{j+1}/m_j$. For step $i=1,2,3,4$ read the **pre-change** rectangle along the side being extended. Let $q_i$ be the joint law of its two opposite sampled bands of physical radius one described in §4, on a grid with
$$
                  D_h=(\log L)^{2+o(1)}.
$$
This uses $O(m_j L^3 D_h^4)=L^{3+o(1)}$ links per band, independently of the finer resolution. Define
$$
            \Delta^{\rm obs}_{j,N}
             =\frac1{m_j}\sum_{i=1}^4 2^{1-i}\mathcal C_2(q_i).   \tag{2}
$$
All four observations use ordinary unmodified Wilson laws and actual stochastic blocking. Let $\Delta_j$ be the limiting dyadic difference of the [two raw integrals](WILSON_DYADIC_TEST.md#1-recovering-a-bound-on-the-vacuum-term), and let $\overline\Delta_j^{\rm obs}$ denote the upper limit of (2) on that same extraction, in the same order. Then in extended nonnegative reals,
$$
       \boxed{\displaystyle
           \limsup_{j\to\infty} d_j\Delta_j
              =\limsup_{j\to\infty} d_j\overline\Delta_j^{\rm obs},\qquad
        d_j=\begin{cases}
          j/\log j & (m_j=j),\\
          j & (m_j=(j+1)^2).
        \end{cases}}                                               \tag{3}
$$
Only $j\ge2$ matters. In particular in the first case an upper bound $45/136$ on the **observed** side suffices by [Dyadic transport (14)](WILSON_DYADIC_TRANSPORT.md#6-a-shorter-clock-with-a-logarithmic-allowance). In the second case the strict threshold in (1) there applies. First take refinement at each fixed $j$, then the physical reference limit if present, and only then $j\to\infty$.

## 2. Which comparison bounds the pressure from above?

Let $p$ be the joint law of the complete fine cuts at $0,R/2$. Then
$$
               M_p=K^{R/2}/\sqrt{z(R)},\qquad
               \mathcal C_m(p)=C_m(R).                             \tag{4}
$$
Indeed the two transfer kernels in the density multiply pointwise and are equal by symmetry. This gives the first identity by positivity of the kernel entries and the second by positivity as an operator. For $m=\infty$ the cost is $Y(R)$.

Independent stochastic channels on the two records can only increase $\|M_q\|_{2m}$. For a channel on the first variable the kernel of $M_q^*M_q$ is an integral of square-root products of two densities in that variable. Cauchy–Schwarz on the fibers makes each entry increase, and the trace of its $m$-th power is a cycle integral of nonnegative entries. Apply the other channel using $M_q M_q^*$ instead. This also proves the claim with arbitrary measurable channels on these standard Borel spaces by taking marginals as references and conditioning the source under each channel. Take $m\to\infty$ for the operator norm.

Suppose two separate channels on $q$ produce a law $p'$ with $\|p'-p\|_{L^1}\le\varepsilon$ in common dominating measures. Then
$$
     e^{-C_m(R)/2}\ge e^{-\mathcal C_m(q)/2}-\sqrt\varepsilon .     \tag{5}
$$
Indeed $\|M_{p'}-M_p\|_2^2\le\varepsilon$ by the pointwise square-root inequality, and the Schatten norm of order $2m$ is at most the Hilbert–Schmidt norm. Use the product of sums of the respective marginal references for the comparison. Thus whenever $\sqrt\varepsilon\exp(\mathcal C_m(q)/2)\le1/2$,
$$
                C_m(R)\le\mathcal C_m(q)
                     +4\sqrt\varepsilon\exp(\mathcal C_m(q)/2).    \tag{6}
$$
This direction uses the inverse sampling estimate. Forward processing alone cannot prove (6). The exponential factor is important when the cost grows with volume.

## 3. The width cost in the opposite direction

Suppose instead that $q$ is obtained by independent observations of two opposite raw strips of even width $w\le R/4$ centered on the two cuts, including the ends of the strips. For $R\ge16$ we claim
$$
          \mathcal C_m(q)\le C_m(R)
                +32\frac wR\,Y(\lfloor R/8\rfloor).                \tag{7}
$$
The bound is uniform in integer $m\ge2$, including its limit at infinity. It only needs the original positive, symmetric Wilson transfer and the strip Markov property.

Let $\psi>0$ be the unit Perron vector, $\pi(dx)=\psi(x)^2 dx$ and $k_t(x,y)=K^t(x,y)/(\psi(x)\psi(y))$. Write $Q_t$ for the Markov operator with kernel $k_t$ against $\pi$. All calculations here are on finite lattices with strictly positive continuous kernels for integer $t\ge1$. The complete path in a strip can be generated by the stationary chain between its cuts, with the ordinary Wilson bridges including all internal link variables. The half static weights on the two ends ensure the usual composition.

Put $a=R/2$, $g=a-w$, $v=w/2$. Use two independent stationary paths of width $w$ as the reference for the two strips. If their endpoints are $x,y$ and $x',y'$ in time order, the density of the actual two strips relative to this product is
$$
                  k_g(y,x')k_g(y',x)/z(R).
$$
The endpoint Perron factors cancel around the ring. Compress its pointwise square-root kernel on each side to functions of the central cut, an isometric inclusion from $L^2(\pi)$ into the path space. Its Schatten norms cannot increase on compression. Conditional on a central cut the two endpoints of a stationary path are independent $Q_v$ draws. Thus the compressed kernel is
$$
      z(R)^{-1/2}\big[\mathcal P\sqrt{k_g}\big]^2,
                    \qquad \mathcal P=Q_v\otimes Q_v .
$$
The square root and the outer square are pointwise. Since $\mathcal P k_g=k_a$, Jensen under the probability with density $k_g/k_a$ relative to the conditional endpoint draws gives
$$
   [\mathcal P\sqrt{k_g}]^2\ge k_a e^{-\mathcal D},\qquad
   \mathcal D=\frac{\mathcal P(k_g\log k_g)}{k_a}-\log k_a\ge0 .             \tag{8}
$$
In fact the ratio before squaring relative to $\sqrt{k_a}$ is the expectation of $(k_g/k_a)^{-1/2}$ in that probability.

Take the trace of the $2m$-th power of the symmetric compressed kernel. The unmodified cycle of $k_a$ has integral $z(H)$ for $H=2ma=mR$. Its normalized edge law is
$$
        k_a(x,y)k_{H-a}(y,x)\,\pi(dx)\pi(dy)/z(H).
$$
Define $h_H(u)=\mathbb E_H\log k_u(X_0,X_u)$ on the ordinary ring of length $H$. The expectation of $\mathcal D$ under this edge law is $h_H(g)-h_H(a)$, since moving the two $Q_v$ factors to the complementary kernel changes it into $k_{H-a+2v}=k_{H-g}$. Applying Jensen once around the whole cycle shows that the cost of the raw strips is at most
$$
                     C_m(R)+2[h_H(g)-h_H(a)].                      \tag{9}
$$
Indeed each of $2m$ edges pays one copy of this entropy drop in the log, then the cost divides by $m$. The channel comparison of §2 gives the same upper bound for $q$.

To bound the difference, $h_H(u)$ is convex on the integer interval $1\le u<H$. The relative entropy of the first $l+1$ successive cuts against $\pi^{\otimes(l+1)}$ equals
$$
            l h_H(1)+h_H(H-l)-Y(H),\qquad 1\le l<H.
$$
The successive increments are expected relative entropies of a cut conditioned on increasing lengths of past against the same $\pi$, by the chain rule and cyclic stationarity. Conditioning increases these averages, proving convexity. With $r(x)=k_H(x,x)/z(H)$ the one-cut density against $\pi$, set $F(u)=h_H(u)-\int r\log r\,d\pi$. Cauchy–Schwarz for the positive kernel gives $k_u(x,y)\le\sqrt{k_u(x,x)k_u(y,y)}$, hence
$$
       F(u)\le\int r(x)\log\frac{k_u(x,x)}{r(x)}\,d\pi(x)
                 \le Y(u).
$$
The pair density on the same ring gives $F(u)+F(H-u)=Y(H)+I_H(X_0;X_u)\ge0$. Therefore for $b_*=\lfloor R/8\rfloor$,
$$
  h_H(g)-h_H(a)
    \le\frac{w}{g-b_*}\big[F(b_*)-F(g)\big]
    \le 16\frac wR Y(b_*).
$$
Use $g-b_*\ge R/8$, $H-g\ge b_*$ and monotonicity of $Y$. This proves (7), with $w=0$ immediate. Marginal log terms cancel exactly. Bounding the unnormalized cut densities separately would incur a resolution-dependent cost.

## 4. Obtaining the two channels on the actual histories

First, on a single selected cube of physical period $P$, (5) follows with $q$ the two level-zero slabs of radius $r/4$ and
$$
       \varepsilon\le C_B(1+P)^4 e^{-c_B r},
               \qquad C_B\le r\le P/4 ,
$$
by [V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels). Increase the constant for the $L^1$ convention. In the other direction the [forward cones](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md#2-how-the-four-observations-can-be-sampled) place the observations inside fine strips of width $w\le D(r/2+C_B)+2$ in ticks, so (7) holds when $w\le PD/4$. For example $r=A\log P$ gives a polynomially small inverse error of any desired order for sufficiently large fixed $A$. This statement compares a clock change with unchanged spectators at the selected coefficient. Estimates for a full doubling of **all** periods need more than this one-cube application.

For the rectangles of §1 use the posterior input [E62](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/entropy/rounding.md#2-spending-information-on-one-intermediate-grid) with the buffer modification in [D69](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/pins.md#2-proof-of-d68). Here are the details of that use. Write $D_i$ for the resolution at level $i$, $D_0=1$, $D_i/D_{i-1}\ge3$ with polylogarithmic overshoots as there. Let $b_i\asymp B+1+\log D_i$ be the level parameter at fixed $B$. All sides are integers in physical units so that the division by the block factors is exact. Write $V_\perp$ for the product of the three transverse **physical** lengths.

At a stop $h<N$ take the two lists of all links starting at level-$h$ time distance at most $\delta D_h$ ticks from the two opposite centers. Use $0<\delta\le1$ and assume
$$
       \frac{\delta D_h}{(1+\log D_h)^{120}}\longrightarrow\infty .
$$
The joint law $q$ is from the actual forward stochastic rules with all tags shared as prescribed. There is no assumption that the pushed law on this rectangle is the effective action on a separately tuned cube. The fine cones of these lists have additional physical radius at most $C(J(h+1)+10)/D_h=o(\delta)$ by the [cone sum](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#2-a-joint-bound-for-large-plaquette-chords), using the unit increments of the stage $J$ and $D_h\ge3^h$. Thus (7) applies with the even width $w=2\lceil2\delta D\rceil$ eventually. The two disjoint cones use independent tags and noises, conditional on their respective fine reads.

For (5), enlarge the fine cuts toward coarser levels with parent-tick buffers
$$
             d_i=\left\lfloor c_0\delta\sqrt{D_hD_{i-1}}\right\rfloor,
                         \qquad i>h .
$$
For sufficiently small $c_0>0$, the sum of the physical widths $C(d_i+1)/D_{i-1}$ is below $\delta$ by geometric growth and $\delta D_h\to\infty$. This accounts for the enlarged reads of both inverse kernels. Each buffer exceeds the read and path thresholds $b_i^{120}$ eventually. Indeed for $s=D_{i-1}/D_h\ge1$, $b_i\le C_B(1+\log D_h+\log s)$ and $d_i$ grows as $\delta D_h\sqrt s$. The collar argument of D69 uses only a sufficiently small upper bound on $d_i/D_{i-1}$ and the lower thresholds just checked. For its higher collars the sum of extra physical widths is $O(d_i/D_{i-1})$ and the exponents increase geometrically up to powers of the step difference, as there. Thus this application uses its single-site expected relative entropy estimate $C_B(1+D_i)^C e^{-c d_i/b_i^{80}}$, uniformly also with previous sites pinned. This last estimate is a substantive posterior hypothesis. Ordinary decay of unconditioned local pairings would not give it.

For clarity, the two error terms from [U17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/bulk/information.md#2-from-tiles-to-whole-slices) bound precisely the error needed for **separate channels** at this step. Write $V_A,V_B$ for the two enlarged parent restrictions and $Y_A,Y_B$ for the two sets of reconstruction variables, including the frames. The relative entropy of their actual joint distribution against
$$
       \mathcal L(V_A,V_B)\,\mathcal L(Y_A\mid V_A)\,
                              \mathcal L(Y_B\mid V_B)
$$
equals $I(V_A;Y_B\mid V_B)+I(Y_A;V_B,Y_B\mid V_A)$ by the chain rule. U17 bounds these two terms by summing the indicated single-site estimates, revealing sites within a tube in a fixed order. The number of sites at step $i$ is at most $C V_\perp(1+D_i)^4$ since the tubes have bounded physical width. Pins in the opposite tube are distant. The conditional reference kernel uses only the current parent restriction and earlier nearby pins. Each fine restriction is a function of its own parent and reconstruction variables. Pinsker's inequality and projection thus give a one-step $L^1$ comparison with two separate channels.

Compose these channels, adding the one-step $L^1$ errors by contraction, always evaluating the next one-step bound on its true parent law. Enlarging the two final reads to the full level-$h$ lists does not cost anything. We obtain (5) with
$$
 \begin{aligned}
   \varepsilon
     &\le C_B\sqrt{V_\perp}\sum_{i>h}(1+D_i)^{C'}
                                  e^{-c' d_i/b_i^{80}}\\
     &\le C_B\sqrt{V_\perp}
            \exp\left[-\frac{c_B \delta D_h}{(1+\log D_h)^{80}}\right].
 \end{aligned}                                                     \tag{10}
$$
For the second line the exponent at step $i$ is at least $c_B\delta D_h s^{1/4}/(1+\log D_h)^{80}$. Geometric growth of $s$ and the lower bound on $\delta D_h$ absorb the per-step polynomial prices and the sum. There is no exterior-volume factor hidden in the constants. In particular the error estimate never multiplies a fixed coarse per-site error by the number of sites at the final fine cutoff.

## 5. The test with four observed integrals

Set $\delta=1$ and take the first $h$ with $D_h\ge (\log L)^2$. At fixed $L$ take $N$ sufficiently large that $N>h$. The overshoot gives the stated grid size. For each of the four rectangles $V_\perp\le8m_j L^3$, so the error in (10) is smaller than every fixed inverse power of $L$ as $j\to\infty$. Write $R_i$ for the clock length in ticks at each step. Define the sum of the four actual doubling costs
$$
             U_{j,N}=\frac1{m_j}\sum_{i=1}^4 2^{1-i} C_2(R_i).
$$
The exact difference $\Delta^{\rm raw}_{j,N}$ equals this expression with $C_{a_j}(R_4)$ in the final slot. This follows by telescoping raw log partitions, since the volume multiplier up to slot $i$ is $2^{i-1}$ and $8a_j=16m_{j+1}/m_j$. For $a\ge2$, power monotonicity and convexity of $\log Z(t)$ give
$$
           C_2(R)\le C_a(R)\le(2-2/a) C_2(R).
$$
For the latter use the secant through $R,2R$ to lower bound $\log Z(aR)$. Therefore
$$
       U_{j,N}\le\Delta^{\rm raw}_{j,N}
                    \le(2-2/a_j)U_{j,N},\qquad 2-2/a_j\to1 .        \tag{11}
$$

**From the sampled test to the pressure.** Suppose the right side of (3) is finite. On the relevant tails at fixed large $j$, every individual observed cost is at most $C m_j/d_j=O(\log L)$ by nonnegativity, with the constant independent of $j$. This uses the ordered upper limit at each fixed $j$ with slack $1/d_j$. The exponential factor in (6) is then at most a fixed power of $L$. Thus (6) and (10) give $U_{j,N}\le\Delta^{\rm obs}_{j,N}+o(1/d_j)$ in the indicated order. Use (11) to bound the left side of (3) by the right. This is the direction supplying an upper bound for the actual Wilson pressure.

**From the pressure to the sampled test.** Suppose now the left side of (3) is finite. Denote the limiting pressure per physical four-volume above bulk by $p$, the limiting cube log partition by $F(s)=s^4p(s,s,s,s)$, and put $c_j=L_j^4p(\infty,L_j,L_j,L_j)$. With $B_j=L_j^4p(m_jL_j,L_j,L_j,L_j)$ one has
$$
    0\le c_j\le B_j=\sum_{r\ge0}16^{-r}\Delta_{j+r}=O(1/d_j).
$$
The tail vanishes by the one-reference secant bound $B_j=O(L_j^3)$ as in [Dyadic test §1](WILSON_DYADIC_TEST.md#1-recovering-a-bound-on-the-vacuum-term). Convexity of length times pressure with the limiting slope at infinity gives $p(2s,\ldots)\le[p(s,\ldots)+p(\infty,\ldots)]/2$. Iterate in all four coordinates. Each term with at least one infinite argument is at most $p(\infty,s,s,s)$ by monotonicity, so
$$
             F(L_{j+1})\le F(L_j)+15c_j .
$$
In particular $F(L_j)=O((1+\log j)^2)$ in either case. This proof does not use the conclusion of a mass-gap test.

For each rectangle, $Y(\lfloor R_i/8\rfloor)$ is at most the bulk-subtracted log partition at that shorter clock, since the limiting pressure obtained by sending this clock alone to infinity is at least the common bulk. This is already true at finite cutoff. All four physical sides of the shorter shape are at least $L/16$ and its volume is at most $8m_j L^4$. Consequently in the ordered upper limits,
$$
             Y(\lfloor R_i/8\rfloor)\le C m_j F(L/16).
$$
Since $w/R_i\le C/L$, (7) shows that $\overline\Delta_j^{\rm obs}\le\Delta_j+O((1+\log j)^2/L)$. This proves the opposite inequality in (3). If either limsup is infinite the finite-case implications ensure that both are infinite. No bound on an unobserved rare sector has been inferred solely from a total variation approximation.

## 6. A larger grid works even at large pressure cost

For any of the same rectangles and any fixed integer $m\ge2$ one may instead take
$$
         \delta=\frac{1}{L(\log L)^3},\qquad
         D_h\ge L^3(\log L)^{100}
$$
at the first crossing. The observations use $O(V_\perp\delta D_h^4)=L^{14+o(1)}$ links per band. In this case the ordered upper limit satisfies
$$
          \boxed{\displaystyle
             |C_m(R_i)-\mathcal C_m(q_i)|
                         \le C m_j/(\log L)^3 .}                   \tag{12}
$$
Here $q_i$ denotes the newly chosen bands. This also holds for $m=\infty$, giving the Perron-normalized thermal log trace. The estimate does not assume the smallness on either side of (3).

Indeed [A77 and the four-side recursion](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#5-restoring-finite-periods) give $F(L/16)\le C L^2$ on the extracted pressure family. The same shorter-clock comparison gives $Y(\lfloor R_i/8\rfloor)\le C m_j L^2$ in the ordered upper limit. Since $w/R_i\le C\delta/L$ eventually, (7) gives (12) on one side and bounds $\mathcal C_m(q_i)$ by $C' m_j L^2$ on the relevant tails with slack. The exponent in (10) is at least $c L^2(\log L)^{17}$, which dominates that entire cost since $m_j=O((\log L)^2)$. This proves the other side by (6).

For (12) on the **entire** dyadic difference with an additive error $O((\log L)^{-3})$, one may use clocks $m_j=2^{\lceil 2\log_2(j+1)\rceil}$ in place of $(j+1)^2$. Then $a_j$ is an integer, so use $\mathcal C_{a_j}(q_4)$ at the last slot in (2) and apply (12) directly. For the nonintegral clock ratios of §1, (11) is a relative comparison and is used for the scaled test there. It would not by itself imply this unconditional additive accuracy at large pressure cost.

**Finite records.** In (3) the two lists may even be quantized using $L^{3+o(1)}$ bits each. The final positive noise at step $h+1$ has the conditional product density of [D71](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/pins.md#3-a-posterior-at-one-link) given its predictions. The coefficient of the quaternion inner product is at most $C_B(1+\log D_h)^C$ by the same calendar and overshoot bounds. If each observed link changes by chord at most $\eta$, the log of this product changes by at most
$$
               e_*=C_B M(1+\log D_h)^C\eta
$$
for $M$ links in both lists combined. The response bound is uniform in the predictions and thus holds for the marginal density against product Haar by integration. Partition the unit sphere into cells of diameter at most $\eta$, for instance by a grid of side $\eta/2$ in four ambient coordinates. Discard Haar-null cells. Replacing the joint density by its average on each product of cells changes it pointwise a.e. by factors in $[e^{-e_*},e^{e_*}]$. In the nonnegative cycle of $2m$ square roots this changes $\mathcal C_m$ by at most $e_*$, also for $m=\infty$ by passage to the limit. The averaged kernel has exactly the nonzero singular values of the square-root matrix of the bin probabilities, by using normalized cell indicators. Choose $\eta=L^{-5}$ in §5 and $\eta=L^{-16}$ in §6. Both give $e_*\le L^{-2+o(1)}$ and use $O(\log L)$ bits per link.

In these estimates the pressure above bulk and the observations are controlled in the same ordered limits. The law on the retained links still depends on the fine torus. The comparison does not replace that law by a new bare Wilson integral at $D_h$, and the dimension bound on an observation is not a bound on the computational cost of its density. Establishing a sufficiently small value of (2) for the actual laws remains open.

## 7. Finite checks

Run `python3 scripts/wilson_coarse_pressure.py` to reproduce the [record](data/wilson_coarse_pressure.json). The checks use finite reversible positive transfers, actual ring and strip probabilities and independent observation channels. They test the cycle identity, monotonicity, the entropy drop and the secant and telescoping constants. They do not verify the pinned analytic estimates or the pressure rate.
