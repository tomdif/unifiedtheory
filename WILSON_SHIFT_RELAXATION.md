# A mass test by resampling spatial links on the ordinary Wilson cube

31 December 2026 (New York) · Conditional result for review · [One shift](WILSON_ONE_SHIFT.md) · [Prediction on one ring](WILSON_SHIFT_CURVATURE.md) · [Lean](UnifiedTheory/Audit/WilsonShiftRelaxation.lean) · [Checks](scripts/check_wilson_shift_relaxation.py) · [Record](data/wilson_shift_relaxation.json)

The [advancing cut test](WILSON_SHIFT_FLOW.md) uses a separate score for each link. A [rigid permutation bound](WILSON_SHIFT_ALIGNMENT.md#an-estimate-for-17-uniform-in-the-score-normalization) now excludes the small-action shortcut following (17). The [spatial diffusion test](WILSON_SHIFT_SPECTRAL.md) uses one sum of scores.

## 1. A single observable and the physical rate

Use the isotropic $SU(2)$ Wilson reference cube, $L=PD$ ticks on each side, $L\ge8$ even, $P$ the physical period and $D$ ticks per physical unit. Use the actual bare coefficient $\beta$ at that pair of indices. In the following test the probability measure is the **ordinary periodic Wilson law**, including every sector. The only interventions are resamplings of spatial links at individual times. The estimate requires no auxiliary partition bounds or pressure inputs. For the direct average loss test see [§7, equation (15)](#removing-the-constant-loss-in-the-physical-limit). For the open-slab gradient test see [§9, equations (20)–(22)](#9-an-alternative-that-uses-all-spatial-derivatives).

Let $Q$ be the transfer in Perron units, with the gauge projection, $X_i$ the full slice at tick $i$ and $Y=X_0$. Write $H$ for a half-period translation along one spatial axis, $n=L/2$. For $i=1,\ldots,n$ define the score
$$
       w_i(x,y)=\frac{Q^i(x,y)-Q^i(x,Hy)}
                       {Q^i(x,y)+Q^i(x,Hy)},\qquad
                    W_i=w_i(X_i,Y).
$$
Here $Q^i(x,y)$ is the integral kernel. All scalar normalizations cancel. The score is bounded by one and changes sign under the separate half translation of either argument. The two terms are open-slab integrals with specified endpoints. They can be difficult to evaluate. The test does not presume access to eigenvectors.

For a proposed physical energy $m>0$ set $r=\exp(m/D)$, $\ell=\lfloor D\sqrt P\rfloor$, $k=n-\ell$, $\kappa=P^{-1/4}$, taking $P$ sufficiently large for $k\ge1$. Define
$$
   U=\sum_{i=1}^{k}(r-1)r^{i-1}W_i,\qquad
   T=\kappa(r-1)r^{k-1}\sum_{i=k+1}^{n} W_i,\qquad F=U+T.
$$
The first set of weights grows exponentially. All the last $\ell$ weights are equal. This final interval has vanishing relative length. It will be important to keep it. Write $\mathbb E_0$ for ordinary expectation. At each $i$ choose any fixed subset of the spatial links at $i$. Write $\mathcal B_i$ for all links except these and set
$$
 {\cal E}_0(F)=\sum_{i=1}^n\mathbb E_0\operatorname{Var}_0(F\mid\mathcal B_i)
    =\frac12\sum_{i=1}^n\mathbb E_0 |F-F^{(i)}|^2.                   \tag{1}
$$
The superscript means one conditional independent redraw. Each term refers to the original law. One may take the whole slice, a single color of links that share no plaquettes, or an average of the forms over colors. The unused summands of $F$ are unchanged in a redraw.

**Theorem.** Assume the ordered extraction, continuum symmetries and selected reconstruction of [the all-sector shift theorem](WILSON_ONE_SHIFT.md#1-result-and-quantifiers). Suppose there are constants $A>m^2/2$ and $0\le B<\infty$ with
$$
            \boxed{\displaystyle D^2{\cal E}_0(F)\ \ge\
                        A\,\mathbb E_0 F^2-B}                      \tag{2}
$$
at arbitrarily large retained $P$ and, there, arbitrarily late retained $D$. Then the physical mass is at least $m$. A separate test on every function is unnecessary. The uncentered second moment in (2) is intentional. One may replace $B$ by $B_P$ with $\log(1+B_P)=o(P)$. The scaling $D^{-2}$ refers to an auxiliary update rate.

**If the selected mass is less than $m$**, then $\mathbb E_0F^2$ diverges in the ordered limits and
$$
 \boxed{\displaystyle
        \limsup_P\limsup_D D^2\,
             \frac{{\cal E}_0(F)}{\mathbb E_0 F^2}\le\frac{m^2}2.}  \tag{3}
$$
This holds even for the full slice. For zero physical gap it holds at every fixed $m>0$. This gives an explicit family exhibiting arbitrarily slow normalized relaxation in that case. Neither (3) nor the finite estimates below prove the required lower bound (2).

## 2. An auxiliary random closing

Write $V$ for the unitary implementing $H$, $g_i=(I+V)Q^i/2$ and $f_i=(I-V)Q^i/2$. All kernels are real symmetric, $g_i>0$, $|f_i|\le g_i$ and $w_i=f_i/g_i$. On the gauge-invariant cut $V$ commutes with the transfer. Let $Z=\operatorname{Tr}g_L$ and
$$
 \chi=\operatorname{Tr}(VQ^L)/\operatorname{Tr}Q^L,\qquad
 \rho=\frac{1-\chi}{1+\chi}=\|f_n\|_{\rm HS}^2/Z .
$$
As a proof device, insert a half translation independently at the left and right ends of an open ring with the same anchor $Y$ at both ends. More precisely take counting probability on two signs $\sigma,\tau$ **before weighting**, write $Y_+=Y,Y_-=HY$, and give $(\sigma,\tau,Y,X_1,\ldots,X_{L-1})$ density
$$
 \frac{1}{Z}Q(Y_\sigma,X_1)
      \prod_{i=1}^{L-2}Q(X_i,X_{i+1})\,Q(X_{L-1},Y_\tau) .         \tag{4}
$$
Use probability Haar on all cuts. When testing conditional redraws one may restore the temporal links by the Wilson cut formula. All spatial plaquettes at $HY$ have the same total weight as at $Y$. Use $\mathbb E$ without subscript for this auxiliary law. Its sign product has expectation $\rho$ by composition. Thus $2\Pr(\sigma=\tau)=1+\rho$.

Put $W_0=\sigma$, and use the same definition of $W_i$ up to $n+1$. The conditional mean of $\sigma$ given $Y$ and the cuts from $i$ onward, including the final sign, is $W_i$ for $1\le i\le n+1$. This follows by integration of the first $i$ steps. Consequently, for $i\le j$,
$$
       \mathbb E W_i W_j=\xi_j,\qquad
       \xi_i=\mathbb E W_i^2,\qquad
       d_i=\xi_i-\xi_{i+1}=\mathbb E(W_i-W_{i+1})^2\ge0.
$$
The successive differences are mutually orthogonal, as for a reverse martingale. In particular $\xi_0=1$ and $\xi_n=\rho$ since the density of $(X_n,Y)$ is $g_n^2/Z$. These are the [fixed-ring identities](WILSON_SHIFT_CURVATURE.md#1-the-two-closing-laws) at tick resolution. Put $G=\sigma+U$ and $a_i=(r-1)r^{i-1}$ for $1\le i\le k$. Orthogonality gives
$$
   \|G\|_2^2=\sum_{j=0}^{k-1}r^{2j}d_j+r^{2k}\xi_k,\qquad
   \mathbb E U W_n=(r^k-1)\rho,\qquad
             \|U\|_2^2\ge(r^k-1)^2\rho.                           \tag{5}
$$
The expansion uses $1+\sum_{i=1}^j a_i=r^j$. Norms with no subscripts for a law use (4).

## 3. Returning to the ordinary periodic cube

For $1\le i\le j\le n$ the following pointwise-in-the-indices bounds hold
$$
      \frac78\,\xi_j\le (1+\rho)\,\mathbb E_0 W_i W_j\le 2\,\xi_j.
                                                                    \tag{6}
$$
For the lower bound, conditioning on $\sigma=\tau$ gives precisely the ordinary expectation of the product. When both signs are negative, change $Y$ to $HY$ and use the oddness of both factors. In particular $2\Pr(\sigma=\tau)=1+\rho$. Hence
$$
 (1+\rho)\mathbb E_0 W_iW_j
       =\xi_j+\mathbb E[\sigma\tau W_iW_j]
       =\xi_j+\mathbb E[W_i^2 W_j W_n].
$$
In the last equality first average $\sigma$ given the tail starting at $i$. Then average $\tau$ given $Y$ and the initial segment through $n$. Its conditional mean is $W_n$ by symmetry of the two arms. The correction need not be treated as positive. For $0\le p\le1$ and real $w,z$ one has
$$
       p w z\ \ge\ (wz-z^2)/2-w^2/8.
$$
After multiplication by eight the difference is $p(w+2z)^2+(1-p)(w-2z)^2$. Apply this with $p=W_i^2$, $w=W_j$, $z=W_n$ and use $\mathbb E W_j W_n=\mathbb E W_n^2$. Cauchy–Schwarz bounds the absolute correction by $\sqrt{\xi_j\xi_n}\le\xi_j$. This proves (6), including the diagonal. Nonnegative coefficients now give
$$
       \frac78\|F\|_2^2\ \le\ (1+\rho)\mathbb E_0 F^2
                         \ \le\ 2\|F\|_2^2.                        \tag{7}
$$
This step compares **uncentered** products. The scores can have a nonzero mean under the ordinary law.

Put $p=1+\rho$, $X=(p\mathbb E_0 F^2)^{1/2}$, $Z_*=r^k\sqrt\rho$, $Y_*=\|G\|_2$. The nonnegative cross terms in (6) give $X^2\ge p\mathbb E_0 U^2$ and $X^2\ge(7/8)\|T\|_2^2$. By (5), its analogue for $T$ and $\xi_n=\rho$,
$$
  Z_*\le \delta X,\qquad
  \delta=\sqrt{8/7}\,\frac{r}{\kappa\ell(r-1)}=O_m(P^{-1/4}).        \tag{8}
$$
Indeed $\mathbb E T W_n=\kappa\ell(r-1)r^{k-1}\rho$. The bound also holds if $\rho=0$. Next, averaging the final sign given the first half of the ring gives
$$
  X^2\ge \mathbb E[(1+\sigma W_n)U^2]
         \ge\|U\|_2^2-Z_*\|U\|_2.
$$
Use $|U|\le r^k-1$ and Cauchy–Schwarz. Thus $Y_*\le 1+\|U\|_2\le1+X+Z_*$. The first part alone would only give $Z_*=O(X)$ in this step. The sum over the last $\ell$ times makes the cost negligible.

## 4. A finite inequality from the two neighbors

In the ordinary law the error in predicting $W_i$ from the other cuts bounds its conditional variance in (1) from above. For $i\le k$ use the predictor $lW_{i-1}+hW_{i+1}$ with ordinary $W_0=1$. Lift its error to the auxiliary law by putting $W_0=\sigma$ there. Write
$$
     l=\frac1{1+r^2},\quad h=\frac{r^2}{1+r^2},\quad
     \lambda=\frac{(r-1)^2}{1+r^2},\quad
     R_i=W_i-lW_{i-1}-hW_{i+1}.
$$
On $\sigma=\tau$ this error agrees up to a common sign with the ordinary error, including at $i=1$. Averaging $\tau$ last, using $k+1\le n$, gives
$$
    p\,{\cal E}_0(U)
       \le \sum_{i=1}^{k}a_i^2\,\mathbb E[(1+\sigma W_n) R_i^2].
                                                                    \tag{9}
$$
Directly dropping the disagreement sector in a nonnegative expectation would cost a factor of two. Equation (9) retains the sign correction.

The crucial sums are
$$
      \sum_{i=1}^k a_i^2\mathbb E R_i^2\le\lambda Y_*^2,\qquad
      \sum_{i=1}^k a_i^2\mathbb E[W_n^2 R_i^2]\le\lambda Z_*^2.     \tag{10}
$$
For the first, $R_i=-l(W_{i-1}-W_i)+h(W_i-W_{i+1})$. Orthogonality gives the expected square $l^2d_{i-1}+h^2d_i$. Collecting equal increments gives the exact sum
$$
 \lambda\left(Y_*^2-hd_0-r^{2k}(l\xi_k+h\xi_{k+1})\right).
$$
The coefficient on every interior $d_j$ is $\lambda r^{2j}$, the minimum for constant predictor weights summing to one, since $(1-t)^2+r^2 t^2=h+(1+r^2)(t-l)^2$. The two endpoint coefficients are smaller. For the second bound the same orthogonality holds under the weight $W_n^2$, which lies in every later tail used in this calculation. Bound the coefficients by $\lambda r^{2k}$ and use
$$
   \sum_{j=0}^{k}\mathbb E W_n^2(W_j-W_{j+1})^2
       =\mathbb E W_n^2(1-W_{k+1}^2)\le\rho.
$$
Cauchy–Schwarz applied to (9) thus gives $p{\cal E}_0(U)\le\lambda(Y_*^2+Z_*Y_*)$.

For $i>k$ predict by $W_{i-1}$ alone. Keeping the factor two here gives
$$
  p\,{\cal E}_0(T)
   \le 2\kappa^2(r-1)^2r^{2k-2}\sum_{i=k+1}^n d_{i-1}
   \le 4\kappa^2\lambda Y_*^2.
$$
Use $r\ge1$ and (5). Each block alters just one term, so $\mathcal E_0(F)={\cal E}_0(U)+{\cal E}_0(T)$. No redraw acts on the anchor $Y$. We have proved
$$
 \boxed{\displaystyle
     p\,{\cal E}_0(F)
         \le\lambda(1+4\kappa^2)\left[1+(1+2\delta)X\right]^2.}    \tag{11}
$$
The same argument applies to an average over several possible blocks per time. An unnormalized sum over all individual link variances on one slice could be much larger. That replacement is not justified by this proof.

## 5. Selection and the inverse test

The normalized constants in (11) satisfy $D^2\lambda\to m^2/2$, $\delta=O_m(P^{-1/4})$ and $\kappa\to0$. Under (2) with possibly varying $B_P$,
$$
     A X^2 \le D^2\lambda (1+4\kappa^2)[1+(1+2\delta)X]^2+2 B_P .
$$
For all sufficiently large retained $P$ and then all sufficiently late successful meshes the coefficient of $X^2$ on the right is strictly smaller than $A$ by a fixed amount. Absorb the linear term to get $X^2\le C(1+B_P)$. Using (8) then yields
$$
  1-\chi=\frac{2\rho}{1+\rho}
      \le C_m(1+B_P)P^{-1/2}e^{-mP+2m\sqrt P}.                    \tag{12}
$$
Here $C_m$ may also depend on the strict margin in (2). The deficit therefore has exponential rate at least $m$ on these indices. Apply [the single-shift result](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) with $J=I$ and the half-period displacement. The auxiliary law (4) and the ordinary reference use exactly the same coefficient. All statements about the selected physical theory use the hypotheses in §1.

Conversely, if the selected mass is below $m$, take $m'$ strictly between them. Then eventually $1-\chi>e^{-m'P}$ by the necessary profile of the same shift theorem. Since $\rho\ge(1-\chi)/2$, (8) forces $X^2\ge c_m\sqrt P\,e^{(m-m')P-2m\sqrt P}$. Divide (11) by $X^2$ and take the ordered upper limits. This proves (3).

## 6. A test made of individual Wilson scores

Here is a sufficient lower bound in which the Wilson action enters explicitly. For a given $i$ and a spatial direction, take links of that direction whose origins have fixed parity of the sum of the other two spatial coordinates. Since $L$ is even these six colors partition the spatial slice and no face contains distinct members of one color. Choose a color $I$ and condition on all links outside this set at $i$. One may order the links in $I$ arbitrarily and reveal them successively. Let $\mathcal R_{i,j}$ contain the outside and the first $j-1$ links of that order. The independence under conditioning on the outside is exact, including the two neighboring time steps. A link $x$ has density on unit quaternions proportional to
$$
                  \exp(\beta\, x\cdot A),\qquad |A|\le6
$$
where $A$ is the sum of the oriented staples from the six incident faces. All of $A$ is known before the reveal. Let $D_x$ be the three orthonormal infinitesimal right rotations on this link and put
$$
 {\cal J}_{i,I}=\sum_j \mathbb E_0\left|
       \mathbb E_0[D_{x_j} W_i\mid\mathcal R_{i,j}]
                                   \right|^2 .
$$
Then
$$
 \boxed{\displaystyle
       {\cal J}_{i,I}
        \le 6\beta\,\mathbb E_0\operatorname{Var}_0(W_i\mid\mathcal B_{i,I}) .}  \tag{13}
$$
Indeed let $s_x$ be the three-vector of derivatives of the log conditional density. Haar integration by parts, with the other links held fixed, yields mean zero and $\mathbb E[s_x s_x^\top\mid\mathcal R_{i,j}]=c_x I_3$ with $c_x=\beta\mathbb E[x\cdot A\mid\mathcal R_{i,j}]\le6\beta$. Apply the second derivative in any fixed direction, for which the second derivative of $x$ along the rotation equals minus the squared speed times $x$. Polarization gives the matrix identity. The fresh score has conditional covariance with $W_i$ equal to $-\mathbb E_0[D_x W_i\mid\mathcal R_{i,j}]$. This covariance uses only the increment in the predictor of $W_i$ when $x$ is revealed. Conditional Cauchy–Schwarz in its direction bounds the squared covariance by $c_x$ times the conditional second moment of that increment. Sum the orthogonal increments. All derivatives exist at each fixed cutoff by positivity and smoothness of the kernels.

Let $b_i$ denote the coefficients of $F$ in §1. With one chosen color per time, (2) follows if
$$
       \frac{D^2}{6\beta}\sum_i b_i^2 {\cal J}_{i,I}
                         \ge A\mathbb E_0 F^2-B,\qquad A>m^2/2.
$$
There is no spatial-volume divisor on the sum of these squared scores. Each slot uses only information available **before** its reveal. Arbitrarily including the other unrevealed links in each conditioning could count the same fluctuation many times. One can optimize the order at every time. Averaging over all six colors is also valid, with the same average on both sides of (13). This is a concrete local obstruction if the mass vanishes, by (3).

## 7. A parameter-free alternative on the ordinary measure

One can avoid choosing a proposed mass and avoid measuring any correlations between distinct scores. Write $v_i=\mathbb E_0W_i^2$ and let $d$ now denote a positive integer spacing with $2d\le n$. For each $d\le i\le n-d$ let $\mathcal A_i$ be information that includes $Y,X_{i-d},X_{i+d}$ and define
$$
  q_i=\frac{\mathbb E_0\operatorname{Var}_0(W_i\mid\mathcal A_i)}{v_i}.
$$
For example use the exterior of the open time strip $(i-d,i+d)$, including both end cuts. For $d=1$ one may instead use any block from (1) and condition on its entire complement. Thus $q_i$ measures the fraction of the score's **second moment** lost under a conditional redraw. Use $q_i=0$ for a zero denominator.

At every finite cube,
$$
     \boxed{\displaystyle
      \rho\le \exp\left(-\frac2d\sum_{i=d}^{n-d}
                              \operatorname{artanh}(7q_i/16)\right).} \tag{14}
$$
In particular, setting $d=1$, **any** positive cofinal lower bound $c$ on
$$
               \frac{D}{n-1}\sum_{i=1}^{n-1}q_i
$$
implies a selected mass at least $7c/16$. Setting $d=D$, a positive cofinal bound $c$ on the ordinary average over $D\le i\le n-D$ yields mass at least $\operatorname{artanh}(7c/16)$. These are direct consequences of convexity, $\operatorname{artanh}(x)\ge x$, $n=PD/2$ and $1-\chi\le2\rho$. Each limit is on the retained extraction. No pressure bound, change of the bare coefficient or selection of a second spatial geometry occurs.

**Proof.** Suppose $\rho>0$, since otherwise the assertion holds directly. In (5) the sequence $\xi_i$ is nonincreasing and $\xi_i\ge\rho$ up to $n$. Predict using a convex combination of the two neighbors, with $W_0=1$ in the ordinary law. In the auxiliary law the two residuals $W_i-W_{i-d}$ and $W_i-W_{i+d}$ are orthogonal. As in (9), the unnormalized ordinary error is no larger than twice the auxiliary error. Minimize the auxiliary error over the coefficient. If either increment vanishes the ordinary loss is zero. Otherwise (6) gives
$$
 \frac7{16}q_i\le
  \frac{(\xi_{i-d}-\xi_i)(\xi_i-\xi_{i+d})}
       {\xi_i(\xi_{i-d}-\xi_{i+d})}
   =\frac{(1-u)(1-v)}{1-uv}
   \le\frac{1-\sqrt{uv}}{1+\sqrt{uv}},
 \quad u=\frac{\xi_i}{\xi_{i-d}},\quad v=\frac{\xi_{i+d}}{\xi_i}.
$$
The final inequality is $u+v\ge2\sqrt{uv}$. Applying the increasing inverse hyperbolic tangent gives an upper bound of $\frac14\log(\xi_{i-d}/\xi_{i+d})$. Each adjacent log decrement occurs at most $2d$ times. Sum and use $\xi_0=1$ to obtain (14).

### Removing the constant loss in the physical limit

In fact, the two mass conclusions just after (14) improve to
$$
 \boxed{\displaystyle
 \begin{array}{ll}
 d=1:\quad &m_{\rm phys}\ \ge\ \limsup_P\limsup_D D\,\overline q,\\
 d=D:\quad &m_{\rm phys}\ \ge\
         \operatorname{artanh}\!\left(\limsup_P\limsup_D\overline q\right),
 \end{array}}                                                       \tag{15}
$$
where $N=n-2d+1$, $\overline q=N^{-1}\sum_{i=d}^{n-d}q_i$ and all indices are retained. The inverse hyperbolic tangent at one denotes the limit, so the assertion in that case is a lower bound at every finite rate. The argument uses a bound on the **sum** of the errors made when returning to the periodic cube.

For $\rho>0$, denote the middle fraction in the proof of (14) by $t_i$. Equivalently $t_i$ is the minimum auxiliary squared prediction error divided by $\xi_i$. Set it to zero when one of the two decrements is zero. Write $R_i$ for the corresponding residual with spacing $d$. Put
$$
 \begin{gathered}
 \omega_j=\mathbb E[W_n^2 W_j^2],\quad
 b_i=\frac{\omega_{i-d}-\omega_{i+d}}{\rho},\qquad
 u_i=\frac{\rho}{\xi_i},\qquad M_i=\frac{p v_i}{\xi_i},\\
 Q_*=\sum_i q_i,\qquad T_*=\sum_i t_i.
 \end{gathered}
$$
Since $W_n^2$ is measurable in every later tail used in the orthogonality argument through time $n$, $\omega_j$ decreases from $\rho$. In particular
$$
 \frac{\mathbb E W_n^2 R_i^2}{\xi_i}\le b_i,\qquad
 \sum_i b_i\le2d.
$$
Indeed each of the two weighted orthogonal increments has a coefficient of magnitude at most one, and $\xi_i\ge\rho$. The sum counts each decrement at most $2d$ times. The denominator errors obey a second budget. By (14)'s pointwise proof $7q_i\le16t_i$ and $t_i\le1-\xi_{i+d}/\xi_i$. Thus
$$
       7q_i u_i\ \le\ 16(u_{i+d}-u_i),\qquad
       7\sum_i q_i u_i\ \le\ 16d.
$$
The first inequality follows from $1-z\le z^{-1}-1$ for $0<z\le1$. The second follows by telescoping in each residue class, using $u_j=\rho/\xi_j\le1$ through $n$.

For any $\epsilon>0$, apply $vw\le\epsilon v^2+w^2/(4\epsilon)$ to the two agreement errors. From the diagonal of (6) before estimation, $M_i=1+\mathbb E[W_i^3W_n]/\xi_i$. From the squared error as in (9), $q_i M_i\le\mathbb E[(1+\sigma W_n)R_i^2]/\xi_i$. Hence
$$
     M_i\ge1-\epsilon-u_i/(4\epsilon),\qquad
     q_i M_i\le (1+\epsilon)t_i+b_i/(4\epsilon).
$$
Use $W_i^4\le1$ in the first error. Combining both and summing gives
$$
  28\epsilon\left((1-\epsilon)Q_*-(1+\epsilon)T_*\right)\le30d.
$$
In particular $7(Q_*-T_*)_+^2\le30d(Q_*+T_*)$, by choosing $\epsilon=(Q_*-T_*)/[2(Q_*+T_*)]$ when $Q_*>T_*$.

The same finite argument as for (14) now gives
$$
     \frac{-\log\rho}{P}\ \ge\
     \frac{2N}{dP}\operatorname{artanh}(T_*/N),\qquad
     \frac{T_*}N\ \ge\
       \frac{1-\epsilon}{1+\epsilon}\overline q
           -\frac{15d}{14\epsilon(1+\epsilon)N}.                    \tag{16}
$$
For the first inequality use convexity on the $\operatorname{artanh}(t_i)$. Set $\epsilon=P^{-1/2}$. For $d=1$ the last additive loss is $O(P^{-1/2})$ **after multiplying by $D$** and $2N/(DP)\to1$. Use $\operatorname{artanh}(t)\ge t$. For $d=D$ the loss is $O(P^{-1/2})$ as written and $2N/(dP)\to1$. Pass along cofinal indices realizing any strict lower target in (15). Since $1-\chi\le 2\rho$, the factor two costs at most $(\log 2)/P$. Indices with $\rho=0$ already have zero deficit. Apply the same [selection theorem](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) and let the target increase to the stated bound. In particular this reasoning never requires an a priori rate of decrease of $\rho$.

## 8. A finite lower bound from the Wilson plaquettes

Take $d=1$ in §7. Hold all links outside the spatial slice $X_i$ fixed, including both sets of time links. Let $T_i$ act on this slice by $H$, leaving everything else unchanged. Let $\Delta_i$ be the change of the log Wilson weight under $T_i$. Then
$$
       q_i\ \ge\
       \frac{\mathbb E_0[W_i^2 \operatorname{sech}^2(\Delta_i/2)]}
            {\mathbb E_0 W_i^2}
       \ \ge\ \operatorname{sech}^2(6\beta L^3)                       \tag{17}
$$
for $v_i>0$. To prove this, further condition on the unordered orbit of $X_i$ under $T_i$. The reference Haar measure is invariant. The probabilities of the two representatives have ratio $e^{\Delta_i}$ and the scores are opposites. The conditional variance on the orbit is exactly $W_i^2\operatorname{sech}^2(\Delta_i/2)$. A fixed point has zero score. Extra conditioning can only decrease the mean conditional variance. Spatial plaquettes contribute no net change. There are $6L^3$ incident temporal faces and the normalized real trace changes by at most two per face, proving the last bound. No regularity of a continuum field is used.

For instance set $u_i(B)=\mathbb E_0[W_i^2\mathbf1_{\{|\Delta_i|\le B\}}]/v_i$. Uniform positive cofinal lower limit of $D$ times the average of $u_i(B)$ for some fixed $B$ suffices for a positive mass by (14). The elementary worst-case lower bound in (17) is exponentially small in spatial volume and gives no such estimate. A direct half-box permutation may be expensive even in a massive system. The color test (13) and the [paired local transports](WILSON_SHIFT_TRANSPORT.md) allow a different use of the action.

### A single random spatial link

There is a different lower bound with no exponential loss in volume. For each $1\le i<n$ choose a spatial link $e$ at time $i$, let $I(e)$ be its color and write $S=L^3$. In the slab integral $Q^i(X_i,y)$ denote by $T_{i,e}(y)$ the conditional mean of the three derivatives of the normalized real trace of the single inward temporal face at $e$, under the endpoint rotations of §6. Both end cuts are fixed. The vector has norm at most one, by orthonormality in the quaternion tangent space. Put
$$
 \begin{aligned}
    R_{i,e}&=(1-W_i^2)\big(T_{i,e}(Y)-T_{i,e}(HY)\big),\\
    \Gamma&=\frac1{(n-1)3S}\sum_{i=1}^{n-1}\sum_{e}
       \frac{\mathbb E_0|\mathbb E_0[R_{i,e}\mid
                            \mathcal B_{i,I(e)}]|^2}{v_i}.
 \end{aligned}
$$
Use zero at a vanishing denominator. The derivative of the log ratio of the two slab kernels receives no term from the fixed spatial half-weight, which cancels. Differentiating the remaining positive compact integral gives the inward face contribution, including integration over temporal links. Hence $D_e W_i=\beta R_{i,e}/2$.

Use (13) for each color with the outside alone in the inner conditioning. This only decreases the squared predictor norms by orthogonal projection. The entire-slice redraw loss dominates the average of the six color losses, by conditioning. Therefore the $d=1$ quantities in (14), taking $\mathcal A_i$ to be the complement of the spatial slice, satisfy
$$
 \frac1{n-1}\sum_i q_i\ \ge\ \frac{\beta S}{48}\,\Gamma.
$$
The factor is $3S$ slots divided by $6$ colors, $6\beta$ from the score variance, and the derivative conversion factor $\beta^2/4$. By (15), the selected mass consequently satisfies
$$
 \boxed{\displaystyle
 m_{\rm phys}\ \ge\
        \frac1{48}\limsup_P\limsup_D\ \beta D L^3\,\Gamma.}         \tag{18}
$$
A zero gap would force this scaled mean to vanish on the retained extraction. A strictly positive lower bound is open. The target is an average over **one** time and **one** link of a relative squared conditional mean. The feature being predicted still depends on both entire cut records. Dropping the conditioning, replacing the conditional square by the conditional expectation of the square, or assuming independence across times is not part of (18).

### Measuring a correlation instead of slab derivatives

Equation (18) also admits a correlation test. Draw $i,e$ uniformly and independently of the ordinary field over the index set in $\Gamma$. Denote joint expectation by $\mathbb E_*$. Use the ordinary conditional link score $s_{i,e}$ from §6 and a square-integrable real three-vector $A_{i,e}$ measurable outside the entire color $I(e)$. For $\beta>0$,
$$
 \boxed{\displaystyle
  \Gamma=\frac4{\beta^2}\sup_{A:\,\mathbb E_*|A|^2>0}
  \frac{\big(\mathbb E_*[(W_i/\sqrt{v_i})\,s_{i,e}\cdot A_{i,e}]\big)^2}
       {\mathbb E_*|A|^2}.}                                          \tag{19}
$$
Use zero for a normalized score with $v_i=0$. Indeed the link integration by parts in (13) identifies the numerator before squaring with $-\beta/2$ times the pairing of $A$ with the conditional mean of $R_{i,e}/\sqrt{v_i}$ given the indices and the outside. The squared norm of that mean is $\Gamma$, so Cauchy–Schwarz is sharp. At any fixed cutoff a zero $v_i$ implies $W_i$ is identically zero by full support and continuity. A zero projected vector gives a zero supremum.

Thus a single family of unit-norm predictors with absolute correlation in (19) at least $c\sqrt{\beta/(DL^3)}$ on cofinal cubes implies $m_{\rm phys}\ge c^2/12$. The predictors can use the anchor and all other times. They cannot read the sampled color at time $i$. Both the link score and the outer measure are now ordinary Wilson quantities. Computing $W_i$ still involves a ratio of two slab integrals. The lower bound on the correlation has yet to be established.

## 9. An alternative that uses all spatial derivatives

The predictor in (19) can lose signal by cancellation. There is a different tradeoff that uses the full gradient and the cost of taking one more derivative. It gives a criterion directly in terms of open-slab plaquette means.

At each time $1\le i<n$ take the conditional density $p_i$ of **all** spatial links there given the other links, including all temporal links. Let $D_j$ range over the three right rotations on every spatial link in the slice. In this section $\nabla$ and $\Delta=\sum_j D_j^2$ act on just that slice. Put
$$
   a=\nabla\log p_i,\qquad {\cal L}_i=\Delta+a\cdot\nabla,\qquad
   [f]=\frac1{n-1}\sum_{i=1}^{n-1}\frac{\mathbb E_0 f_i}{v_i}.
$$
Omit terms with zero denominator, retaining the divisor $n-1$. Define
$$
   G_1=[|\nabla W_i|^2],\qquad
   G_2=[|{\cal L}_i W_i|^2],\qquad
   H_2=\left[\sum_{j,k}|D_jD_k W_i|^2\right].
$$
At finite cutoff, for the full-slice redraw,
$$
   \boxed{\displaystyle
   \overline q\ \ge\ \frac{G_1^2}{G_2}
       \ge\ \frac{G_1^2}{H_2+18\beta G_1}.}                       \tag{20}
$$
Use zero for a zero-over-zero expression. In particular, (15) gives $m_{\rm phys}\ge\limsup_P\limsup_D D\,G_1^2/G_2$. For example, at positive $\beta$, simultaneous estimates $D G_1\ge c\beta$ and $H_2\le C\beta G_1$ with $c>0$ on cofinal cubes suffice for $m_{\rm phys}\ge c/(C+18)$. These estimates remain open.

**First inequality.** Conditional integration by parts gives $-\mathbb E_0 W_i{\cal L}_i W_i=\mathbb E_0|\nabla W_i|^2$. Also $\mathcal L_i W_i$ has conditional mean zero given the exterior. Subtract the conditional prediction of $W_i$ in the first product. Cauchy–Schwarz over both field and time gives $G_1^2\le\overline q G_2$.

**Second inequality.** At fixed exterior, abbreviate conditional integration by angle brackets. For any smooth real $f$,
$$
 \left\langle({\cal L}_i f)^2\right\rangle
  =\left\langle
      \sum_{j,k}(D_jD_k f)^2
       -\sum_{j,k} (D_k f)(D_j f)D_kD_j\log p_i
    \right\rangle.                                                \tag{21}
$$
Integrate once to obtain $-\sum_k\langle D_k f\,D_k{\cal L}_i f\rangle$. The Laplacian commutes with every $D_k$. Indeed the structure constants of the orthonormal quaternion frame are fully antisymmetric within each link and zero between links. In commuting $D_k$ past the drift, the term $\sum_{k,j}D_k f\,a_j[D_k,D_j]f$ vanishes by the same antisymmetry. Integrate the remaining $\mathcal L_i D_k f$ term by parts. The ordered second derivatives in (21) include the antisymmetric part.

The negative quadratic form of the second derivatives of $\log p_i$ is bounded above by $18\beta$ times the squared norm. Hold a real direction fixed with link speeds $|b_e|$ and follow the simultaneous rotations. The absolute second derivative of the normalized trace of one face is at most $(\sum_{e\ {\rm varied\ in\ face}} |b_e|)^2$ by the product rule and unit quaternion multiplication, including inverses. A spatial face counts at most four times the sum of its four squared speeds and each link has four such faces. Two temporal faces have only that one moving link. This gives $4\cdot4+2=18$ with no spatial-volume factor. Insert this estimate in (21) and average. This is an **upper** bound on the action Hessian. No uniform lower curvature estimate was used.

### Computing the first ratio in (20)

Remove the common terminal spatial half-weight from each $Q^i(X_i,y)$, writing the remaining positive kernel as $K_y$. Take $y=Y,HY$ and label the two quantities by $+,-$. Write $p_e^{\rm in}$ for the normalized trace of the inward temporal plaquette touching spatial link $e$ on the terminal slice. In the corresponding open slab let
$$
 B_\pm=\nabla\log K_\pm=\beta(T_{i,e}(Y_\pm))_e,\qquad
 C_\pm=\frac{\Delta K_\pm}{K_\pm}
   =\sum_e\mathbb E_\pm\!\left[
     \beta^2(1-(p_e^{\rm in})^2)-3\beta p_e^{\rm in}\right].
$$
Here $Y_+=Y,\ Y_-=HY$. In one fixed open path the trace is a linear coordinate of a unit quaternion. Its squared gradient is $1-(p_e^{\rm in})^2$ and its Laplacian is $-3p_e^{\rm in}$. After removal of the spatial weight that face is the only dependence on $e$. Differentiation under the compact integral proves the formulas.

With $B=((1+W_i)B_++(1-W_i)B_-)/2$ the quotient rule gives
$$
 \nabla W_i=\tfrac12(1-W_i^2)(B_+-B_-),\qquad
 {\cal L}_i W_i=
   \tfrac12(1-W_i^2)(C_+-C_-)+(a-2B)\cdot\nabla W_i.               \tag{22}
$$
For the second formula apply $\Delta$ to $(K_++K_-)W_i=K_+-K_-$. Thus evaluating $G_2$ needs sums of **single-face** means, including means of squares, together with the ordinary six-face link scores and the two slab weights. No Hessian matrix or optimization over predictors is needed for the first ratio. The square in $G_2$ must be taken **after** combining the terms of (22). A bound by the squared absolute sum of all plaquettes can introduce a large volume loss.

## 10. Checks and scope

~~~sh
python3 -B -W error scripts/check_wilson_shift_relaxation.py | diff -u data/wilson_shift_relaxation.json -
python3 -B -W error scripts/check_wilson_shift_relaxation.py --lean
~~~

The [exact checker](scripts/check_wilson_shift_relaxation.py) computes ordinary two-time products by transfer composition, resamples using the conditional probabilities between two specified neighbors, and compares against full path enumeration for three two-state examples. In particular it tests the agreement correction, the neighbor error formula, the endpoint subtraction, the weighted cost bound and both (14) and the aggregate correction in (16) for all spacings up to half the tested interval. The record covers 29 profiles, 3,072 full paths, 1,466 conditional redraw calculations, 70 products and 70 checks of the aggregate error. The scalar algebra in [Lean](UnifiedTheory/Audit/WilsonShiftRelaxation.lean) includes the geometric profile telescope, the pointwise and averaged comparison, the two-neighbor optimization and product inequalities, and the loss summation and optimization preceding (16). See [the axiom queries](scripts/CheckWilsonShiftRelaxation.lean). The probability and continuum arguments are written proofs for review.

For (21) the checker compares 50 exact coefficients of the unnormalized integral on one quaternion link with a linear reading, for directions parallel and perpendicular to the staple. For (22) it checks 594 gradient components and 54 generator evaluations on synthetic positive mixtures of paths with unit trace coordinates. These are algebra checks at fixed endpoints. They give no information on the distribution of the paths at increasing volume.

Two diagnostics use a $\mathbb Z/2$ Wilson transfer at spatial sizes $2,1,1$, time length 16. The two one-link spectator loops at each site are spins. Temporal links cancel from their time plaquettes, and the remaining longitudinal holonomy sector is fixed by the shift and factors out. Each spectator contributes two spatial plaquettes per slice and two temporal plaquettes per step. This gives the 16-state kernel in the checker, up to an overall constant. These degenerate rectangles are finite tests of the formulas. The measured ratios do not establish (2) on refining $SU(2)$ cubes. Both the uniform dynamical estimate and the full existence and mass-gap problem remain open.
