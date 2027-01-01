# A nonnegative one-link integral for the Wilson trace ratio

23 December 2026 · Proof for review · [Wall derivatives](WILSON_SLICE_DETECTOR.md) · [Earlier comparison by affinities](WILSON_LINK_REVEAL.md#10-a-direct-bound-on-the-purity-shortfall) · [Physical size test](WILSON_SMALL_EXIT.md#1-a-test-with-no-fitted-effective-action)

Use the ordinary four-dimensional $SU(2)$ Wilson action at coefficient $b\ge0$, spatial sides at least three and time period $s\ge3$. Write $Z_s=\operatorname{Tr}T^s$, $m$ for the number of positive spatial links in one slice, and
$$
       H=2\log Z_s-\log Z_{2s}.
$$
The following calculation gives a sufficient estimate involving **one spatial link on each of two opposite cuts**. All the covariances in it are nonnegative. The test needs neither an effective action fit nor a lower bound on the overlap of an observable with the first excited state.

## 1. What to estimate

Fix an order of the $m$ links. At step $j$ use the following procedure.

1. On a period-$s$ ring draw the prefix $p$ of the first $j-1$ links in the cut at time zero and the next link $x$. Use its ordinary Wilson law.
2. Given $x$, draw $w\in S^3$ with Haar density $e^{r w\cdot x}/w_r$, where $w_r=\int e^{r w\cdot x}\,dw$ and $r\ge0$.
3. Use a period-$2s$ ring. At both times $0,s$ fix the prefix to the same $p$ and multiply the density by $e^{r w\cdot(X+X')}$, where $X,X'$ are the two copies of link $j$. Set
$$
 C_j(p,rw)=\mathbb E[X\cdot X']-|\mathbb E X|^2 .
$$
This is a sum of four component covariances in the last, normalized law. Write $A_j(p,rw)$ for the period-$s$ partition function with the prefix fixed and the one factor $e^{r w\cdot X}$, and $B_j(p,rw)$ for the corresponding period-$2s$ partition function of step 3. Use densities with respect to product probability Haar for the fixed variables. Put $h_j=\sqrt{B_j}/A_j$.

Define $f(r)=r^3w_r^2$ and
$$
         k_R(r)=f(r)\int_r^R\frac{dt}{f(t)},\quad 0<r\le R\le\infty .
$$
We prove $0<h_j\le1$, $0\le C_j\le1$, $0\le k_R(r)\le\min(r/2,1/2)$ and the exact identities
$$
 \boxed{\displaystyle
    1-e^{-H/2}=\sum_{j=1}^m\int_0^\infty
           k_\infty(r)\,\mathbb E_{p,w}[h_j C_j]\,dr ,}                \tag{1}
$$
$$
 \boxed{\displaystyle
    H/2=\sum_{j=1}^m\int_0^\infty
           k_\infty(r)\,\mathbb E_{p,w}
        [ C_j-|\mathbb E_{2s} X-\mathbb E_s X|^2 ]\,dr .}              \tag{2}
$$
The two inner means use the same records and fields. In particular the simpler sum with just $C_j$ bounds $H/2$ from above. An initial spanning tree costs zero. The prefix dependence is essential.

The finite version below for even $s$ uses only
$$
       J_R=\sum_{j=1}^m\int_0^R k_R(r)\,\mathbb E_{p,w} C_j\,dr .        \tag{3}
$$
For $b=O(\log m)$, an arbitrarily small fixed error and a multiplicative loss arbitrarily close to one, $R=O(\log^2 m\,(1+\log\log m)^2)$ suffices. No power of the number of links is required in the field strength. The upper estimate on (3) along an actual refining trajectory is open.

## 2. The radial equation

Write $K_s(W,W')$ for the strictly positive kernel of $T^s$ from the [transfer calculation](WILSON_SLICE_DETECTOR.md#2-transfer-identity). Given $p$ and $x$ integrate the unobserved part of $W$ to form the positive trace-class operator
$$
      L(x)=\int_{\text{rest}} |T^{s/2}\delta_W\rangle
                     \langle T^{s/2}\delta_W|\,dW_{\rm rest}.
$$
The notation denotes vectors with coordinates $\lambda_i^{s/2}\phi_i(W)$ in a real eigenbasis, of squared norm $K_s(W,W)$ and cross inner product $K_s(W,W')$ by the continuous positive kernel theorem. For even $s$ they are ordinary kernel columns. The whole operator may be divided by $A_j(p,0)$ if the two partition functions below are divided by its first and second powers respectively.

Suppress $p,j$, put $M(y)=\int e^{y\cdot x}L(x)\,dx$ for real $y\in\mathbb R^4$, and abbreviate $A=A_j$, $B=B_j$, $G=\sqrt B$. Direct gluing gives
$$
       A(y)=\operatorname{Tr}M(y),\qquad B(y)=\|M(y)\|_{\rm HS}^2 .
$$
Thus $0<G\le A$. The joint weight of $x,x'$ on the doubled ring is proportional to $e^{y\cdot(x+x')}\langle L(x),L(x')\rangle_{\rm HS}$. For each component the covariance is $\|\partial_i M-\mathbb E_{2s} X_i\,M\|_{\rm HS}^2/B$. This proves nonnegativity, and $C\le1$ follows from unit length.

Since $\Delta M=M$ and $\nabla\log G=\mathbb E_{2s}X$,
$$
  (\Delta-1)G=C G,\qquad
  (\Delta-1)[A\log(A/G)]=A(|\nabla\log A-\nabla\log G|^2-C).             \tag{4}
$$
For the first identity take the Laplacian of the norm in the real Hilbert space. For the second use $\Delta A=A$ and differentiate, with $\nabla\log A=\mathbb E_s X$.

For any smooth scalar $D$ let $\bar D(r)$ denote its average over $rw$. As $w_r$ solves $w_r''+(3/r)w_r'=w_r$, one has
$$
  \left(f(r)(\bar D(r)/w_r)'\right)'
                =r^3 w_r\overline{(\Delta-1)D}(r).
$$
The initial flux vanishes. Integrating twice up to $R$ gives
$$
     \bar D(R)/w_R-D(0)=
       \int_0^R k_R(r)\frac{\overline{(\Delta-1)D}(r)}{w_r}\,dr .       \tag{5}
$$
Here $k_R\le r/2$ by monotonicity of $w_r$. Also $v=r^{3/2}w_r$ solves $v''=(1+3/(4r^2))v$, so $(e^r(v'-v))'>0$ and $v'>v$ by behavior at zero. This gives $f'/f>2$ and $k_R\le1/2$.

On division by $A(0)$, the averaging weight $A(rw)/w_r$ in (5) becomes exactly the law of $w$ in step 2 conditional on $p$. When $R\to\infty$, $M(Rw)/w_R$ converges to $L(w)$ uniformly by continuity and the approximate identity on $S^3$. Consequently the left side of (5) for $D=G$ divided by $A(0)$ is the gain in conditional mean $h$ from learning $x$ exactly. For $D=A\log(A/G)$ it is the gain in conditional mean $-\log h$. Initially $h=\sqrt{Z_{2s}}/Z_s$. After all links are fixed the operator has rank one and $h=1$. The gains telescope with nested records under the ordinary period-$s$ law, giving (1)–(2). For (1) monotone convergence suffices. For (2) one can use the following direct tail bound.

At $r>6b$ a single conditional link field is $rw+bS$ with $|S|\le6$ for both ring lengths. The mean map of the tilt has derivative norm at most $1/(r-6b)$ along the segment from $rw$, by the [one-link variance bound](WILSON_STAR_GAP.md#2-a-variance-bound-for-the-linear-tilt). In the doubled ring $X,X'$ are independent given the other links, since they share no plaquette. Both conditional means are within $6b/(r-6b)$ of the common reference mean. Therefore
$$
    C\le\frac{36b^2}{(r-6b)^2},\qquad
    |\mathbb E_{2s}X-\mathbb E_s X|^2\le\frac{144b^2}{(r-6b)^2}.
$$
This justifies absolute convergence. When the prefix and next link are a forest, site gauge transformations at one cut act transitively on their assigned values and leave $K_s$ invariant in that argument. Then $L(x)$ is constant and $C=0$. This proves the spanning tree assertion.

## 3. Gaussian observation of a complete slice

One can also leave every link soft. Let $W$ be the entire ordinary period-$s$ cut, $B_t$ an independent standard Brownian motion in $\mathbb R^{4m}$, and $Y_t=tW+B_t$. Use $A,B,G,h$ from §2 with the entire cut as signal and no prefix, and let $C$ sum the $m$ doubled-ring link covariances under the same imposed $Y_t$ at both cuts. Then
$$
 \boxed{\displaystyle
   e^{-H/2}=\mathbb E\exp\left(-\tfrac12\int_0^\infty C(Y_t)\,dt\right),
       \qquad H\le \int_0^\infty\mathbb E C(Y_t)\,dt .}               \tag{6}
$$
Indeed $\Delta A=mA$, $(\Delta-m)G=C G$, so
$(\tfrac12\Delta+\nabla\log A\cdot\nabla)h=C h/2$.
The full observed history has posterior proportional to $\exp(Y_t\cdot W)$ times the original law because $|W|^2=m$. Thus $Y_t-\int_0^t\nabla\log A(Y_u)\,du$ is a martingale in the observation filtration with identity quadratic variation per unit time. Itô's formula gives a bounded martingale $h(Y_t)\exp(-\tfrac12\int_0^t C(Y_u)\,du)$. Since $Y_t/t\to W$ almost surely, the posterior concentrates on $W$ and $h(Y_t)\to1$. Bounded convergence and Jensen give (6). This argument uses a single draw of $W$ throughout each path.
## 4. A short interval of field strengths suffices

Take even $s\ge4$. Fix $0<\delta<1$ and choose $0<a\le1/4$ satisfying
$$
    a\left[3b(1+(2/\pi)\log(3/a))
                +2(7b+\log(1/\delta))\right]\le1.
$$
For a Haar tilt of strength $R$ let $\theta$ be the angle to its center. Put
$$
  D_b=e/a+6b,\qquad
  \alpha=D_b^2\mathbb E_R(\theta^2 e^{6b\theta}).
$$
Here $e$ in $e/a$ is Euler's number. If $\alpha<1$, then
$$
 \boxed{\displaystyle
     1-e^{-H/2}\le
          \frac{J_R+\alpha m\delta^2/2}{1-\alpha}.}                   \tag{7}
$$
In (7) one may replace $m$ by the number of steps after the initial tree. For any $0<\rho<1$,
$$
   \alpha\le \frac{3\pi^2D_b^2}{4R(1-\rho)^{5/2}}
             \exp\left(\frac{9\pi^2b^2}{2\rho R}\right).               \tag{8}
$$
To see this, use $u=1-\cos\theta$, $\theta^2\le\pi^2u/2$ and $6b\theta\le\rho R u+9\pi^2 b^2/(2\rho R)$. Under strength $t>0$ the density of $u$ is proportional to $u^{1/2}(2-u)_+^{1/2}e^{-tu}$ on the positive half-line. Its mean is at most $3/(2t)$ by comparison with the gamma law using the decreasing factor. Integrating the same estimate for the log normalizer from $(1-\rho)R$ to $R$ bounds the ratio by $(1-\rho)^{-3/2}$.

For example, take $\delta=m^{-1}$, $b=O(\log m)$ and any fixed target loss $\alpha_0\in(0,1)$. One can use $a^{-1}=O(\log m(1+\log\log m))$, and a large enough multiple of $D_b^2$ for $R$ ensures $\alpha\le\alpha_0$. This controls the field cutoff in (3). The constants in (8) are conservative.

### What a noisy observation misses

Fix a step and prefix. Normalize $L$ by $A(0)$ as allowed in §2. In Hilbert–Schmidt space let
$$
     v(x)=\|L(x)\|,\quad F(x)=L(x)/v(x),\quad
     U=\frac{\int L}{\|\int L\|},\quad
     l(x)=\langle U,L(x)\rangle,\quad P(x)=L(x)-l(x)U .
$$
The exact gain and the gain from observing just one strength $R$ are respectively
$$
 \ell=\int v-\|\int L\|,\qquad
 \ell_R=\int\left\|\int D_R(w,x)L(x)\,dx\right\|dw-\|\int L\| ,
 \quad D_R(w,x)=e^{R w\cdot x}/w_R .
$$
We have $\int v\le1$ by positivity and trace normalization, $l>0$ by positivity of the kernels, and
$$
   N^2:=\int\|P(x)\|^2/v(x)\,dx\le 2\int(v-l)=2\ell,\qquad N\le1.
$$
Test the norm at $w$ in $\ell_R$ against the unit vector $F(w)$. This gives
$$
     0\le\ell-\ell_R
       \le \tfrac12\iint D_R(w,x)v(x)\|F(x)-F(w)\|^2\,dx\,dw.           \tag{9}
$$
Under this kernel $w=\exp(\theta u)x$ for a uniform unit imaginary quaternion $u$ independent of $\theta,x$. The following weighted derivative estimate holds for **every** such direction,
$$
     \left(\int v\,\|\partial_u F\|^2\right)^{1/2}
          \le D_b\max(N,\delta),\qquad |\partial_u\log v|\le6b .        \tag{10}
$$
Using Cauchy–Schwarz on the geodesic in (9), translating Haar, and changing $v$ by at most $e^{6b\theta}$ gives
$$
     \ell-\ell_R\le\alpha\max(N,\delta)^2/2
                  \le\alpha\ell+\alpha\delta^2/2 .
$$
By (4)–(5) the conditional mean of the finite gain is exactly the corresponding integral in (3) with $h_jC_j$ in place of $C_j$. Since $h_j\le1$, summing proves (7). The procedure in (3) always draws the prefix **exactly**, even though its bound for the current link uses a finite strength. There is no accumulation of errors from simulating the prefix.

### Analytic estimate relative to the small gain

It remains to prove (10). For even $s$ write the kernel $L(x)(Z,Z')$ using two ordinary half-period integrals with the common cut $W$ and endpoint slices $Z,Z'$. Every entry is a positive mixture of $e^{H\cdot x}$ with $|H|\le6b$ since exactly four spatial and two electric plaquettes touch the link. The split magnetic factors on the common cut add to the ordinary spatial action. This argument also works when arbitrary other cut links are fixed. In particular $v$ and $l$ have logarithmic directional derivatives bounded by $6b$.

Fix $u$ and consider the entire function with values in the complexified weighted space $L^2(dx/v(x);{\rm HS})$,
$$
             \mathcal P(z)(x)=P(\exp(zu)x).
$$
The orthogonal projection defining $P$ is extended complex linearly. If $z=t+iy$, the real part of $\exp(zu)x$ is $\cosh(y)\exp(tu)x$. Each kernel entry before projection is bounded in absolute value by the corresponding real entry at $t$ times $e^{6b(\cosh y-1)}$. For $\sigma=\max(N,\delta)$ this gives
$$
 \|\mathcal P(t)\|\le \sigma e^{3b|t|},\qquad
 \|\mathcal P(t+iy)\|\le e^{3b|t|+6b(\cosh y-1)}\le e^{7b}
                 \quad (|t+iy|\le1).
$$
Here the change of base point in the denominator costs $e^{3b|t|}$ in norm. The complex estimate uses $\int v\le1$.

In the upper unit half-disk define
$$
  p(z)=\frac1\pi\int_{-1}^1\frac{y|s|}{(s-t)^2+y^2}\,ds,\qquad
  q(z)=\frac2\pi\arg\frac{1+z}{1-z}.
$$
On the open diameter their boundary values are $|t|,0$. On the semicircle $p\ge0$, $q=1$. By the maximum principle applied to log absolute values of scalar projections, then taking their supremum,
$$
  \log(\|\mathcal P(z)\|/\sigma)
         \le3b p(z)+(7b+\log(1/\delta))q(z).
$$
The two endpoints of the diameter may be excluded by adding arbitrarily small positive logarithmic barriers there and passing to the limit. For $|z|\le a\le1/4$, $q(z)\le2a$ follows from the power series of the logarithm. Bound $|s|\le|t|+|s-t|$ in the first integral and integrate up to $1+a$ on each side to obtain $p(z)\le a+(2a/\pi)\log(3/a)$. The reflected estimates hold in the lower half-disk. By choice of $a$, Cauchy's estimate therefore gives
$$
    \left(\int\|\partial_u P\|^2/v\right)^{1/2}\le e\sigma/a.
$$
Finally $v\,\partial_u F$ is orthogonal projection off $F$ of
$\partial_u L-(\partial_u\log l)L=\partial_u P-(\partial_u\log l)P$.
This proves (10). The relative estimate uses the analyticity of the **unnormalized projected kernel**. Bounding the unprojected derivative in (9) by an absolute constant per link would lose a power of the volume.

## 5. Relation to a physical gap

For any [permitted box and ceiling $H_*$](WILSON_SMALL_EXIT.md#1-a-test-with-no-fitted-effective-action) it suffices that
$$
         J_R+\alpha m\delta^2/2\le(1-\alpha)(1-e^{-H_*/2}).
$$
For instance, at spatial side $N$, time $s=N/2$ with $N$ divisible by four and $N\ge1522$, one can take $H_*=0.065013165841$. The resulting lattice bound on every spatial rectangle of sides at least $N$ is $\gamma\ge1/(25N)$. On the corresponding lattice family with $Na_{\rm lat}\le R_{\rm phys}$ this would give at least $1/(25R_{\rm phys})$ in physical units. One still has to bound the positive integral on the actual family and pass to a nontrivial limiting theory.
## 6. Checks

The [control script](scripts/wilson_slice_reveal.py) and [record](data/wilson_slice_reveal.json) compare the two radial integrals against **direct endpoint gains** for six nonconstant matrix-valued sphere signals at each of $R=0.75,8,35,\infty$. Each signal is a finite linear combination of collinear exponential tilts. Three families have rank one at the endpoint, three have positive mixed endpoints. The radial kernel was evaluated independently using $k_R(r)=rI_1(r)K_1(r)-rI_1(r)^2K_1(R)/I_1(R)$ from the Bessel Wronskian, with the last term zero for $R=\infty$. The worst absolute discrepancy was below $8.4\,10^{-12}$. Solving the stopped drift-diffusion boundary problem on $[-16,16]$ for four two-state controls in (6) agreed with the infinite-time formula within $6\,10^{-14}$. Eighteen finite transfer controls of the [wall metric](WILSON_SLICE_DETECTOR.md#4-a-finite-time-estimate-on-the-full-excited-trace) had errors below $8\,10^{-13}$. These are numerical consistency checks.

The scalar inequalities (7)–(8) at $\delta=1/m$, $\rho=1/20$, $s=N/2$ give the following examples, rounded outwards with identical Arb results at 160 and 256 bits.

| $N$ | $b$ | $1/a$ | $R$ | $\alpha$ at most | Sufficient upper estimate on $J_R$ |
|---:|---:|---:|---:|---:|---:|
| 1524 | 3 | 132 | 33554432 | 0.035617037554 | 0.030844749989 |
| 4096 | 4 | 168 | 67108864 | 0.028977475803 | 0.031057109220 |
| 1048576 | 8 | 327 | 268435456 | 0.027521387133 | 0.031103680647 |

These large strengths illustrate the price of the uniform analytic estimate. The script does not estimate $J_R$ for these Wilson boxes.
