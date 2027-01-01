# A Wilson trace bound from the change in one mean plaquette

30 December 2026 (New York) · Proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Observed histories](WILSON_LATE_RECORD_BOUND.md) · [Transfer thresholds](WILSON_SHIFTED_SECTORS.md) · [Endpoint estimates](WILSON_SEAM_ENDPOINTS.md) · [Repeated steps](WILSON_REPEATED_STEPS.md) · [Checks](scripts/check_wilson_seam_contrast.py) · [Record](data/wilson_seam_contrast.json) · [Lean](UnifiedTheory/Audit/WilsonSeamContrast.lean)

**31 December.** The [conditional fluctuation estimate](WILSON_SEAM_FLUCTUATIONS.md) and the [weak endpoint calculation](WILSON_SEAM_ENDPOINTS.md) remove two intervals from this signed test. A [different placement of the modified steps](WILSON_REPEATED_STEPS.md) recovers the normalized log trace with relative error at most $1/k$ from rings of periods $N$ and $kN$. The required upper bound on the remaining integral is open.

## 1. Two measurements on a single box

Take the periodic four-dimensional $SU(2)$ Wilson integral with probability Haar, even time period $N\ge 4$, spatial sides $2N$, $S=(2N)^3$, and $m=N/2$. All sectors are included. The coefficient $b$ multiplies each plaquette half-trace. Let $Q$ denote the ordinary positive gauge-projected spatial transfer divided by its Perron root, $z(t)=\operatorname{Tr}Q^t$ and $Y(t)=\log z(t)$.

On each of the two steps starting at $0,m$, keep the temporal plaquettes in the **first spatial direction at full coefficient** $b$. Only vary those in the other two spatial directions. Denote their coefficients on the two steps by $g,h$, leaving every other plaquette at $b$. Write $\mu_N(g,h)$ for the expected half-trace of one temporal plaquette in the second spatial direction on the first step. Spatial translations and exchange of the two varying directions give the same mean at every varied plaquette on that step.

For $b\asymp\log N$ we obtain the following upper bound without an earlier trace bound, a choice of reference event or a regularity hypothesis on pressure,
$$
 \boxed{\displaystyle
    Y(N)\ \le\ 32 N^3\int_0^b
          [\mu_N(g,b)-\mu_N(g,g)]\,dg+o(1) .}                      \tag{1}
$$
The finite error is in §4. The two measurements differ only in the coefficient on the opposite step. Keep the sign of the subtraction inside the integral. No pointwise ordering of the two expectations is assumed.

A sufficient **open** estimate is therefore
$$
 \boxed{\displaystyle
    \limsup_{\rm mesh} N^3\int_0^b
              [\mu_N(g,b)-\mu_N(g,g)]\,dg\ \le\ 0.002903 .}        \tag{2}
$$
At one physical length $N/D\to P>0$, on the common coefficients at every sufficiently large fixed reference, this would give selected mass at least $0.02726/P$ under the [sector, selection and reconstruction assumptions](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test). The allowance $0.002898$ would give $0.08376/P$. Indeed $32(0.002903)<\log(1.097382)$ and $32(0.002898)<\log(1.09720)$, both with strict slack. Take the mesh limit first.

The one-box bound can overestimate $Y(N)$. Section 5 gives a second version with three means in which the discrepancy vanishes from both sides. The order $N^{-3}$ and the small constant in (2) remain to be established.

## 2. Opposite empty records give a one-sided estimate

First vary **all three** directions on both marked steps. Use the unnormalized transfer $T$ with Perron root $\lambda$. For spatial links $X$ let $a(X)$ be the exponential of half the spatial plaquette action in the exponent of the Wilson weight. Write
$$
       T(X,Y)=a(X)C_b(X,Y)a(Y),\qquad
       e^{-B}\le C_b(X,Y)\le e^B,\qquad B=3bS .
$$
Here $C_b$ integrates the temporal links on that step. At zero temporal coefficient the step becomes $a\otimes a$. Use the usual positive transfer and gluing identities. All insertions here preserve gauge invariance.

There is a connection to the [product of three forecasts](WILSON_LATE_RECORD_BOUND.md#1-a-probability-test-for-the-missing-estimate). Use the [ideal Poisson counts](WILSON_SPATIAL_TOKENS.md#3-exact-separation-with-unlimited-queues) on steps exactly $m$ ticks apart. The probability of the all-zero label, given the field, is a positive constant $c_0$ times the exponential of minus the temporal interaction there. Thus this particular label deletes that interaction. This uses the unlimited count law. A total variation approximation alone would give no useful relative error for such a rare event.

Let $L\ge N$ be another integer period, with the marked steps still $m$ apart. Put
$$
              F(t)=\langle a,Q^{t-1}a\rangle\qquad(t\ge1).
$$
Write $p,r$ for the probabilities of two empty labels on the $N,L$ rings and $u$ for the probability of one empty label on the $L$ ring. Gluing rank-one steps gives, with $c=c_0/\lambda$,
$$
  p=\frac{c^2 F(m)^2}{z(N)},\qquad
  r=\frac{c^2 F(m)F(L-m)}{z(L)},\qquad
  u=\frac{c F(L)}{z(L)} .
$$
Consequently
$$
 \boxed{\displaystyle
      R_L=\frac{r^2}{p u^2}
            =z(N)\left(\frac{F(L-m)}{F(L)}\right)^2
            \ \ge\ z(N).}                                         \tag{3}
$$
The last inequality follows from spectral support in $[0,1]$. In particular for $L=N$ we have $r=p$ and $R_N=p/u^2$. The same estimate holds with any common nonzero positive boundary vector in place of $a$ in the two deleted steps, interpreted as a partition ratio. The normalized Perron vector attains equality.

For $L=N$ this formula also has a direct reading. Let $Z_N^{(3)}(g,h)$ be the partition function with all three directions varied. The ratio
$$
          \frac{Z_N^{(3)}(0,0)Z_N^{(3)}(b,b)}
               {Z_N^{(3)}(0,b)^2}
                         =R_N                                     \tag{4}
$$
contains no observation probabilities or Perron normalizations. Both steps in the numerator on the left are deleted together in the first factor. The denominator deletes just one per copy.

## 3. A signed integral of ordinary means

Let $Z_R^{(d)}(g,h)$ use $d=2$ or $3$ varied directions, time period $R\ge N$ and separation $m$. Write $\mu_R^{(d)}$ for the corresponding first-step mean, so $\mu_R=\mu_R^{(2)}$. Time reflection interchanges the steps, also when $R>N$. Differentiation on this compact lattice gives
$$
   \partial_g\log Z_R^{(d)}(g,h)=dS\mu_R^{(d)}(g,h),\qquad
   \frac{d}{dg}\log Z_R^{(d)}(g,g)=2dS\mu_R^{(d)}(g,g).
$$
Subtract the integrals on the two paths. For $R=N$ the result is
$$
    W_N^{(d)}
     :=\log\frac{Z_N^{(d)}(0,0)Z_N^{(d)}(b,b)}
                     {Z_N^{(d)}(0,b)^2}
      =2dS\int_0^b [\mu_N^{(d)}(g,b)-\mu_N^{(d)}(g,g)]\,dg .        \tag{5}
$$
In particular $Y(N)\le W_N^{(3)}$ exactly, with no restriction on the size of $b>0$. The integral is signed. For instance the variance of one extensive seam energy need not be small for the subtraction to work. The factor $2dS$ for two directions is $32N^3$.

## 4. Leaving a complete direction at full strength

At the two-direction endpoint $g=0$ only the first direction interacts across the marked step. Conditional on the lower and upper spatial fields, the temporal links $s_i$ are unit quaternions with interactions $b\,s_i\cdot O_{ij}s_j$, where each $O_{ij}$ is orthogonal from left and right multiplication. The graph is a disjoint union of $M=(2N)^2$ cycles of length $n=2N$. On a cycle make successive orthogonal changes of variable to put all the rotations on the last edge. The result depends on the fields only through a final orthogonal twist. We need a bound uniform even in that twist.

With $dx$ probability area on $S^3$ let
$$
 J_b=\int e^{b x\cdot y}\,dy,\qquad
 k_b(x,y)=e^{b x\cdot y}/J_b,\qquad Kf(x)=\int k_b(x,y)f(y)\,dy.
$$
For $b\ge1$ the bound used below is
$$
   \sup_{x,y}|k_b^{(n)}(x,y)-1|\le
       \delta:=9 b^{3/2}\exp[-(n-2)/(4000 b)] ,                   \tag{6}
$$
where $k_b^{(n)}$ is the kernel of $K^n$. We give an elementary proof to keep the dependence on $b$ explicit.

In polar coordinates the density of $s=1-x\cdot y$ is $(2/\pi)\sqrt{s(2-s)}$ on $[0,2]$, from angular density $(2/\pi)\sin^2\theta$. On $[0,1/b]$ use $\sqrt{s(2-s)}\ge\sqrt s$ for a lower bound on $J_b$. For the upper bound use $(2/\pi)\sqrt{2s}\le\sqrt s$, substitute $u=bs$ and use $\sqrt u\le 1+u$. Thus
$$
       \tfrac19 b^{-3/2}e^b\le J_b\le 2 b^{-3/2}e^b .
$$
In particular $k_b\le 9 b^{3/2}$. For $\theta\le\pi/r$ with $r=\lceil2\sqrt b\rceil$ we have $b(1-\cos\theta)\le\pi^2/8<2$, giving $k_b\ge b^{3/2}/16$ there.

For a unit quaternion $u$ let $R_u f(x)=f(xu)$. Write each $u$ in polar form and let $v$ have the same axis and angle divided by $r$, so $v^r=u$ off a Haar-null exception. Telescoping in $L^2$ gives $\|R_u f-f\|_2^2\le r^2\|R_v f-f\|_2^2$. The image of Haar under this choice of root is supported on $\theta\le\pi/r$ with density $r\sin^2(r\theta)/\sin^2\theta\le r^3$. Thus for mean-zero real $f$,
$$
 \begin{aligned}
   2\|f\|_2^2
       &=\int\|R_u f-f\|_2^2\,du\\
       &\le 16r^5 b^{-3/2}
                    \int k_b(1,v)\|R_v f-f\|_2^2\,dv\\
       &\le 4000 b\cdot 2\langle f,(I-K)f\rangle .
 \end{aligned}
$$
We used $r\le3\sqrt b$ and $16\cdot3^5=3888$. The operator $K$ is positive semidefinite by expanding the exponential in tensor powers of $x\cdot y$. It fixes constants and has norm at most $1-1/(4000b)$ on their orthogonal complement. In the kernel of $K^n$ use a centered copy of $k_b$ at each end and apply this contraction $n-2$ times. Each centered row has squared $L^2$ norm at most $9b^{3/2}$ since the uncentered row integrates to one. This proves (6).

The cycle integral divided by $J_b^n$ is $\int k_b^{(n)}(x,Ox)\,dx$ for some orthogonal $O$. If $\delta<1$, retaining the first direction on a deleted step consequently multiplies its kernel by a factor in
$$
            [J_b^S(1-\delta)^M,\ J_b^S(1+\delta)^M] .
$$
This comparison is pointwise before integrating the spatial fields. It holds once per deleted step with arbitrary positive weights elsewhere. The factors $J_b^S$ cancel in (5), giving
$$
   |W_N^{(2)}-W_N^{(3)}|
            \le 2M \log\frac{1+\delta}{1-\delta}.                   \tag{7}
$$
This is $o(N^{-k})$ for every fixed $k$ when $b\asymp\log N$. Equations (3)–(7) prove (1). At a cutoff where $\delta\ge1$, the version varying all three directions in (5) still works.

## 5. An approximation with a two-sided error

The excess of $\log R_L$ over $Y(N)$ has an explicit bound independent of the physical gap. For a normalized positive Perron vector $h$,
$$
  e^{-B}\|a\|^2\le\lambda
       =\langle h,T h\rangle\le e^B\langle h,a\rangle^2 .
$$
The first inequality uses the trial vector $a/\|a\|$ and the pointwise lower bound on $C_b$. Hence $\log F(1)-\log F(L)\le2B$, by retaining the Perron term at $L$. Spectral Hölder makes $\log F$ convex on integer ticks, including the left endpoint with $Q^0=I$. Compare $L-m$ with the chord from $1$ to $L$ in (3) to obtain
$$
       0\le\log R_L-Y(N)\le 4B\,m/(L-1).                            \tag{8}
$$
In fact $R_L$ decreases weakly to $z(N)$, by the same convexity and (8).

Use the **same separation** $m$ at the longer period, and form
$$
  W_L^{(d)}=2dS\int_0^b\!
        [\mu_N^{(d)}(g,g)+\mu_L^{(d)}(g,b)
                            -2\mu_L^{(d)}(g,g)]\,dg .             \tag{9}
$$
To see the sign and the factor of two, write $D_R=\log[Z_R^{(d)}(b,b)/Z_R^{(d)}(0,0)]$ and $E_R=\log[Z_R^{(d)}(b,b)/Z_R^{(d)}(0,b)]$. The integral is $D_N+2E_L-2D_L$. With $d=3$ the empty-label formula gives exactly $\log R_L$. At $L=N$ equation (9) recovers (5). With $d=2$ there are at most four deleted steps on each side of the partition ratio, so
$$
     |W_L^{(2)}-Y(N)|
       \le 4B\,m/(L-1)+4M\log\frac{1+\delta}{1-\delta}
                             \qquad(\delta<1).                    \tag{10}
$$
For example $L=N^5$ gives $O(\log N/N)$ at $b\asymp\log N$. The one-box excess in (1) has only the bound (8) with $L=N$ and the correction from (7). This distinction matters if the simpler sufficient estimate (2) is too strong.

### Removing a short final interval under the source assumption

For the single box assume in addition the [signed source bound (1)](WILSON_BOUNDARY_RECORD_GAIN.md#1-statement) on the ordinary $N$ ring with exponent $\gamma$ and both steps in its support. The steps are opposite here. Equivalently it suffices to have that bound on each step separately, by Hölder. Let $X,Y$ be the sums of the $2S$ varying half-traces on the respective steps minus the same deterministic center per term. Put $s=b^{\gamma/2}/\sqrt S$. The source bound gives $\mathbb E e^{s|X|}+\mathbb E e^{s|Y|}\le C$ for large $N$ by using both signs. Thus for $0\le w\le s/8$,
$$
     0\le 32N^3\int_{b-w}^b[\mu_N(g,b)-\mu_N(g,g)]\,dg
       =\log\frac{\mathbb E e^{-w(X+Y)}}{(\mathbb E e^{-wX})^2}
       \le C'(w/s)^2 .                                             \tag{11}
$$
Indeed (5) with the lower endpoint moved gives the identity. For the first inequality use Hilbert–Schmidt Cauchy–Schwarz for the two steps separated by equal powers of the transfer. More explicitly the four partition entries are the Gram matrix of $T^{(m-1)/2}T_gT^{(m-1)/2}$ at $g=b-w,b$, where $T_g$ varies the two directions. For the upper bound Taylor expand the two log moments in the parameter $w/s$. Their first derivatives cancel by symmetry. Their second derivatives are bounded by the tilted second moments of $s(X+Y)$ or $sX$. Hölder and the displayed exponential bounds control the numerators and Jensen bounds the denominators below. So (2) may end at $b-w$ for $w=o(s)$ under this extra hypothesis. This last interval is small. Its control does not estimate the rest of (2).

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_seam_contrast.py | diff -u data/wilson_seam_contrast.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_seam_contrast.py --lean
~~~

The replay checks 432 ratios by exact arithmetic in 108 positive two-state transfer models. It compares the two integrals 540 times by 80-node quadrature with tolerance $10^{-11}$. Another 120 exact cycle tests use the polynomial kernel $1+\rho x\cdot y$ on the three-sphere. Probability quadrature on the eight signed basis vectors integrates these products exactly by degree two in each spin. These examples test twist placement and normalization. The exponential kernel estimate (6) uses the analytic proof above.

The thirteen Lean deductions include finite spectral monotonicity, the ratio cancellation, the chord estimate, both integral subtractions, the comparison of log errors, the root-path constant and the two thresholds. The combined Lean 4.28.0 check covers 362 named deductions in 23 files. The transfer, integration and limiting arguments remain for review. Neither the model tests nor the finite deductions give (2) for the refining Wilson sequence.
