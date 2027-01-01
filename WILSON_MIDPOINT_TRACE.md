# An exact trace test from a noisy midpoint of an open Wilson strip

31 December 2026 (New York) · Conditional proof for review · [Ordinary ring](WILSON_POSTERIOR_RESPONSE.md) · [Patch predictions](WILSON_POSTERIOR_PATCHES.md) · [Finite trace implications](WILSON_JOINT_SHIFT_MOMENTS.md) · [Checks](scripts/check_wilson_midpoint_trace.py) · [Record](data/wilson_midpoint_trace.json) · [Lean](UnifiedTheory/Audit/WilsonMidpointTrace.lean)

## 1. Statement

Use the ordinary periodic spatial box $(2N)^3$ of the four-dimensional $SU(2)$ Wilson theory, all electric sectors, at the **same** coefficient $b>0$ as the reference box. Use the standard positive gauge-projected transfer $Q$ in Perron units on slice Haar measure $dx$. Write $q_i,h_i$ for the positive eigenvalues and a real orthonormal eigenbasis on the positive spectral subspace, $q_0=1$, $z(t)=\mathrm{Tr}\,Q^t$ and $U_t=z(t)-1$. Take integers $k=2l+1\ge3$, $T=N-k\ge2$.

On a strip of $k$ ordinary steps put identical positive end weights
$$
 v(a)=\sqrt{Q^T(a,a)/z(T)},\quad M=\langle v,Q^k v\rangle,\qquad
 R=M z(T).
$$
Thus the joint density of its ends $A,B$ is $v(a)Q^k(a,b')v(b')/M$ at $(a,b')$. In the middle step write $X,Y$ for its spatial cuts in a common temporal frame, $Z=X+Y$ and $O_s=\sqrt s\,Z+G$ with standard independent real Gaussian noise. Keep this **one strip law** fixed as $s$ varies. Define the reading of the middle step using only the left end and the output,
$$
 \begin{aligned}
 P_s&=\mathbb E[Z\mid A,O_s], &
 K_s(h)&=\operatorname{Cov}(P_s\mid O_s=h), &
 \kappa_s(h)&=\|K_s(h)\|_{\rm op},\\
 T_\tau(\kappa_s)&=\inf_{c\ge0}\{c+\tau^{-1}\mathbb E(\kappa_s(O_s)-c)_+\},&
 G_\tau&=\int_0^b T_\tau(\kappa_s)\,ds, &
 \rho&=e^{-G_\tau}.
 \end{aligned}
$$
Here $0<\tau\le1$. The infimum gives the mean over the largest fraction $\tau$ of values including fractional atoms. All expectations use the strip. For $0<t<T$ with $U_t$ finite, the following holds whenever $\rho>\tau$.
$$
 \boxed{\displaystyle
 U_N\ \le\ \max\left\{
        U_t(1-\rho)^{(N-t)/k},\ \frac{\tau}{\rho-\tau}
                   \right\}.}                                      \tag{1}
$$
There is a separate estimate valid for every $\tau$,
$$
 \boxed{\displaystyle
 G_\tau\ \le\ \frac{2}{\tau} I(A;O_b)\
 \le\ \frac{2}{\tau}\log\frac{z(k)}{M}\
 \le\ \frac{2}{\tau}\log\frac{z(k)z(T)}{z(N)}.}                    \tag{2}
$$
All logarithms are natural. For $k$ a fixed fraction of $N$ this controls the full plane at every observation strength after integration under the *explicit* short pressure hypothesis $z(k)=O(1)$. If $k$ is rounded down from $N/4$, a bound at $N/8$ suffices. A bound at $N/4$ alone need not control earlier times.

For even $N\ge8192$, $k\le N/4$, **assume $U_{N/2}\le 1$** and take $\tau=.06$. The last column uses the [finite trace test](WILSON_JOINT_SHIFT_MOMENTS.md#1-four-finite-implications) on all spatial sides at least $4N$, in lattice units.

| Sufficient $G_\tau$ | Lower bound on $\rho$ | Implied $U_N$ | Implied gap |
|---:|---:|---:|---:|
| $\le .374$ | $.68795$ | $<.097382$ | $\ge .41542/N$ |
| $\le .380$ | $.68380$ | $<.10000$ | $\ge .25705/N$ |

**Open.** Neither the two numerical hypotheses together nor a continuum mass gap has been established here. Sections 5 and 6 relax the response tests, and §7 explains the loss in (2). See also the [shorter periodic comparison](WILSON_MIDPOINT_WINDOWS.md) for the two end intervals. The new input concerns the effect of a distant wall on the predicted middle links. The definition involves no excited eigenfunctions. Its end weights require the diagonal of an ordinary transfer power. The strip and the [periodic experiment](WILSON_POSTERIOR_WALLS.md) have different priors. No observation window or small response estimate can be carried across without a comparison.

## 2. The last observation gives an exact trace

In the common frame use the raw middle density $a(x)a(y)\exp(bx\cdot y)$, including the spatial half weights and the Perron scalar. The [frame change](WILSON_POSTERIOR_RESPONSE.md#3-the-common-frame-and-the-balanced-version) is a Haar-preserving gauge transformation. The two surrounding kernels $Q^l$ are separately gauge invariant, so averaging the raw step in the unobserved marginal gives $Q$. For $S=(2N)^3$, $X,Y$ are in $\mathbb R^{12S}$ with $\|X\|^2=\|Y\|^2=3S$. Relative to standard Gaussian $d\eta(h)$ the observation likelihood is
$$
 \exp\{\sqrt s\,h\cdot Z-s\|Z\|^2/2\}.
$$
At $s=b$ the $X\cdot Y$ interaction cancels exactly. Put
$$
 C(d,h)=e^{-3Sb/2}\int Q^l(d,x)a(x)e^{\sqrt b\,h\cdot x}dx,\qquad
 w(h)=\int v(d)C(d,h)\,dd.
$$
The joint density of $A,B,O_b$ is $v(d)C(d,h) C(d',h)v(d')/M$ with respect to $dd\,dd'\,d\eta(h)$. Thus $CC^*=Q^k$, $O_b$ has density $w^2/M$, and the two ends are conditionally independent with the same law.

Introduce the unit vector
$$
 \Phi_i(d)=\frac{q_i^{T/2}h_i(d)}{\sqrt{z(T)}v(d)},\qquad
 J(d,d')=\langle\Phi(d),\Phi(d')\rangle
            =\frac{Q^T(d,d')}{z(T)v(d)v(d')}\in[0,1].
$$
These identities follow from the kernel expansion, or by factoring the positive continuous kernel $Q^T$ on the compact slice. The lower bound uses positivity of the kernel entries. Define
$$
 d_s(h)=1-\|\mathbb E[\Phi(A)\mid O_s=h]\|^2,\qquad D(s)=\mathbb E d_s(O_s).
$$
Conditional independence gives $1-D(b)=\mathbb E J(A,B)$. At zero strength take two independent copies of $A$, whose density is $v(Q^k v)/M$. Inserting the kernels gives
$$
 \boxed{\displaystyle
 R D(b)=R-z(N),\qquad
 R D(0)=R-\frac{\langle v,Q^{T+2k}v\rangle}{M}\ \ge R-1 .}         \tag{3}
$$
The last inequality follows from $0\le Q^{T+2k}\le Q^k$ in spectral order. Since $\|v\|=1$ and $0<M\le1$,
$$
 1+U_N\le R\le1+U_T,\qquad U_N\le R[D(0)-D(b)].                    \tag{4}
$$
There is no error from moving a cut a small number of ticks. The choice of $v$ cancels both denominators of $J$ in the final expectation.

## 3. The response and its dependence on a distant wall

For a fixed $s,h$ write $F=\Phi(A)-\mathbb E[\Phi(A)\mid h]$ and $P=P_s-\mathbb E[P_s\mid h]$. The Gaussian derivative [proved here](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity) applies to any bounded feature of the latent field. By conditional expectation,
$$
 -D'(s)=\mathbb E g_s(O_s),\quad
 g_s(h)=\|\mathbb E[F\otimes P\mid h]\|_{\rm HS}^2
 \le \min\{d_s(h)\kappa_s(h),\tfrac12\mathrm{Tr}\,K_s(h)\}.          \tag{5}
$$
For the first bound sum over a Hilbert basis of the feature. Each scalar component of $F$ contributes at most its variance times the largest directional variance of $P$. For the second bound sum over coordinates of $P$ and use the largest directional variance of $\Phi$. Every unit scalar projection of $\Phi$ has range of length at most $\sqrt2$ since $J\ge0$. Variance on an interval is at most a quarter of the squared length, giving the factor $1/2$.

There is also a local interpretation. Use the [patch procedure](WILSON_POSTERIOR_PATCHES.md#2-what-is-measured-on-a-patch) **in this strip**, choosing free links strictly between its end slices. Keep the observed temporal links in the prior until the temporal frame is chosen. Each core reading $M_i$ predicts its own coordinates of $Z$ given its exterior and $O_s$. Since each exterior includes $A$, projecting the stacked readings onto $(A,O_s)$ gives $P_s$ by the tower law. Consequently $K_s(h)\preceq\operatorname{Cov}((M_i)_i\mid h)$ even for overlapping free regions, with all exteriors drawn in the same posterior sample. Any replacement requires accounting for the off-diagonal blocks.

To prove (2) first use the Gaussian entropy identity
$$
                \int_0^b \mathbb E\mathrm{Tr}\,K_s\,ds=2 I(A;O_b). \tag{6}
$$
Indeed let $u=\sqrt s$, and let $p$ be either the output density relative to $\eta$ or its conditional version given $A$. Averaging the likelihood gives $u\partial_u p=-(\Delta_h-h\cdot\nabla_h)p$. Gaussian integration by parts gives
$u\partial_u\int p\log p\,d\eta=\int p\|\nabla_h\log p\|^2d\eta$.
The score relative to $\eta$ is $u$ times the respective conditional mean of $Z$. Subtract the marginal entropy functional from the average of the conditional ones and change variables. The difference of the mean squares is the mean of $\mathrm{Tr}\,K_s$. The information is zero at $s=0$. Bounded $Z$ at fixed mesh bounds likelihoods and their inverses by $\exp(C(1+\|h\|))$ and allows polynomial factors in their derivatives. This justifies the differentiation and the limit at zero. In particular (4)–(6) give $U_N\le R I(A;O_b)$.

At $b$ write $p(d,h)=v(d)C(d,h)w(h)/M$ for the joint density of $A,O_b$ and $p_H=w^2/M$. The relative entropy chain rule and Jensen's inequality under $p$ give
$$
 \begin{aligned}
 I(A;O_b)+D_{\rm KL}(p_A\,dx\|v^2\,dx)
 &\le\log\iint \frac{p(d,h)^2}{v(d)^2 p_H(h)}\,dd\,d\eta(h)\\
 &=\log\frac{\mathrm{Tr}(CC^*)}{M}=\log\frac{z(k)}{M}.
 \end{aligned}
$$
Use $T_\tau(\kappa_s)\le\tau^{-1}\mathbb E\mathrm{Tr}\,K_s$ and (4) to finish (2).

## 4. Two ways to use the variance inequality

At any strength with $D(s)\ge\tau$ and any $c\ge0$, the first bound in (5) and $0\le d_s\le1$ give
$$
 -D'(s)\le cD(s)+\mathbb E(\kappa_s-c)_+
 \le D(s)\big[c+\tau^{-1}\mathbb E(\kappa_s-c)_+\big].
$$
Minimize over $c$ and integrate the differential inequality for $\log\max(D(s),\tau)$. This yields $\rho D(0)\le\max\{D(b),\tau\}$. In the first branch, (3) gives $\rho(R-1)\le R-1-U_N$. In the second branch it gives $\rho(R-1)\le\tau R$. By (4),
$$
 U_N\le(1-\rho)U_T\qquad\text{or}\qquad (\rho-\tau)U_N\le\tau.       \tag{7}
$$
In the first branch apply Hölder to the excited eigenvalues alone,
$$
 U_T\le U_t^{k/(N-t)}U_N^{1-k/(N-t)} .
$$
If $U_N>0$ divide by the corresponding power of $U_N$ to obtain (1). The case $U_N=0$ is immediate. For the table, $(N-N/2)/k\ge2$. The displayed lower bounds on $\rho$ follow by truncating the exponential at degree seven. The first row for example gives
$$
 \max\{(1-.68795)^2,\ .06/(.68795-.06)\}=.0973752025<.097382 .
$$
There is strict slack, so upper limits on $G_\tau$ and $U_{N/2}$ at the listed values also suffice for the eventual conclusions.

Alternatively with any deterministic integrable $c(s)\ge0$ and $H(s)=\int_s^b c(u)\,du$, integrate the untruncated inequality with the factor $e^{-H(s)}$. Then
$$
 U_N\le(1-e^{-H(0)})U_T+
          R\int_0^b e^{-H(s)}\mathbb E(\kappa_s-c(s))_+\,ds.         \tag{8}
$$
This permits a large tail at one strength when there is sufficient later damping. Both versions retain the whole middle slice throughout.

## 5. A larger tail fraction and a bound using individual directions

At each output let $\lambda_1\ge\cdots\ge\lambda_{12S}\ge0$ be the eigenvalues of $K_s(h)$. Set
$$
 L_s(c,h)=\sum_{i=1}^{12S}\frac{(\lambda_i-c)_+}{i(i+1)},\qquad
 G_\tau^\sharp=\int_0^b\inf_{c\ge0}
          \left\{c+\frac{\mathbb E L_s(c,O_s)}{\tau}\right\}ds
                \quad(0<\tau\le1).
$$
Then $G_\tau^\sharp\le G_\tau$ since $\sum_i 1/(i(i+1))\le1$. Also $G_\tau^\sharp\le I(A;O_b)/\tau$ by (6). At $\tau=1$ the minimum is at zero. In rank one and for $\tau\le1/2$, the sharp expression equals $G_{2\tau}$.

**Directional inequality.** At fixed $s,h$,
$$
                   g_s(h)\le c\,d_s(h)+L_s(c,h).                     \tag{9}
$$
Choose coordinates diagonalizing $K_s(h)$. Divide each nonzero coordinate of $P$ by its standard deviation to get orthonormal scalar functions $p_i$ in conditional $L^2$. Put $u_i=\mathbb E[Fp_i\mid h]$ and use zeros on the null space. Then $g_s=\sum_i\lambda_i\|u_i\|^2$ and $\sum_i\|u_i\|^2\le d_s$ by Bessel's inequality.

For the first $j$ terms project $\Phi$ onto the span of $u_1,\dots,u_j$. Bessel bounds the partial sum by the variance of this projection. Its support has diameter at most $\sqrt2$ and dimension at most $j$. A smallest enclosing ball has squared radius at most $j/(j+1)$. Indeed its center is in the convex hull of the contact points, since otherwise moving a little toward their strictly separating hyperplane reduces the maximal distance by compactness. A convex representation reduces to at most $j+1$ points by eliminating an affine dependence whenever there are more. For weights $p_i'$ in this representation the squared radius equals half the weighted mean squared pair distance, at most $1-\sum_i(p_i')^2\le j/(j+1)$. The variance is bounded by the squared radius. Thus
$\sum_{i\le j}\|u_i\|^2\le j/(j+1)$.
Summation by parts against the decreasing weights $(\lambda_i-c)_+$ proves (9). It permits the sharp expression in (1) and (7), and $\mathbb E L_s(c(s),O_s)$ as the tail term in (8).

**Keep the part below the cutoff.** Put $x=U_N$, $y=R-1$. Suppose $k\le N/4$ and $U_{N/2}\le1$ as in the table. Then $x\le y\le U_T\le\sqrt x\le1$. Let $F_\tau'(d)=1/\max\{d,\tau\}$ with $F_\tau(0)=0$. Equation (9) yields
$$
 -D'(s)\le\max(D(s),\tau)\inf_{c\ge0}
                  \{c+\mathbb E L_s(c,O_s)/\tau\}.
$$
Writing $r=\sqrt x$ and $a=r/(1+r)$, integration gives
$$
 \begin{aligned}
 G_\tau^\sharp
 &\ge F_\tau\left(\frac{y}{1+y}\right)
       -F_\tau\left(\frac{y-x}{1+y}\right)\\
 &\ge F_\tau(a)-F_\tau(a(1-r))
   =\int_{1-r}^1 \min\{a/\tau,1/w\}\,dw .                         \tag{10}
 \end{aligned}
$$
Indeed the first interval moves right and shrinks as $y$ increases at fixed $x$, and $F_\tau'$ is decreasing in the weak sense. The last expression increases with $x$. For $x=.097382$ and $.10000$ one has $a(1-r)>.163$. At $\tau=.163$ the lower bounds are therefore $-\log(1-r)$ at both test points. They exceed $.374$ and $.380$ respectively. This proves both rows with **$G^\sharp_{.163}$** in place of $G_{.06}$. Even the simpler $G_{.163}$ suffices. The case $\tau=1$ requires only an ordinary mean and gives $G_1^\sharp\ge x/(1+\sqrt x)$.

## 6. A test from two independent predictions

There is a version without eigenvalue sorting. At each $s$, draw $h=O_s$ and two conditionally independent copies $P,P'$ of the **centered prediction** in §3, using independent left ends at that same output. Define
$$
 \mathcal A=\int_0^b\sqrt{\mathbb E\langle P,P'\rangle^2}\,ds
        =\int_0^b\sqrt{\mathbb E\mathrm{Tr}\,K_s^2}\,ds .
$$
The first formula involves a scalar overlap of full vectors. Squaring occurs before averaging over $h$. In particular no factor for the number of edges appears. The following uses only the nonnegativity and unit diagonal of $J$ in addition to (3) and (5).

At fixed $s,h$ let $V=\operatorname{Cov}(\Phi(A)\mid h)$, $\mu=\mathbb E[\Phi(A)\mid h]$, $m=\|\mu\|^2$ and $d=1-m$. With a second conditionally independent copy of the left end and $J$ evaluated on the pair, write $\mathbb E_h$ for conditional expectation. Then
$$
 \mathrm{Tr}\,V^2
   =\mathbb E_h J^2-2\mathbb E_h\langle\mu,\Phi\rangle^2+m^2
   \le m-m^2 = d(1-d).
$$
Here $J^2\le J$, $\mathbb E_h J=m$, and Jensen gives the other bound. The gain $g_s(h)$ is the conditional expectation of $\langle F,F'\rangle\langle P,P'\rangle$, where the primed pair is an independent posterior draw. Cauchy–Schwarz first conditionally, then across outputs, gives
$$
           -D'(s)\le\sqrt{D(s)(1-D(s))}
                          \sqrt{\mathbb E\mathrm{Tr}\,K_s^2}.
$$
Integrate against $1/\sqrt{D(1-D)}$, using bounded truncations and then monotone convergence at the endpoints. Thus $\mathcal A\ge H(D(0))-H(D(b))$ where $H(d)=2\arcsin\sqrt d$. With the same $x,y,r,a$ as in §5, the comparison interval lies inside $[0,1/2]$, where $H'$ decreases. Consequently
$$
 \boxed{\displaystyle
 \mathcal A\ \ge\ H(a)-H(a(1-r))
       =\int_{1-r}^1\frac{\sqrt a}{\sqrt{w(1-aw)}}\,dw .}          \tag{11}
$$
This is increasing in $x$. For exact checks, the sine of half the difference on the right is
$$
        \frac{\sqrt{r(1+r^2)}-\sqrt{r(1-r)}}{1+r}.
$$
Bound these roots by rational intervals and compare to $\sin(u/2)$ using its upper polynomial through degree five.

**A stronger overlap test from the diameter.** Section 3 gives $\|V\|_{\rm op}\le1/2$, hence $\mathrm{Tr}\,V^2\le d/2$. This improves the bound $d(1-d)$ in the range $d<1/2$. Use it directly throughout to obtain $-D'\le\sqrt{D/2}\sqrt{\mathbb E\mathrm{Tr}\,K_s^2}$. The same integration and interval comparison now use the concave function $2\sqrt{2d}$ and yield
$$
              \mathcal A\ge 2\sqrt{2a}\,(1-\sqrt{1-r}).             \tag{12}
$$
Both factors increase with $x$. At $x=.097382$ and $.10000$ the right side exceeds $.23529$ and $.23997$ respectively. The check uses outward rational square-root bounds throughout. For comparison, (11) alone gives $.186$ and $.18989$.

Under the hypotheses of the first table, **any one** of the first three entries in each row suffices. The last two columns are conclusions.

| $G_{.163}^\sharp$ at most | $G_1^\sharp$ at most | $\mathcal A$ at most | $U_N$ below | Gap at least |
|---:|---:|---:|---:|---:|
| $.374$ | $.07422$ | $.23529$ | $.097382$ | $.41542/N$ |
| $.380$ | $.07597$ | $.23997$ | $.10000$ | $.25705/N$ |

These are alternative sufficient conditions. In particular a bound $b\int_0^b\mathbb E\langle P,P'\rangle^2 ds\le .0553613841$ would give the first overlap allowance by Cauchy–Schwarz. The integrated first moment of $\mathrm{Tr}\,K_s$ from (6) gives no such second moment estimate by itself. The [covariance identity](WILSON_MIDPOINT_COVARIANCE.md#1-a-source-for-the-overlap) connects this second moment to variations of the covariance conditioned on one end.

## 7. Why the entropy estimate alone falls short

For $k\le N/4$, using the last trace expression in (2) to certify the original $.374$ target at $\tau=.06$ would require $\log z(k)\le.01122$. But then
$$
 U_N\le U_k^{N/k}\le(e^{.01122}-1)^4<1.63\cdot10^{-8}.
$$
This asks for much more than the desired trace test. Even the sharp upper bound $\log(z(k)/M)/.163$ would require $\log z(k)\le .060962$ and would make the conclusion follow directly from the short trace. A bounded short trace by itself gives no small constant. For example, the symmetric two-state transfer with eigenvalues $1,e^{-c/N}$ has $U_{N/2}\le1$ and $z(k)\le2$, while $U_N=e^{-c}$ can be arbitrarily close to one. It is realized by an ordinary two-spin weight $\exp(bxy)$ with $\tanh b=e^{-c/N}$. This example only tests what can follow from positive transfer and trace sizes alone.

For shorter strips and a fixed allowance $u>0$, suppose $U_{N/2}\le B$ with $B\ge u$ and $k=o(N)$. Equation (1) permits $G_\tau\le\log(N/k)-\log c$ for a **fixed** $c>2\log(B/u)$, with $0<\tau\le u c k/((1+u)N)$. Indeed the first term is at most $B e^{-c/2}$ and the second at most $u$. This distinction matters for the [nontriviality obstruction](WILSON_PATCH_NECESSITY.md). At fixed positive physical size, driving $U_N$ all the way to zero on the specified extraction would exclude a nontrivial theory. The numerical tests here retain a positive allowance.

## 8. Verification

~~~sh
set -eo pipefail
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B -W error scripts/check_wilson_midpoint_trace.py | diff -u data/wilson_midpoint_trace.json -
python3 -B -W error scripts/check_wilson_midpoint_trace.py --lean
~~~

The [script](scripts/check_wilson_midpoint_trace.py) checks the numerical implications with rational enclosures, tests (3) and the entropy inequality on 216 positive transfer matrices, checks 264 finite covariance examples and uses numerical Gaussian and strength integration on 24 two-spin chains. The latter two families are diagnostics, as are the matrix examples. For example at $b=.82$, zero external field and $k=3,T=9$ it finds $U_N\simeq.00896$ but $G_{.163}^\sharp\simeq.597$. Thus the response criterion can be conservative. At $k=9,T=27$ the same coupling passes all three response thresholds.

Lean 4.28.0 checked 22 [named finite deductions](scripts/CheckWilsonMidpointTrace.lean) here and 598 across 41 audit files. These include steps of (3)–(5), (7)–(8), the centered Gram square estimate and finite scalar inequalities. They do not formalize the analytic or continuum arguments.
