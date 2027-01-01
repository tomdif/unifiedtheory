# A signed Wilson response at the clock of fixed purity

[Purity response](WILSON_PURITY_RESPONSE.md) · [Offset windows](WILSON_RESPONSE_WINDOW.md) · [Posterior subtraction](WILSON_POSTERIOR_SCORE.md) · [Checks](scripts/wilson_regression_score.py) · [Record](data/wilson_regression_score.json)

There is a way to charge the response of a Wilson step against the **actual** thermal energy on that box. Compare the Perron score under two probability laws, one tilting a cut by squares of eigenfunctions and one tilting a pair by squared differences. The signed contrast, with an explicit conversion factor, measures how fast a real spectral clock must move to keep the purity fixed.

The resulting sufficient test accepts any fixed upper bound strictly below $1/\xi=3\pi^2/11$ on the normalized contrast, for an appropriate high purity and a suitable physical window under the schedule assumptions below. It can also use an integrated excess. It does not need an absolute upper bound on the thermal energy, or on the variance of the equal-eigenvalue scores. The remaining signed estimate for the Wilson trajectory is open.

## 1. Two probability measures

Use the [temporal-gauge pair law](WILSON_POSTERIOR_SCORE.md#1-the-conditional-interaction) on the spatial cube $(2m)^3$. The symmetric positive Wilson transfer $K$ with coefficient $\beta>0$ is restricted to gauge-invariant functions, with probability Haar, Perron eigenvalue $\rho$ and positive Haar-unit eigenvector $\phi$. Put
$$
 P=K/\rho,\quad \pi=\phi^2 dX,\quad \mathsf P f=\phi^{-1}P(\phi f),
 \quad M(X,Y)=X\cdot Y+[V(X)+V(Y)]/2,
$$
where $V$ is the spatial real plaquette sum. The pair density is $\phi(X)\phi(Y)e^{\beta M(X,Y)}/\rho$ relative to Haar. On invariant functions the conditional mean operator is $\mathsf P$. All expectations below use this pair or its marginal. Define
$$
 \mu=\mathbb E M=\rho'/\rho,\qquad h=\partial_\beta\log\phi,\qquad
 g(X)=\mathbb E[M\mid X]-\mu .
$$
At every positive finite coefficient the simple eigenpair is differentiable, also in continuous functions by the integral eigenvalue equation. Differentiating this equation and the normalization gives
$$
                \pi h=0,\qquad (I-\mathsf P)h=g.                  \tag{1}
$$

Use a real orthonormal eigenbasis $f_i$ for $\mathsf P$ in the invariant part of $L^2(\pi)$, with $f_0=1$, eigenvalues $\lambda_i=e^{-E_i}$ and $E_0=0$. Positivity on nonzero vectors follows from the [Wilson convolution](WILSON_SCORE_TRANSPORT.md#1-a-strict-wilson-subtraction). Write
$$
 a_i=\frac{\langle\phi f_i,K'\phi f_i\rangle}{\rho\lambda_i}-\mu .
$$
No choice of basis inside a degenerate block changes the sums below. For $i>0$ there is an identity
$$
 \boxed{\displaystyle
 \lambda_i a_i=2(1-\lambda_i)\mathbb E[h f_i^2]-
      \tfrac12\mathbb E\!\left[
       (M-\mu+h(X)+h(Y))(f_i(X)-f_i(Y))^2\right].}                \tag{2}
$$
Indeed $\lambda_i a_i=\mathbb E[(M-\mu)f_i(X)f_i(Y)]$. Polarization replaces this by $\mathbb E[g f_i^2]$ minus the squared-difference term with $M-\mu$. Use (1), reversibility and
$$
 (I-\mathsf P)f_i^2(X)
     =2(1-\lambda_i)f_i(X)^2-\mathbb E[(f_i(X)-f_i(Y))^2\mid X].
$$
The $h$ term in the pair score is required even though the eigenfunctions are normalized.

Take a real spectral clock $s\ge4$ and write $z_s=\operatorname{Tr}P^s$, $p_{s,i}=\lambda_i^s/z_s$, $R_s=2\log z_s-\log z_{2s}$ on this fixed spatial triple. Use the functions
$$
 Y(x)=\log(1+e^{-x}),\quad f(x)=(1+e^x)^{-1},\quad
 H(x)=Y(x)+xf(x),\quad G(x)=2Y(x/2)-Y(x).
$$
We evaluate the contrast at $R_s=G(x)$ with $x\ge10.6$. The [binary comparison](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods) gives $z_s-1\le e^{-x/2}$ and $E_i\ge x/(2s)$ for $i>0$. Put
$$
 w_i=(p_{s,i}-p_{2s,i})/\lambda_i,\quad
 L_s=\sum_{i>0}w_i(1-\lambda_i),\quad
 J_s=\sum_{i>0} E_i(p_{s,i}-p_{2s,i}).
$$
For $i>0$, $p_{2s,i}/p_{s,i}\le e^{-x/2}(1+e^{-x/2})<1/2$. Hence $L_s,J_s>0$. Define probability laws by
$$
 \frac{d\nu_s}{d\pi}(X)=\frac1{L_s}\sum_{i>0}w_i(1-\lambda_i)f_i(X)^2,
 \qquad
 \frac{d\omega_s}{d\mathbb P}(X,Y)
     =\frac1{2L_s}\sum_{i>0}w_i(f_i(X)-f_i(Y))^2 .
$$
The second normalization follows by the eigenvalue equation. These densities can also be formed from the kernels of $\mathsf Q=\mathsf P^{s-1}/z_s-\mathsf P^{2s-1}/z_{2s}$ and $(I-\mathsf P)\mathsf Q$ relative to $\pi$. Use the diagonal of the latter in the first numerator, and $Q(X,X)+Q(Y,Y)-2Q(X,Y)$ in the second. The vacuum terms cancel. Kernel diagonals here are spectral sums, equivalently obtained by composing half powers.

The signed quantity used below is
$$
 \boxed{\displaystyle
 B_s=\frac{L_s}{J_s}
  \left(2\mathbb E_{\nu_s}h-
        \mathbb E_{\omega_s}[M-\mu+h(X)+h(Y)]\right)
      =\frac{\partial_\beta R_s}{-s\partial_s R_s}.}              \tag{3}
$$
Indeed the two derivatives in the last quotient are $2s\sum_{i>0}(p_{s,i}-p_{2s,i})a_i$ and $2sJ_s$, respectively. Now use (2). For real powers the trace derivative follows by factoring out $P^2$, approximating the remaining scalar power in $C^1([0,1])$ by polynomials and differentiating traces. On compact parameter intervals the errors are controlled by the bounded Hilbert–Schmidt norms of $P,P'$ and the trace of $P^2$. The clock derivative uses $u^s\log u$ extended by zero at zero. These arguments also give continuity of both derivatives locally for $s>4$. There is no differentiation of an excited eigenvector.

The factor $L_s/J_s$ is the average of $(e^{E_i}-1)/E_i$ with probability weights $E_i(p_{s,i}-p_{2s,i})/J_s$. It is close to one on slow modes but cannot be dropped. For one level at $1$ and $A^s/256$ levels at $1/A$ with integer $s$ and $A$ a multiple of $256$, $R_s< G(10.6)$ while $L_s/J_s=(A-1)/\log A$ is unbounded. Even at exact $G(x)$ one may choose $d$ equal excited levels with individual $s$-weight $u/d$ and tune $u$ by $2\log(1+u)-\log(1+u^2/d)=G(x)$. The solution stays in a fixed positive compact interval as $d\to\infty$. These are spectral controls, not claims about Wilson multiplicities.

## 2. Explicit approximations to the contrast

The score $h$ in (3) can be replaced by a finite conditional regression. For any bounded invariant trial $h_0$, let $B_s(h_0)$ denote the expression in (3) with $h_0$ in place of $h$. Reversing the calculation of (2) shows
$$
 B_s-B_s(h_0)=J_s^{-1}\sum_{i>0}w_i
               \mathbb E\big[(g-(I-\mathsf P)h_0)f_i^2\big].      \tag{4}
$$
In particular the sign of this error can be retained. For a quantitative uniform choice let $s\le m$, $A=6(2m)^3$, and $h_\ell=\sum_{j=0}^{\ell-1}\mathsf P^j g$. Then for every $\ell\ge1$,
$$
 |B_s-B_s(h_\ell)|\le
   \frac{8m A}{x(1-e^{-G(x)/2})}\,
                \exp\!\left(9\beta A-\frac{x(\ell-1)}{2m}\right). \tag{5}
$$
In fact $|M|\le A$, so the gauge-averaged kernel lies between $e^{-\beta A}$ and $e^{\beta A}$. The same bounds hold for $\rho$ and the ratio of the maximum of $\phi$ to its minimum is at most $e^{2\beta A}$. Thus the projected Markov kernel relative to $\pi$ is bounded by $e^{6\beta A}$, has row $L^2$ norm at most $e^{3\beta A}$ and $z_2\le e^{6\beta A}$. The residual in (4) is $\mathsf P^\ell g$. Its sup norm is at most $2A e^{3\beta A-x(\ell-1)/(2m)}$ by the centered spectral bound and one final row estimate. Also $\sum_{i>0} w_i\le z_{s-1}\le z_2$ and
$J_s\ge x(1-1/z_s)/(4m)\ge x(1-e^{-G(x)/2})/(4m)$. This proves (5). At fixed $x$ the required length for a fixed tolerance is $O_x(m(\beta A+\log m))$. This estimate still uses the Perron pair law.

One can independently remove the [filtered conditional interaction](WILSON_POSTERIOR_SCORE.md#2-a-short-polynomial-filter). To avoid confusion with $B_s$, denote the posterior operator there by $B_{\rm post}$ and the polynomial by $A_r$. Subtract
$$
 \frac1{J_s}\sum_{i>0} w_i
       \langle\phi f_i,A_r B_{\rm post} A_r\phi f_i\rangle
$$
from either contrast. The vacuum is annihilated, so (1) needs no correction. By [the sandwich bound](WILSON_POSTERIOR_SCORE.md#2-a-short-polynomial-filter) the magnitude removed is at most
$$
       \frac{\sum_{i>0}(p_{s,i}-p_{2s,i})}{2\beta T r^2 J_s}
                    \le\frac{s}{\beta T r^2 x}.                  \tag{6}
$$
With $r=\lceil\sqrt{m/\min(\beta,\beta^{1/3})}\rceil$ this is at most $1/(Tx)$ and tends to zero as $\beta\to\infty$. Thus the test can use the finite regression and filtered insertion together, adding the two explicit errors to an upper estimate.

## 3. Increasing the spatial side with the clock held back

Fix $0<\alpha<1$ and $x\ge\max(10.6,8/\alpha)$. Let $n\ge10000$ be even, $m=n+2$, $v=m/n$ and $d_n=\log v$. Superscripts give the spatial side. At every fixed coefficient,
$$
 \boxed{\quad R_n^{[2n]}\le G(x)
       \quad\Longrightarrow\quad R_{n v^\alpha}^{[2m]}\le G(x).\quad}   \tag{7}
$$
This uses a real spectral power only **after** comparison of integer Wilson boxes.

Put $y=xv^{-\alpha}$. The integer enlargement in [purity response §3](WILSON_PURITY_RESPONSE.md#3-enlarging-the-box-restores-a-margin) through three spatial sides gives $R_n^{[2m]}\le G(y)$ provided
$$
            v^3G(x)+(v^3-1)H(y)\le G(y).
$$
Indeed the same bound with $v^i$ controls the cost at time $n$ after $i$ enlargements. The entropy at $2n$ is then at most $H(y)$ by the binary comparison, allowing the next old side of length $2n$ to be exchanged with that clock. For the scalar inequality use $v\le1.0002$, $y\ge x/v$, and $z=e^{-x/2}$. Then $G(x)\le2z$, $H(y)\le(1+x)e^{-x/v}\le0.06z$ and $f(x/2)-f(y)\ge0.98z$ by the worst endpoints. Thus
$$
 (v^3-1)(G(x)+H(y))\le 3v^2(v-1)(2.06)z
     <0.98z\cdot8(v-1)/v^2
     \le G(y)-G(x).
$$
The last step integrates $-G'$ and uses $x-y\ge\alpha x(v-1)/v^2$.

Finally if the cost at $n$ equals $G(y')$ with $y'\ge y$, compare its thermal list to the binary list with the same second moment. For $u=v^\alpha\in(1,2)$, the $u$-power sum is at most the binary one and the $2u$-power sum is at least the binary one. For completeness, the largest atom is at least the binary largest by merging the tail. Subtract the tangent at the smaller binary atom from $-z^{u-1}$ or $z^{2u-1}$ and average with weights $p_i$ at $z=p_i$. The affine part has identical average in both lists. By convexity the residual of the largest atom alone dominates the binary residual. Taking the ratio of the sums gives $R_{nu}^{[2m]}\le G(uy')\le G(x)$. A point mass is immediate. This proves (7).

## 4. Signed windows

Let $a$ be an increasing unbounded schedule with $0<a(m)-a(n)\le c d_n$ for even $n\ge n_0\ge10000$. Choose $u_1>u_0\ge a(n_0)$ and set
$$
 I_n=[a(n)-u_1,a(m)-u_0]\cap[0,\infty),\qquad
 k=(1-\alpha)/c .
$$
At any given $\beta$ the step $n$ is active if
$$
          R_{n v^\alpha}^{[2m]}>G(x)>R_m^{[2m]} .
$$
On an active step use the unique spectral clock $s=s_m(\beta)\in(n v^\alpha,m)$ with $R_s^{[2m]}=G(x)$. Let $B_s$ in (3) be evaluated there. A sufficient finite test, for even $N>n_0$, $b\ge0$ and $a(N)\ge b+u_1$, is
$$
 \boxed{\displaystyle
 \sum_{n_0\le n<N,\ n\ {\rm even}}
    \int_{I_n\cap[0,b]}{\bf1}_{\rm active}(B_s-k)_+\,d\beta
                              < k(u_1-u_0).}                     \tag{8}
$$
In fact at most one step is active at each $\beta$. Any upper estimate in (8), including §2 with its errors, suffices. In particular $B_s\le k$ on the active window suffices.

To prove this, $R_s$ decreases strictly in $s$ for $\beta>0$. Its negative logarithmic clock derivative is $2s$ times the difference of the mean energies at $s$ and $2s$, positive since the two thermal laws differ by strictly decreasing reweighting in energy. For step $n$ put $t_n=0$ when $R_{n v^\alpha}^{[2m]}\le G(x)$, $t_n=1$ when $R_m^{[2m]}\ge G(x)$, and on the active interval put
$$
      t_n=\frac{\log(s_m/(n v^\alpha))}{(1-\alpha)d_n}.
$$
These functions are absolutely continuous on compact coupling intervals. Near a boundary root this follows from the implicit function theorem followed by clipping. Near zero coupling they vanish by continuity of the trace. On the active set $(\log s_m)'=B_s$ by (3). Elsewhere $t_n'=0$ almost everywhere, including the level sets at the clipped endpoints.

By (7) when a step is active all earlier $t_j$ equal one and all later $t_j$ vanish. The same implication shows $R_N^{[2N]}(b)>G(x)$ forces every earlier step through $N$ to be saturated at $b$. Use the offset
$$
 X(\beta)=a(n_0)-\beta+
               \sum_{n_0\le n<N,\ n\ {\rm even}}(a(m)-a(n))t_n(\beta).
$$
It starts at or below $u_0$ and under failure ends at or above $u_1$. Its derivative is $-1$ almost everywhere off active steps. Inside $u_0<X<u_1$ on an active step one has $\beta\in I_n$ and
$$
 (X')_+
     =\left(\frac{a(m)-a(n)}{(1-\alpha)d_n}B_s-1\right)_+
                    \le (B_s-k)_+/k .
$$
Integrating the clipped offset as in [the ordinary response window](WILSON_RESPONSE_WINDOW.md#3-tracking-an-offset-and-integrating-in-the-angle) contradicts (8).

Hence $R_N^{[2N]}(b)\le G(x)\le G(10.6)$. The [finite amplification](WILSON_FINITE_ENTROPY.md#1-statement) gives lattice gap at least $0.785/N$ on every spatial cube of side at least $2N$, with the signed slab conclusion there. The test uses real powers of positive transfers, and does not interpret fractional clocks as physical lattice periods.

Under the [schedule, physical-limit and reconstruction hypotheses](WILSON_RESPONSE_WINDOW.md#1-the-upper-bound-to-prove) use that result's $N$ rounded up from a sufficiently large fixed multiple of the ticks per physical unit. A strict bound (8) for the corresponding infinite sum on any one window suffices. With the leading upper schedule $\limsup b_{\rm ref}(D)/\log D\le\xi$ one may take any $c>\xi$ eventually by [the sublinear correction](WILSON_PURITY_RESPONSE.md#6-a-cumulative-alternative-and-a-necessary-spectral-signal). For any $0<k<1/\xi$ choose $c\in(\xi,1/k)$, $\alpha=1-ck$ and $x$ as above. Thus accumulation of positive energies at zero would force excess at least $k(u_1-u_0)$ on every such window. Taking $k$ close to $1/\xi$ can require very high purity. This conclusion has no endpoint assertion at $1/\xi$.

The [checks](scripts/wilson_regression_score.py) cover finite positive transfers, signed score identities, the clock ratio and the enlargement arithmetic. They do not estimate (8) on the Wilson sequence.
