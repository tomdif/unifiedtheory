# A Wilson ball test that can omit smooth boundaries

24 December 2026 AST · Proof for review · [Signed ball estimate](WILSON_BALL_SHELL.md) · [Half-instanton check](WILSON_SPHALERON.md) · [Exact verifier](scripts/wilson_rough_boundary.py) · [Interval output](data/wilson_rough_boundary.json)

## 1. A finite target at 2.30

Use the four-dimensional isotropic $SU(2)$ Wilson law at $b=2.30$ multiplying the half-trace $\chi$. Take a site-centered ball of links $B_z$ with midpoint distance $<R$. As in the [scalar ball test](WILSON_BALL_SHELL.md#1-what-the-proposed-tests-would-establish), freeze the exterior and use the conditional distribution with **all** plaquettes touching an internal link. Test the unit-$S^3$ diffusion inequality
$$
                  \sum_{i\in B_z}\|\nabla_i F\|^2\ge\lambda\operatorname{Var}F          \tag{1}
$$
on real smooth functions invariant at every vertex whose incident links are internal. The new theorem reduces the exteriors to be tested.

* Call a fixed link active if it shares a Wilson face with an internal link.
* Let $\mathcal P$ consist of the elementary plaquettes all four of whose links are active. Write $P=|\mathcal P|$. Thus the readings depend only on exterior data that enter the test.
* Set $Z=\#\{p\in\mathcal P:1-\chi(U_p)\le0.03\}$. Here .03 is a chosen half-trace threshold. There is no admissibility assumption on the law.

At any one row of the following table, assume (1) at the specified value **only when $Z<k$**. All other exteriors may have arbitrarily poor local gaps. Then there is a positive uniform gap of the gauge-invariant Euclidean diffusion on tori of sides $>4R+8$, and a positive physical transfer gap per tick for the same minimum spatial periods.

| Radius | $P$ | $k$ | Sufficient $\lambda$ |
|---:|---:|---:|---:|
| 1.6 | 96 | 96 | 9.570967 |
| 2.1 | 192 | 96 | 6.415807 |
| 2.6 | 384 | 192 | 5.016150 |
| 3.1 | 960 | 320 | 3.614010 |
| 3.6 | 1,056 | 352 | 2.934870 |
| 4 | 1,440 | 480 | 2.476493 |
| 4.3 | 1,536 | 512 | 2.135149 |
| 5 | 2,976 | 992 | 1.675486 |
| 6 | 4,608 | 1,152 | 1.211849 |

Here are alternative rows giving explicit lower bounds $\Gamma$ for the diffusion and $\gamma$ for the physical transfer.

| $R$ | Require (1) only for | $\lambda$ | $\Gamma$ at least | $\gamma$ at least |
|---:|---:|---:|---:|---:|
| 3.6 | $Z<317$ | 3 | .05258 | .11909 |
| 4 | $Z<432$ | 2.5 | .01877 | .07222 |
| 4.3 | $Z<461$ | 2.2 | .05103 | .11738 |
| 4.3 | $Z<384$ | 2.25 | .08762 | .15244 |
| 4.3 | $Z<512$ | 3 | .68064 | .39520 |
| 5 | $Z<744$ | 1.7 | .01898 | .07262 |
| 6 | $Z<1,152$ | 1.25 | .02879 | .08901 |

**The local inequality on the retained exteriors remains open.** The gain is that the excluded exteriors require no mixing hypothesis at all. In particular, at radius 4.3 a failure of a positive gap would force a slow ball on a boundary with **at least 1,025** of the 1,536 active plaquettes having deficit above .03. This conclusion uses the $k=512$ row. It still allows disorder on the microscopic scale to coexist with a topological obstruction after smoothing.

## 2. Why an equilibrium probability on its own would be insufficient

For a fixed link $j$, let $E_j$ denote conditional averaging and $Q_j=I-E_j$. The conditional law of a single link is proportional to $e^{h\cdot U}$ with $|h|\le6b$. For a specified incident face, its smoothness event is a cap of chord radius $\sqrt{.06}$ in this link. The [one-link calculation](WILSON_EXIT_MASKS.md#2-conditional-cap-probability) gives
$$
       E_j{\bf1}_{\{1-\chi(U_p)\le .03\}}
       \le p_{13.8}(\sqrt{.06})<u=.16105.                           \tag{2}
$$
This holds with every other link fixed. The cap integral is maximized by centering at the maximum of the tilt, and is then increasing in its length by the covariance inequality for increasing functions of one real variable.

For perspective, color a link by its axis and the transverse coordinate sum of its starting site modulo two in the local chart. Links of the same color never share a plaquette. At $R=4.3$, 492 links of one color occur in $\mathcal P$. Choose one incident face of $\mathcal P$ per such link. On resampling that color conditionally the chosen indicators are independent with individual probabilities bounded by (2). The probability that at least half are smooth is at most $[4p_{13.8}(1-p_{13.8})]^{246}<2\cdot10^{-66}$, by the exponential moment bound at odds $(1-p_{13.8})/p_{13.8}$ (cap radius suppressed here).

This fact does not yet control an unknown slow mode. In the localized square estimate the bad event is multiplied by $|\nabla_i f|^2$, which could concentrate on rare configurations. We prove an operator inequality that controls this weighting. It works simultaneously on all the overlapping faces in $\mathcal P$.

## 3. Exponential weights and a conditional energy bound

Let $X_p\in[0,1]$ be readings of the four links of each face with $E_j X_p\le u<1$ for each of its links. In the application these are the indicators of (2) and $Z=\sum_p X_p$. Write $m_j$ for the number of faces in $\mathcal P$ containing $j$ and $m=\max_j m_j$. We may omit some links from the generator. Suppose the retained set $J$ has omitted incidence $\sum_{j\notin J}m_j\le M<4P$. Use
$$
        x=\frac{Z-M/4}{m},\qquad N_*=\frac{P-M/4}{m},\qquad
        G_s=\frac{e^{sx}}{(1-u+u e^s)^{N_*}},\qquad
        d(s)=(1-u)(1-e^{-s})+u(e^s-1).
$$
The variable $x$ may be negative. All calculations are conditional on the links outside $J$.

**Pointwise inequality.** With $H_J=\sum_{j\in J} Q_j$ and $s>0$,
$$
                    H_J G_s\ \ge\ 4d(s)\,\partial_s G_s .             \tag{3}
$$
Indeed write $n_j=\sum_{p\ni j}X_p$. Conditional on the other links, the variable after averaging $j$ is in $[0,m_j]$ with mean at most $u m_j$. The chord bound on the exponential gives
$$
  \frac{Q_jG_s}{G_s}
    \ge (1-u)(1-e^{-s n_j/m})-u(e^{s(m_j-n_j)/m}-1)
    \ge \frac{a\,n_j-v(m_j-n_j)}{m},
$$
with $a=(1-u)(1-e^{-s})$, $v=u(e^s-1)$. The last step uses the chords on $[0,m]$ of the two functions of $n_j$ and $m_j-n_j$. Summing all right sides counts each face four times. Omitting some can decrease this sum by at most $a M/m$. The result is $4[(a+v)x-vN_*]$. As $v/(a+v)=u e^s/(1-u+u e^s)$, this proves (3). No independence of adjacent plaquettes is required.

**Integrated weight.** Put $x_*=(k-M/4)/m$. Choose $s_0=\log(1+1/N_*)$ and $t>s_0$ with
$$
             N_*\,\frac{u e^t}{1-u+u e^t}\le x_* .
$$
Write $G_s(y)$ for the same exponential evaluated at $x=y$ and let
$$
      B_*=G_t(x_*),\qquad J_*=\int_{s_0}^t
             \frac{G_s(x_*)}{G_t(x_*)}\frac{ds}{d(s)} .
$$
For a desired price $q>0$ suppose $D_*=(12-qJ_*)B_*-12e>0$, where $e$ is Euler's number. Then for $L_J=\sum_{j\in J}\nabla_j^*\nabla_j$,
$$
     \boxed{\displaystyle L_J\succeq q\,{\bf1}_{Z\ge k}-\epsilon I,\qquad
                              \epsilon=\frac{12 e q}{D_*}.}         \tag{4}
$$
Here and below an indicator on the operator side is multiplication. The proof allows discontinuous indicators. Use the positive bounded weight
$$
          w=1+\alpha\int_{s_0}^t G_s\,\frac{ds}{d(s)},\qquad \alpha=q/D_* .
$$
For an orthogonal conditional expectation, the symmetric kernel inequality gives $Q_j\succeq (Q_jw)/w$ as a multiplier. In fact apply $2v(U)v(V)\le v(U)^2w(V)/w(U)+v(V)^2w(U)/w(V)$ to the conditional product measure. By the [single-link gap of 3](WILSON_STAPLE_WALL.md) and (3),
$$
               L_J\succeq 3H_J\succeq\frac{3H_Jw}{w}
                    \ge \frac{12\alpha(G_t-G_{s_0})}{w}.
$$
Since $x\le N_*$ we have $G_{s_0}\le e$. The expression is bounded below by $-12\alpha e$ everywhere. On $Z\ge k$, $G_t\ge B_*$ and $G_s/G_t$ decreases with $x$ for $s<t$. Therefore $w\le1+\alpha J_*G_t$. With the stated choice of $\alpha$, $12\alpha(G_t-e)\ge q(1+\alpha J_*G_t)$, proving (4).

The integrated weights let the rare-event exponent reach the binomial relative entropy. Indeed when $u<x_*/N_*<1$ and the choice of $t$ gives equality, $\log B_*=N_*[y\log(y/u)+(1-y)\log((1-y)/(1-u))]$ with $y=x_*/N_*$. The division by the maximum overlap $m$ and the loss of $M/4$ observations are already in $N_*$.

## 4. Paying for (4) without losing the gauge gain

Refer to [the localization, gauge and minorant identities (2)–(7)](WILSON_BALL_SHELL.md#2-localization). Use the scalar trial profile, $h=B/N$ and $c_{zi}={\bf1}_{i\in B_z}(2h a_{zi}-h^2)$. Here $N,B,D$ denote the ball sums from that proof. Its scalar efficiency is $\sigma=B^2/(ND)$. At each center $z$, (1) on $Z_z<k$ gives
$$
    \|L_z f\|^2\ge\lambda\sum_i c_{zi}\mathbb E|v_i|^2
           -\lambda\sum_i c_{zi}^{+}\mathbb E[{\bf1}_{Z_z\ge k}|v_i|^2],
               \qquad v_i=\nabla_i f ,
$$
using $c^+=\max(c,0)$. For positive coefficients choose $J=J_{zi}$ to consist of participating exterior links **except** those within two steps of $i$ in the link graph where two links are neighbors if they have an endpoint in common. This protects every mixed derivative used by both gauge estimates. The maximum omitted incidence $M$ over all internal $i$ is computed exactly.

Use (4) on the vector coefficients of $v_i$ in a frame at $i$, with $q=2\lambda$. That variable is fixed. The error in the localized inequality, after summing and dividing by $D$, is at most $\epsilon E/2$ plus
$$
       \sum_{i\ne j}\frac1{2D}\sum_{z:j\in J_{zi}}c_{zi}^+\,
                                      \|\nabla_j\nabla_i f\|^2 .    \tag{5}
$$
Indeed $c_{zi}^+\le a_{zi}^2$ by completing a square, so $\sum_z c_{zi}^+\le D$. Moreover $a_{zj}=0$ in (5), whence the coefficient for each ordered pair is at most
$$
                  \frac1{2D}\sum_z(a_{zi}-a_{zj})^2=\delta_{ij}.
$$
This is exactly within the mixed-square budget. The coefficients on all the pairs consumed in the gauge argument are unchanged. That argument needs the original displacement symmetries only on those pairs. The remaining terms may be discarded. We have proved
$$
         \boxed{\displaystyle\Gamma\ge
             \sigma(\lambda-\lambda_0)-\epsilon/2,\qquad
             \lambda_0=\frac{b(12A+2O)-W(\delta)}{\sigma}.}          \tag{6}
$$
In particular the price of excision is additive and extremely small when $k/P$ is sufficiently far above $u$. The physical rates use the same [long-ring transfer implication](WILSON_BALL_SHELL.md#7-numerical-implications-and-how-to-replay-them).

## 5. Replay and scope

Run **python3 -B scripts/wilson_rough_boundary.py** with NumPy and python-flint. The script recomputes the all-boundary constants, generates every active face and enumerates the excluded incidence. The maximum degree $m$ is 4 at all listed radii except $2.1$, where it is 2. At $R=4.3$ one has $M=78$. The color example is counted separately.

For $k<P$ the verifier chooses the equality value of $t$ in §3, and for $k=P$ takes $e^t=70$. To bound $J_*$ above, use the nodes $s_j=s_0+(t-s_0)(j/512)^2$. The numerator $G_s(x_*)$ is increasing on the interval and so is $d(s)$. On each subinterval use the numerator at the right endpoint and the denominator at the left. The verifier rounds $\lambda_0$ up and $\sigma$ down before using (6). The integer output uses units $10^{-8}$ except for the explicitly named trillionths field. Tables agree at 192 and 256 bits. The [Lean calculations](UnifiedTheory/Audit/WilsonRoughBoundary.lean) cover algebraic parts of (3)–(6).

At the $R=4.3$, $k=512$, $\lambda=3$ row, the bound on $\epsilon$ is below $10^{-12}$. In contrast, asking for (1) only at $Z<384$ makes the error larger. The latter row still proves the stated positive implication with the displayed input. None of these arguments establishes (1) at 2.30. Localized slow modes on very rough exteriors, including ones with coherent large-scale structure, remain an issue. The argument neither assumes a dilute gas of defects nor changes the bare Wilson action.
