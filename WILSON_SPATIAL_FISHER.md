# A spatial fluctuation bound without differentiating moving eigenvectors

27 December 2026 (New York) · Proof for review · [Holomorphic lift](WILSON_SPECTRAL_LIFT.md) · [Rectangular conventions](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#1-rectangles-in-the-mesh-limit) · [Application on cubes](WILSON_CUBE_CURVATURE.md)

## 1. A supporting sum valid for both directions of motion

Use A69 on the extracted ordinary rectangles at common bare coefficients. Hold the two spectator periods fixed. Remove their common planar pressure so that
$$
 F(t,L)=\log Z(t,L)=\log\sum_i e^{t\eta_i(L)}=F(L,t),\qquad
                 \sup_i\eta_i(L)=h(L)
$$
with the conventions there. All dimensions here are in physical units. The lower threshold is $R$. Fix $R<a<L$, $A=h(a)$ and $d=L-a$. Write $\eta_i=\eta_i(L)$.

There exist two lists $\alpha_i,\beta_i\ge0$, **independent of $t$**, with $\alpha_i+\beta_i=A-\eta_i$, such that for every $t>R$ and $L'>a$,
$$
 \boxed{\displaystyle
 Z(t,L')\ \ge\ \sum_i
     \exp\!\left[t\left(A-\alpha_i\frac{L'-a}{d}
                          -\beta_i\frac{d}{L'-a}\right)\right] .}  \tag{1}
$$
There is equality at $L'=L$. The term inside the exponential uses two nonnegative coefficients at each energy. In particular the same coefficient controlling a linear increase in $L'$ also enters a decrease. An individual comparison with the worse of the two length ratios would instead give a corner at the point of contact.

## 2. Proof using fixed vectors in each auxiliary space

Take $b>L$ and the complex disk of diameter $(a,b)$. For every $\tau>0$ use the [holomorphic lift](WILSON_SPECTRAL_LIFT.md#5-why-the-rectangular-determinants-meet-the-assumptions) with eigenvalues $e^{\tau(\eta_i(x)-A)}$ at real $x$. Take orthonormal eigenvectors $u_i$ for these positive eigenvalues at **one** point $L$. For each such vector let
$$
                g_i(z)=1-\langle u_i,M(z)u_i\rangle
$$
with the inner product linear in the second slot. These are analytic with nonnegative real part, and real on the diameter. Use the conformal map of the disk to the right half-plane
$$
            r_b(z)=\frac{(z-a)(b-L)}{d(b-z)},\qquad r_b(L)=1.
$$
For a real $L'$ in the disk there is $\theta_i\in[0,1]$, the same for **every** $L'$, with
$$
       g_i(L')\le g_i(L)
                [\theta_i\,r_b(L')+(1-\theta_i)/r_b(L')] .         \tag{2}
$$
Indeed transform the right half-plane to the unit disk by $q=(r_b-1)/(r_b+1)$. The real part of $g_i$ is nonnegative harmonic and bounded, so use the Poisson formula at real $q$. Its kernel $(1-q^2)/(1-2q y+q^2)$ is convex in $y$ for $-1\le y\le1$. The secant between its endpoints has values $1/r_b,r_b$, and the boundary distribution normalized by its mass at the center has a fixed mean of $(1+y)/2$. This gives (2). If the center value is zero the function vanishes on the diameter.

At $L'$ the operator is positive. Jensen in the spectral measure of each $u_i$ gives, for $t\ge\tau$,
$$
    Z(t,L')=e^{t A}\operatorname{Tr} M(L')^{t/\tau}
          \ge e^{t A}\sum_i(1-g_i(L'))^{t/\tau} .
$$
Take $b\to\infty$ and $\tau\downarrow0$ jointly, and pass to a subsequence with all $\theta_i$ converging. The lists of indices at $L$ are the same at all auxiliary choices, even if the spaces and bases differ. For each fixed $i$, $g_i(L)=1-e^{-\tau(A-\eta_i)}$, and $r_b(L')\to(L'-a)/d$. Insert the positive part of one minus the right side of (2) before raising to the power. Take the limit first on any finite list of terms, then let the list grow. This proves (1) with $\alpha_i,\beta_i$ equal to $A-\eta_i$ times the two limiting fractions. The subsequence only secures convergence of the fractions, so every real $t,L'$ in the stated range works.

## 3. First and second derivatives

Write $p_i=e^{t\eta_i-F(t,L)}$, use bars for averages under $p$, and define
$$
             v_i=(\beta_i-\alpha_i)/d,\qquad d|v_i|\le A-\eta_i .
$$
Then at the point of contact for all $t>R$ one has
$$
 \begin{aligned}
      F_L &=t\bar v ,\\
      F_{tL} &=\bar v+t\operatorname{Cov}_p(\eta,v),\\
      F_{LL}&\ge t^2\operatorname{Var}_p v
                       -\frac{t}{d^2}(A-\bar\eta+d\bar v).
 \end{aligned}                                                     \tag{3}
$$
For the first and third formulas differentiate the **lower** log sum in (1) at the contact point. Its exponent before multiplication by $t$ has first derivative $v_i$ and second derivative $-2\beta_i/d^2$. The series may be differentiated near the point because both length ratios are near one and the trace is finite at each slightly earlier time $>R$. The bounds on derivatives are polynomial in $A-\eta_i$ times this slightly earlier weight. The upper function is analytic in $L'$ by the second transfer direction. The middle formula follows by differentiating the first in $t$. No control of inverse level spacings is needed.

For clarity, separate analytic transfer readings give joint real analyticity of the log partition in the interior of the rectangular domain used here. On a product of closed real intervals, take slightly larger intervals still inside that domain. In each variable the raw partition with bulk subtraction extends to a common complex neighborhood of its interval with uniform bound by the real partition at the real part, with the other arguments real. Expand on the original product in Chebyshev polynomials. The coefficient at multi-index $m$ is bounded by $C e^{-c\max_i m_i}$, by the one-variable contour estimate in the variable of largest degree, integrating the other variables over their real intervals. Equivalently substitute cosines in the variables and shift one integration contour. The series therefore converges normally on a smaller complex neighborhood and gives the original function by Fourier uniqueness. The partition is positive on real points. The planar subtraction is linear in either of the displayed variables with the spectators fixed and has no effect on the entropy.

Put $H=F-tF_t$, the thermal entropy, and $V_t=t^2F_{tt}$, $V_L=L^2 F_{LL}$. The mixed derivative of $H$ in the sense of varying the spatial period satisfies
$$
 \boxed{\displaystyle
     |L H_L|\le
       \sqrt{V_t\left[V_L+\frac{t L^2}{d^2}
                                 (A-\bar\eta+d\bar v)\right]}.}     \tag{4}
$$
Indeed $H_L=-t^2\operatorname{Cov}_p(\eta,v)$ and $V_t=t^2\operatorname{Var}_p\eta$. Use Cauchy–Schwarz and (3). Estimating the $v_i$ one at a time would give a second moment on the scale of the **square** of the mean spectral cost. The correction in (4) is linear in that cost.

## 4. The symmetric four-cube

Now let $H(P)$ denote the entropy on the $P^4$ cube and let $V(P)$ be the variance of $P E$ in the thermal law there. Use $P=t=L$ and both spectators equal to $P$. Fix $r>1$ with $a=P/r>R$ and put $M=\sup_{P/r\le u\le P} H(u)$. Then
$$
 \boxed{\displaystyle
   \left|\frac{dH(P)}{d\log P}+V(P)\right|
           \le 3\sqrt{V(P)\left[V(P)+\frac{r^5}{(r-1)^2}M\right]} .} \tag{5}
$$
In particular $r=5/3$ gives $3125/108<29$ in front of $M$.

To check the cost, symmetry gives $P\bar v=\bar\eta$ and $V_t=V_L=V(P)$. Thus
$$
          P(A-\bar\eta+d\bar v)=P h(a)-a\bar\eta
                  \le F(P,a)-a\bar\eta=Y_P(a)+a\,\mathbb E E ,
$$
where $Y_P$ is the log trace in Perron units on the spatial $P$ cube, and the expectation is at time $P$. Interchanging the lengths in $F$ proves the last equality. Denote the bulk-subtracted pressure per four-volume on the diagonal by $q(P)$. Its derivative is $-4H(P)/P^5$ since the partial pressure derivative in each time direction is minus the corresponding entropy divided by time times four-volume. Hence monotonicity in the three spatial lengths yields
$$
 \begin{aligned}
       rY_P(a)-Y_P(P)&\le P^4[q(P/r)-q(P)]\le (r^4-1)M,\\
       Y_P(a)+a\,\mathbb E E
           &=\big(rY_P(a)-Y_P(P)+H(P)\big)/r\le r^3 M .
 \end{aligned}
$$
Multiplication by $P^2/d^2$ gives the claimed correction. Finally $tH_t=-V_t$ for the time derivative. Add the three equal spatial terms using (4). The one-variable minimization of $r^5/(r-1)^2$ on $r>1$ gives the displayed choice.

The law in (5) is the ordinary thermal law at the **exact** cube. Only entropies at smaller cubes enter its coefficient. The estimate is conditional on the rectangular analytic setting and the [lift](WILSON_SPECTRAL_LIFT.md). Its [consequences](WILSON_CUBE_CURVATURE.md) still require information on actual fluctuations.
