# The finite part of the hot Wilson zero-mode integral

25 December 2026 AST · Conditional proof for review · [Wide trace](WILSON_WIDE_TRACE.md) · [Earlier chart proof](WILSON_SYM27_REFINED_TRACE.md) · [Ball checks](scripts/wilson_wide_trace.py) · [Results](data/wilson_wide_trace.json)

## 1. Shape-dependent logarithm

Use precisely the Wilson normalization, running prescription, hypotheses and small positive exponents $\omega,\delta$ of [the wide trace calculation](WILSON_WIDE_TRACE.md#1-a-uniform-estimate). Decrease $\delta$ if needed. In particular the upstream marked-flow and chart estimates are hypotheses here. Write $r=L/s,\ b=b_k$, and take
$$
          s/2^k\asymp b^\omega,\qquad
                 1\ll r\le C b^\delta,\qquad b\to\infty .
$$
Let $\gamma_{\rm E}$ be Euler's constant. For the ordinary isotropic $SU(2)$ transfer, including all sectors, the sharper estimate is
$$
 \boxed{\displaystyle
 z_L(s)=\frac{b^{3/2}r^{9/2}e^{T(r)}}{2^{9/2}\sqrt\pi}
       \left[\log\!\left(\frac b{r^3}\right)+\log72-2-\gamma_{\rm E}
                                               +o(1)\right].}       \tag{1}
$$
The $o(1)$ is inside the brackets. For $1\le r\le C b^\delta$ the same statement with $O(1)$ instead of the constant and remainder holds uniformly. Bounded aspects use the earlier estimate directly. The first nonzero correction for the auxiliary integral in §4 will also be calculated. No claim that its size dominates the other Wilson errors is needed.

There are two distinct effects. The sum $T$ over the three spatial momentum indices generates the extensive thermal term. In the homogeneous integral the temporal holonomy acquires a quadratic penalty on a shrinking interval. This cuts off a logarithmic divergence of a twelve-dimensional quartic integral. All details after the chart reduction are given below.

## 2. The scalar determinant near the time axis

First take integer terminal sides $N=L/2^k,d=s/2^k$ and $r=N/d$. In the commuting approximation of the chart write the three spatial holonomy angles as $\alpha_s$ and the temporal one as $\alpha_4$, with $|\alpha_i|\le\pi/2+\eta$ as in [§2 of the wide trace proof](WILSON_WIDE_TRACE.md#2-the-determinant-for-a-short-fourth-side). The ratio of density factors is $D(\alpha)$ there. We will use two estimates,
$$
 \begin{split}
 D(\alpha)&\le C\exp(-c r^3\alpha_4^2),\\
 \log D(\alpha)&=-\tfrac43 r^3\alpha_4^2
           +O(\epsilon_r r^3\alpha_4^2+|\alpha_s|^2+r^3/d^2)
                  \quad\big(|\alpha_s|\le A r^{-1/2},
                           \ |\alpha_4|\le A r^{-3/2}\big),          \tag{2}
 \end{split}
$$
for each fixed $A$, where $\epsilon_r\to0$ as $r,d\to\infty$. The second assertion only needs large $r$.

For the first, in the heat integral (5) of the wide trace proof keep the full-grid deficit over $u\in[A_0d^2,2A_0d^2]$, $A_0$ a large fixed constant. The temporal full sum at zero minus its translate by $2\alpha_4/d$ is at least $c\alpha_4^2$. Indeed the zero term gives $1-\exp(-4u\sin^2(\alpha_4/d))\ge c\alpha_4^2$. The sum over all remaining terms is even in the angle, and its second derivative is $O((1+A_0)^2 e^{-c'A_0})$ uniformly along the allowed segment by the shifted frequency bound. Take $A_0$ large. At zero shift the spatial sum is at least $c_{A_0}r^3$ by retaining indices $|j|\le c r/\sqrt{A_0}$ including zero. Each spatial shift can only lower that sum. Omitting the single original zero costs $O(1)$ here. In the remaining heat integral the proof of the uniform upper bound still applies, since its positive-part bound is integrable with the same constant. Both charged signs and the bounded smooth and sinc factors give the first line of (2).

We detail a useful improvement on the spatial estimate at $\alpha_4=0$,
$$
       |\log D(\alpha_s,0)|\le C(|\alpha_s|^2+r^3/d^2)
                                                   \quad(|\alpha_s|\le c_0).
                                                                      \tag{3}
$$
For the scalar heat integral consider first $0<u\le N^2$. The spatial full heat sum at zero minus its shift is
$$
   N^3\,\mathbb E\left[\mathbf1_{\{X\in N\mathbb Z^3\}}
                    (1-\cos(2\alpha_s\cdot X/N))\right],
$$
where the three coordinates of $X$ are independent differences of two Poisson variables of mean $u$. This is Fourier summation of the probability generating function. Bound the parenthesis on this event by $C|\alpha_s|^2 |X|^6/N^6$. For the sixth moment split $X$ into independent equal-time halves and use $|X|^6\le32(|X'|^6+|X''|^6)$. Each half has sixth moment $O(u+u^3)$ by differentiating its moment generating function. The probability for the other half to hit any specified residue class modulo $N$ is at most $C(1+u)^{-3/2}$ by Fourier inversion and the unshifted heat bound, since $u\le N^2$. Thus the spatial deficit is at most
$$
       C|\alpha_s|^2 N^{-3}(u+u^3)(1+u)^{-3/2}.
$$
Multiply by the temporal heat sum, bounded by $C(1+d/\sqrt{1+u})$. The result is at most $C|\alpha_s|^2 u/N^2$ on this interval. The change from omitting the zero obeys the same estimate. Above $N^2$, use evenness and differentiate the shifted heat sum with zero excluded twice in the spatial angles. For $v=u/N^2\ge1$ each second derivative is bounded in absolute value by $C(v+v^2)e^{-cv}$ after summing the Gaussian majorant over nonzero momentum indices. This proves (3) by integration with $du/u$, including the smooth error already bounded in the wide trace proof.

Now change only the time shift in this calculation. For spatial index $j\ne0$ let
$$
 z_j=d\,h((2\pi j+2\alpha_s)/N),\qquad
 h(p)=2\operatorname{arsinh}\sqrt{\textstyle\sum_i\sin^2(p_i/2)}.
$$
Both charged signs together give the change
$$
   -2\sum_{j\ne0}\log\left(1+\frac{\sin^2\alpha_4}{\sinh^2(z_j/2)}\right)
$$
by the time product. For spatial zero take out the original zero **before** forming the ratio. The remaining one-dimensional heat product changes in log by $O(\alpha_4^2)$, by evenness and a bounded second derivative. Indeed each nonzero temporal index $m$ has first and second log derivatives bounded by $C/|m|$ and $C/|m|^2$ along the shift. The smooth and sinc terms cost $O(r^3/d^2)$.

Uniformly on the indicated spatial shifts,
$$
    r^{-3}\sum_{j\ne0}\operatorname{csch}^2(z_j/2)
        \ \longrightarrow\
       4\pi\int_0^\infty x^2\operatorname{csch}^2(\pi x)\,dx
        =\tfrac23 ,\qquad
     \sum_{j\ne0}\operatorname{csch}^4(z_j/2)=O(r^4).
$$
For the first limit use Riemann sums on fixed annuli with $j/r$ as argument. The omitted ball of radius $\epsilon$ costs $O(\epsilon)$ using $z_j\ge c |j|/r$, and the outer tail decreases exponentially. The integral uses $\operatorname{csch}^2(\pi x)=4\sum_{n\ge1}n e^{-2\pi n x}$. The fourth powers use the summability of $|j|^{-4}$. Taylor's remainder in the log is $O(\alpha_4^4 r^4)=o(r^3\alpha_4^2)$ in the range of (2). This proves the second line.

## 3. Reduction with additive accuracy

In the homogeneous coordinates of the wide trace proof write $A_i=(N^3d)^{1/4}a_i/N_i$ for the four three-vector columns. Thus
$$
          a_i=r^{1/4}A_i\ (i\le3),\qquad a_4=r^{-3/4}A_4,\qquad
          Q(A)=2\sum_{i<j}|A_i\times A_j|^2.
$$
The determinant of the change is one. Let $I(\sigma)$ denote the integral
$$
       I(\sigma)=\int_{\mathbb R^{3\times4}}
             e^{-Q(A)-\sigma |A_4|^2}\,dA,\qquad
                       \sigma=\frac43\sqrt{r^3/b}.                  \tag{4}
$$
We claim that the bracket multiplying $16 b^{-3}$ in the chart reduction [(12) of the refined trace](WILSON_SYM27_REFINED_TRACE.md#4-the-size-of-the-logarithmic-interval) equals $I(\sigma)+o(1)$.

Here are details addressing the growing log volume. In the retained charts the commuting approximation has columns within $O(b^{-c})$ of $a_i$, for some fixed $c>0$ by the strict margins of that proof. Reduce $\delta$ so polynomial losses in $r$ here leave a positive power. By the first inequality in (2) and the uniform lower comparison for the homogeneous action, the original integrand is bounded by
$$
            C\exp(-c' bQ(A)-c' r^{3/2}|A_4|^2).
$$
The same bound holds for the proposed replacement before rescaling $A\mapsto b^{1/4}A$. Put $R=|A|$. In a fixed narrow cone around rank one use the normal coordinates of the chart proof $A=\xi e v^t+Y$, $v\in S^3$, $e\in S^2$, $Y^te=Yv=0$. There $R\asymp\xi$, $Q\ge 2\xi^2 |Y|^2$, and $|A_4|^2\ge \xi^2 v_4^2$. The angular marginal of $v_4$ has bounded density. After the six normal integrals and multiplication by $b^3$, the region $R>A_*r^{-3/4}$ therefore costs
$$
          C\int_{c A_* r^{-3/4}}^\infty
                   \min(1,(r^{3/4}\xi)^{-1})\,\frac{d\xi}{\xi}
                     =O(1/A_*)
$$
for $A_*$ large. Outside that cone use $Q\ge c' R^4$ to obtain $o(1)$ there since $b/r^3\to\infty$.

Inside $R\le A_*r^{-3/4}$, with $A_*$ fixed, $|a_s|\le C A_*r^{-1/2}$ and $|a_4|\le A_*r^{-3/2}$. Thus we are inside the fixed disjoint inner chart as $r\to\infty$, except for its cross-product cutoff. Violating that cutoff has negligible integral by the strict margins of the chart proof, for either integrand. Use the second line of (2) and $S_{\rm hom}=Q(1+O(R))$. The absolute difference after multiplication by $b^3$ is bounded in integral by a constant times the integral against $b^3e^{-c'b Q(A)}dA$ of
$$
          b^{-c''}+r^3/d^2 + R\,bQ(A)
                         +r^{1/2} R^2+\epsilon_r r^{3/2}R^2 .
$$
Here the replacement of $\alpha$ by the norms of the corresponding columns costs a power of $b^{-1}$ after reducing $\delta$, and $\epsilon_r\to0$ can depend on $A_*$. The first two terms cost at most a constant times their size times $1+\log b$. For any fixed $q>0$ the integral of $R^q$ up to $R_*=A_*r^{-3/4}$ with that measure is $O_q(R_*^q)$ by the same normal integration and the bound $Q\gtrsim R^4$ off the cone. A factor $b Q$ is absorbed by reducing the Gaussian exponent. Thus the last three errors are $O_{A_*}(r^{-3/4}+r^{-1}+\epsilon_r)$. This proves the claim by first letting $b,r$ tend to infinity and then $A_*\to\infty$. No $o(1)$ relative error has been multiplied unchecked by the diverging logarithm.

## 4. An exact one-dimensional formula

For $\sigma>0$ set $d_0=\sigma/2$ and $F(R)=\int_0^1 e^{-R^4 z^2/2}dz$. Then
$$
        I(\sigma)=\frac{\pi^6}{2}\int_0^\infty
              (1+d_0/R^2)^{-3/2} F(R)\,\frac{dR}{R}.                \tag{5}
$$
To prove this orient $A_4$ along the third color axis, of length $h$ with element $4\pi h^2dh$. Write the other three columns as a square matrix with rows $x,y,z'$. The sum of squares of all spatial two-by-two minors is the same by rows and by columns. Thus the action in (4) is
$$
  2|x\times y|^2+2|x\times z'|^2+2|y\times z'|^2
                                  +(2R^2+\sigma)h^2,\qquad
       R^2=|x|^2+|y|^2 .
$$
The determinant of $R^2 I-xx^t-yy^t$ is $R^2|x\times y|^2$. Away from the null collinear set the $z'$ integral gives $(\pi/2)^{3/2}/(R|x\times y|)$. The $h$ integral gives $\pi^{3/2}(2R^2+\sigma)^{-3/2}$. With $|x|=R\cos\phi$, $|y|=R\sin\phi$ and angle $\theta$ between the rows, the remaining volume element after division by $R|x\times y|$ is $8\pi^2 R^2\sin\phi\cos\phi\,dR\,d\phi\,d\theta$. The integral of the first exponential against $\sin\phi\cos\phi\,d\phi\,d\theta$ over $[0,\pi/2]\times[0,\pi]$ is $(\pi/2) F(R)$. Indeed $\sin(2\phi)\sin\theta$ has the uniform distribution on $[0,1]$ for the normalized angle law, by spherical coordinates on a hemisphere. The factors give (5). Nonnegative integration justifies the order used.

For $d_0\downarrow0$ first replace $F$ by $\mathbf1_{R\le1}$. The resulting integral without the front constant is
$$
       \operatorname{arsinh}(1/\sqrt{d_0})-(1+d_0)^{-1/2}
          =\log2-\tfrac12\log d_0-1+\tfrac34 d_0+O(d_0^2).
$$
The remaining integral at $d_0=0$ equals
$$
       \int_0^\infty(F(R)-\mathbf1_{R\le1})\,\frac{dR}{R}
          =\frac14\int_0^1[-\gamma_{\rm E}+\log2-2\log z]\,dz
          =\frac{2+\log2-\gamma_{\rm E}}4 .
$$
Use $u=R^4z^2/2$ and the finite part
$\int_0^\infty(e^{-u}-\mathbf1_{u\le a})\,du/u=-\gamma_{\rm E}-\log a$.
The linear term in this remaining integral is
$$
   -\frac{3d_0}2\int_0^\infty (F(R)-\mathbf1_{R\le1})\frac{dR}{R^3}
     =-\frac{3d_0}2\left(\frac12-\sqrt{\pi/32}\right).
$$
For example $\int_0^\infty(1-e^{-cR^4})dR/R^3=\sqrt{\pi c}/2$ by integration by parts. The error is $O(d_0^2(1+|\log d_0|))$ by $1-F\le R^4/6$ and the two Taylor bounds $C\min(x,x^2)$ for the remainder of $(1+x)^{-3/2}$ through its linear term. Combining, with $q=b/r^3$,
$$
 \boxed{\displaystyle
    \frac8{\pi^6} I\!\left(\frac4{3\sqrt q}\right)
      =\log q+\log72-2-\gamma_{\rm E}
                  +\sqrt{\frac{\pi}{2q}}+O((1+\log q)/q).}           \tag{6}
$$
The square-root coefficient is for (4) alone.

Insert (6) and the additive estimate of §3 into the determinant calculation [§3 of the wide trace proof](WILSON_WIDE_TRACE.md#3-the-radial-interval-and-the-common-bulk-term). The other errors there before taking logs are relative $O(b^{-c'})$ after shrinking $\delta$, except for the Perron estimate which contributes $O(1/(r\log^2 b))$. Both are $o(1/\log b)$. Rounding the periods has the same required accuracy since $(r^3+\log b)/d$ times $\log b$ tends to zero. This proves (1).

## 5. Reproduction

The [ball program](scripts/wilson_wide_trace.py) evaluates (5) using
$F(R)=\sqrt{\pi/2}\operatorname{erf}(R^2/\sqrt2)/R^2$.
On $[0,4]$ it uses complex ball quadrature with a branch check for the denominator. On the remaining ray it integrates $(R^2+d_0)^{-3/2}$ explicitly and bounds the relative loss from the error function by $e^{-128}$. For $0<d_0\le1$ an absolute error bound after dropping the square-root term and remainder from (6) is $13 d_0/2$. Indeed the first elementary integral differs from its constant and logarithm by at most $3d_0/4$. Use $|1-(1+x)^{-3/2}|\le3x/2$ and $1-F\le R^4/6$ at small $R$ for the remaining error $7d_0/8$, then multiply by four. The program verifies this inequality at five inputs. At $q=10^{16}$ the difference after the log and constant, multiplied by $\sqrt q$, is enclosed in $[1.2533140830,1.2533140831]$.

