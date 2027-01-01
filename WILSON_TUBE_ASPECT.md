# Center changes on a rectangular three-torus approaching a long tube

23 December 2026 AST · Analytic proof for review · [Square tube constants](WILSON_TUBE_ACTIONS.md) · [Cubic actions](WILSON_SYM27_DIAGONAL_RUNS.md) · [Physical gap test](WILSON_SQUARE_GAP.md)

## 1. Statement within the angular model

Measure spatial lengths in units of the short side. The periods are $(1,1,s)$, $s\ge1$. Denote the two short holonomy angles by $\mathbf x=(x_1,x_2)$ and the long one by $z$. Use the rectangular version of the flat winding potential,
$$
 V_s^{\rm box}(\mathbf x,z)=\frac{2s}{\pi^2}
 \sum_{(m,j)\in\mathbb Z^2\times\mathbb Z\setminus\{(0,0)\}}
 \frac{1-\cos(2m\cdot\mathbf x+2jz)}{(|m|^2+s^2j^2)^2}.
 \tag{1}
$$
Here the exclusion means the zero vector of $\mathbb Z^3$. For example, (1) follows by integrating the difference of the two continuum Gaussian heat traces with shifts $(2\mathbf x,2z/s)$ and zero, using momenta $2\pi(n_1,n_2,n_3/s)$ and continuous time momentum. With the two charged colors and two polarizations, the coefficient after the real Gaussian factor $1/2$ is 2. The Poisson trace per unit time has multiplier $s/(4\pi t)^2$. Integrating with $dt/t$ uses $\int_0^\infty e^{-R^2/(4t)}dt/t^3=16/R^4$. Equivalently one may start with the absolutely convergent definition (1).

The kinetic form is $s|d\mathbf x|^2+s^{-1}dz^2$, volume times the squares of the changes in the constant connections. Set $U_s=2V_s^{\rm box}/s$. Let $A_s(k,p)$ be the infimum of
$$
   \int \sqrt{U_s(\mathbf x,z)}\,\sqrt{s^2|d\mathbf x|^2+dz^2}           \tag{2}
$$
over absolutely continuous paths from zero to $(\pi e_k,p\pi)$, where $e_0=(0,0)$, $e_1=(1,0)$, $e_2=(1,1)$ and $p=0,1$. Angles can be folded into $[0,\pi]$ by independent reflection and periodicity. The normalization gives $A_1(k,p)=S_{3,k+p}$ for nontrivial changes. There is no bare coupling factor in (2).

Write $Q=V_2$ in the notation of [the square tube](WILSON_TUBE_ACTIONS.md), $v_k(x)=Q(xe_k)$, $a_k=4k/\pi$, $B=2\pi/3$, $L=\log s$. For $k=1,2$ define
$$
 C_k=\lim_{\delta\downarrow0}\left[
 \int_{\delta}^{\pi-\delta}\frac{dx}{\sqrt{v_k(x)}}-
 \frac{4}{\sqrt{a_k}}\sqrt{\log(1/\delta)}\right].
$$
**Theorem.** As $s\to\infty$ these limits exist and
$$
 \begin{aligned}
 A_s(0,1)&=\frac{\pi^{5/2}}{\sqrt8\,s}(1+O(e^{-cs})),\\
 A_s(k,0)&=s S_{2,k}+B\sqrt{2\pi}\,\frac{\sqrt L}{s}
       +\frac{B\sqrt{2k}}{2s}C_k+O\!\left(\frac1{s\sqrt L}\right),\\
 A_s(k,1)-A_s(k,0)&\sim \frac{\pi^2}{2\sqrt{2\pi}\,s\sqrt L}.
 \end{aligned}                                                       \tag{3}
$$
Thus in the variational problem, a long sign change added to a short one has a vanishing fraction of the long sign's separate action. Both short channels have the same coefficient of $\sqrt L/s$ and the same leading additional cost. The proof of the last line allows arbitrary departures from the short diagonal.

## 2. Winding decomposition

Separate the term $j=0$ in (1). Then
$$
 V_s^{\rm box}=s Q+s^{-1}W_s,\quad
 W_s=\frac{2s^2}{\pi^2}\sum_{j\ne0}
 \big[K_{s|j|}(0)-\cos(2jz)K_{s|j|}(\mathbf x)\big],
$$
where
$$
 K_b(\mathbf x)=\sum_{m\in\mathbb Z^2}
 \frac{\cos(2m\cdot\mathbf x)}{(|m|^2+b^2)^2}
 =\frac{\pi}{b^2}\sum_{n\in\mathbb Z^2}\phi(b|\mathbf x-\pi n|),
 \qquad \phi(r)=\int_0^\infty e^{-u-r^2/u}\,du .                     \tag{4}
$$
Use the heat integral for the squared denominator and two-dimensional Poisson summation, then $u=b^2t$. Since $\phi(0)=1$ and $0<\phi(r)\le2e^{-\sqrt2 r}$ by $u/2+r^2/u\ge\sqrt2 r$, all image sums away from the nearest lattice points have uniform exponential control. Put $d=\operatorname{dist}(\mathbf x,\pi\mathbb Z^2)$. For $s\ge1$ the bounds that will be used are
$$
 \begin{split}
 0\le W_s&\le C,\qquad |W_s-B|\le C e^{-csd},\\
 0\le W_s(\mathbf x,z)-W_s(\mathbf x,0)&\le C e^{-csd},\\
 W_s(0,z)&=(4/\pi)z(\pi-z)(1+O(e^{-cs})),\quad 0\le z\le\pi,\\
 W_s(\mathbf x,0)&\le C(sd)^{1/2}.
 \end{split}                                                         \tag{5}
$$
Indeed $K_b(0)=\pi b^{-2}(1+O(e^{-c b}))$, $0\le K_b(\mathbf x)\le C b^{-2}e^{-cbd}$ and $(2/\pi)\sum_{j\ne0}j^{-2}=B$. At $\mathbf x=0$ the factors $1-\cos(2jz)$ are nonnegative, so the third estimate is relative, by the elementary cosine series. For the last one use $1-\cos(2m\cdot\mathbf x)\le C|m|^{1/2}d^{1/2}$ within the $j\ne0$ sum. The sum over $m$ of $|m|^{1/2}(|m|^2+b^2)^{-2}$ is $O(b^{-3/2})$ for $b\ge1$ by splitting the shells at $b$. Sum $|j|^{-3/2}$.

## 3. Pure changes and the endpoint correction

Write $u_{s,k}(x)=U_s(x e_k,0)$. The heat representation of (1) has factor
$1-R_t(x_1)R_t(x_2)R_{s^2t}(z)$ with weight $(4/\pi^2)t\Theta_t(0)^2\Theta_{s^2t}(0)$ for $U_s$. The functions $R,\Theta$ are as in [the square proof](WILSON_TUBE_ACTIONS.md#1-scope-and-enclosures). Hence
$$
 U_s(\mathbf x,z)\ge U_s(0,z),\qquad
 U_s(\mathbf x,z)\ge U_s(\mathbf x,0)\ge k^{-1}\sum_{i=1}^k u_{s,k}(x_i).
 \tag{6}
$$
Use gradients with components $s\sqrt{u_{s,k}/k}$ on the changing short axes or $\sqrt{U_s(0,z)}$ on the long axis. Each has squared norm in the dual of $s^2|d\mathbf x|^2+dz^2$ at most $U_s$. Equality along the corresponding straight line gives
$$
 A_s(0,1)=\int_0^\pi \sqrt{U_s(0,z)}\,dz,\qquad
 A_s(k,0)=s\sqrt k\int_0^\pi\sqrt{u_{s,k}(x)}\,dx.                   \tag{7}
$$
The first formula with (5) gives (3) since $\int_0^\pi \sqrt{z(\pi-z)}\,dz=\pi^3/8$.

Abbreviate $W=W_s(xe_k,0)$ and $v=v_k(x)$. Rationalization gives
$$
 A_s(k,0)-sS_{2,k}=\frac{\sqrt{2k}}s
        \int_0^\pi \frac{W\,dx}{\sqrt{v+W/s^2}+\sqrt v}.               \tag{8}
$$
From (1) of the square proof,
$v=x^2[a_k\log(1/x)+b_k+O(x^2)]$ near zero and identically so at the reflected endpoint. On $0<x<1/s$ the integral in (8), before the prefactor, is bounded by
$C\int_0^{1/s}(sx)^{1/2}\,dx/(x\sqrt L)=O(L^{-1/2})$.
The other end is symmetric. On $I_s=[1/s,\pi-1/s]$ the replacement of the denominator by $2\sqrt v$ costs at most $Cs^{-2}\int_{I_s}v^{-3/2}\,dx=O(L^{-3/2})$. To see this split at distance $s^{-1/2}$ from each endpoint and use $v\ge c x^2 L$ in the near part and $v\ge c x^2$ up to the midpoint elsewhere. The same split and (5) give an $O(L^{-1/2})$ error for replacing $W$ by $B$ in the numerator. Finally
$$
 \int_{I_s}\frac{dx}{\sqrt v}
      =\frac4{\sqrt{a_k}}\sqrt L+C_k+O(L^{-1/2})
$$
by integrating the leading endpoint term and bounding the difference there by $C/[x\log^{3/2}(1/x)]$. This proves existence of $C_k$ and the short expansion, since $2\sqrt{2k}/\sqrt{a_k}=\sqrt{2\pi}$.

## 4. Mixed changes, upper bound

Put $u=u_{s,k}$ and $I'_s=[L/s,\pi-L/s]$. For $I$ equal to either $I_s$ or $I'_s$,
$$
 J(I)=\int_I u^{-1/2}\,dx \sim \frac4{\sqrt{2a_k}}\sqrt L
                       =\sqrt{2\pi/k}\sqrt L.                         \tag{9}
$$
Indeed $u=2v+O(s^{-2})$ and $s^2v\gtrsim L$ on $I_s$. Removing the two extra endpoint strips costs $O(\log L/\sqrt L)$.

Take the straight short diagonal $\mathbf x=xe_k$, and let the long angle increase from zero to $\pi$ on $I'_s$ with
$$
 z'(x)=\pi/[J(I'_s)\sqrt{u(x)}].
$$
It stays constant outside. Here $s^2 u\ge c L^3$ on $I'_s$, so $|z'|/s$ is bounded. Changing the potential from $u$ to $U_s(xe_k,z)$ costs in (2) at most $C s^{-1}e^{-c L}J(I'_s)=o(1/(s\sqrt L))$ by (5). Outside $I'_s$ it costs zero. Using $\sqrt{1+h}\le1+h/2$ with $h=z'^2/(ks^2)$ bounds the remaining excess by
$$
 \frac1{2s\sqrt k}\int_{I'_s}\sqrt{u}\, z'^2 dx
       =\frac{\pi^2}{2s\sqrt{k}\,J(I'_s)}.                           \tag{10}
$$

## 5. Mixed changes, lower bound

Fix $\eta>0$ and put $\lambda=\eta/(s\sqrt L)$ and $q(z)=\min(\lambda,\sqrt{U_s(0,z)})$. Write $\bar x=\min(x,\pi-x)$ on $[0,\pi]$. Use
$$
 \chi(x)=\begin{cases}k&\bar x\le1/s,\\1&\bar x>1/s,\end{cases}
 \qquad
 w(x)=\sqrt{(u(x)-\chi(x)\lambda^2)_+}.
$$
We claim that for all large $s$ the following inequality holds on the entire folded box,
$$
         k^{-1}\sum_{i=1}^k w(x_i)^2+q(z)^2\le U_s(\mathbf x,z).       \tag{11}
$$
If all $w$ vanish, use the first part of (6). If all are positive, each subtraction is at least $\lambda^2$ and the second part of (6) suffices. If one positive $w$ occurs in $\bar x\le1/s$, its subtraction alone is $k\lambda^2$ and again suffices. The remaining possibility has $k=2$, one positive coordinate with $x=\bar x_i>1/s$, and one zero with $y=\bar x_j$ satisfying $u(y)\le2\lambda^2$. In particular $y\le C_\eta/(sL)$, by $u\ge2v$ and the endpoint expansion (first use $v\gtrsim y^2$, then $\log(1/y)\gtrsim L$).

There is extra slack in (6) in this case. At $z=0$ the heat formula gives exactly
$$
 U_s(x,y,0)-\tfrac12\big[u(x)+u(y)\big]
 =\frac{2}{\pi^2}\int_0^\infty t\Theta_t(0)^2\Theta_{s^2t}(0)
                              (R_t(x)-R_t(y))^2\,dt .                \tag{12}
$$
For sufficiently small $x$, take $x^2\le t\le2x^2$. Poisson summation gives $R_t(x)\le e^{-1/2}+O(e^{-c/x^2})$, while $R_t(y)\ge e^{-y^2/t}/(1+C e^{-c/x^2})$. Since $y/x\le C_\eta/L$, their difference in absolute value is uniformly bounded below on this interval for large $s$ and small fixed upper cutoff on $x$. Also $t\Theta_t(0)^2\ge\pi$ and $\Theta_{s^2t}(0)\ge1$. This gives a lower bound $c x^2$. For $x$ bounded away from zero, restrict to $1\le t\le2$ and use compactness and strict $R_t(x)<1$ while $y\to0$. In either case the slack is at least $c/s^2>\lambda^2$ eventually. This proves (11).

Integrate the exact differential of
$$
 \frac{s}{\sqrt k}\sum_{i=1}^k\int_0^{x_i}w(v)\,dv
                  +\int_0^z q(v)\,dv .
$$
Its dual norm bound is (11). The jump at $\bar x=1/s$ does not affect the line integral, since a coordinate derivative vanishes almost everywhere on each level set of that coordinate. By (5) and dominated convergence, $\int_0^\pi q=\pi\lambda(1+o(1))$. The short loss relative to (7) is
$$
 s\sqrt k\int_0^\pi (\sqrt u-w)\,dx
        =\frac{s\sqrt k\,\lambda^2}{2} J(I_s)(1+o(1)).                \tag{13}
$$
On the interior this follows by uniform Taylor expansion, since $\lambda^2/u=O(L^{-2})$. On $\bar x<1/(s\sqrt L)$ the difference is at most $\sqrt k\,\lambda$, with integrated loss including the prefactor $O(\lambda/\sqrt L)$. On the rest of $\bar x\le1/s$ the difference is bounded by $k\lambda^2/\sqrt u\le C\lambda^2/(\bar x\sqrt L)$, giving $O_\eta(\lambda\log L/L)$ after integration. Thus neither strip contributes to leading order.

Combining (9), (11) and (13),
$$
 \liminf_{s\to\infty}s\sqrt L\,[A_s(k,1)-A_s(k,0)]
 \ \ge\ \pi\eta-\tfrac12\sqrt{2\pi}\,\eta^2 .
$$
Taking $\eta=\sqrt{\pi/2}$ gives exactly the upper limit in (10), proving the last line of (3).

## 6. Interpretation

The positive correction (8) is present at every finite $s$, since the nonzero longitudinal windings have positive cost at interior short angles. Thus the action $s S_{2,1}$ in a proposed tunneling estimate is a leading long-tube term. At $s=1$ the one-sign value is $S_{3,1}\simeq6.232$ and the coefficient $S_{2,1}\simeq3.648$ is different. Even in an exponent postulated to be $\sqrt b\,A_s(k,0)$, neglecting the first correction would require $\sqrt{b\log s}/s\to0$ for a vanishing **absolute** error in that exponent. For a relative error the requirement is weaker.

The inequalities above concern holonomy paths with the kinetic form of the flat manifold. Transferring (3) to actual spectral splittings requires a uniform reduction to this manifold, including the long-direction modes. The earlier fixed-cube calculation alone gives no such uniform estimate. The large-cross-section lower bound on all sectors in the square gap criterion is a further infrared problem.
