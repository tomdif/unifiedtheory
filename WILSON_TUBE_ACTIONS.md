# Center actions on the square tube

23 December 2026 AST · Proof for review · [Rectangular limit](WILSON_TUBE_ASPECT.md) · [Cubic actions](WILSON_SYM27_ACTION_BOUNDS.md) · [Square gap criterion](WILSON_SQUARE_GAP.md)

## 1. Scope and enclosures

This checks the explicit angular potential in [Route E's square tube computation](mass_gap_swarm_20261221/route_e_redteam/verify_pillar4_square_tube_2d.py) by a second method. It includes the series tails, the endpoint and the quadrature error. With $d\in\{1,2,3\}$ periodic spatial directions, write
$$
 V_d(\alpha)=\frac{2}{\pi^2}\sum_{m\in\mathbb Z^d\setminus\{0\}}
 \frac{1-\cos(2m\cdot\alpha)}{|m|^4},\qquad
 v_{d,k}(x)=V_d(x e_k),\qquad
 S_{d,k}=2\sqrt{2k}\int_0^{\pi/2}\sqrt{v_{d,k}(x)}\,dx ,
$$
where $e_k$ has $k$ initial ones followed by zeros. The angle $\pi$ changes the center sign. The following lower endpoints are rounded down, with **one unit of the last decimal** sufficient for the upper endpoint.

| Quantity | Lower endpoint |
|---|---:|
| $S_{1,1}$ | 2.686166082866232840777675 |
| $S_{2,1}$ | 3.647677686610245024572035 |
| $S_{2,2}$ | 6.205078840583142405360813 |
| $2S_{2,1}-S_{2,2}$ | 1.090276532637347643783257 |

[Script](scripts/wilson_tube_actions.py) · [Machine-readable intervals](data/wilson_tube_actions.json). Run `python3 -B scripts/wilson_tube_actions.py` with python-flint. In one dimension, twice integrating the Fourier series for a quadratic gives $v_{1,1}(x)=4x^2(\pi-x)^2/(3\pi^2)$ on $[0,\pi]$, so $S_{1,1}=\sqrt2\pi^2/(3\sqrt3)$.

These constants are exact minima for paths in the indicated angular model with line element $\sqrt{2V_d}\,|d\alpha|$. Indeed, set
$$
 \Theta_t(x)=\sum_{n\in\mathbb Z}e^{-tn^2}\cos(2nx),\qquad
 R_t(x)=\Theta_t(x)/\Theta_t(0).
$$
Poisson summation gives $\Theta_t(x)=\sqrt{\pi/t}\sum_l e^{-(x-\pi l)^2/t}$. Thus $0<R_t(x)\le1$, with equality to one only on $\pi\mathbb Z$. Use $|m|^{-4}=\int_0^\infty t e^{-t|m|^2}dt$. The angular factor at heat time $t$ is $1-\prod_i R_t(\alpha_i)$, with positive weight $2t\Theta_t(0)^d/\pi^2$. The arithmetic-geometric mean inequality gives
$$
 V_d(\alpha)\ge k^{-1}\sum_{i=1}^k v_{d,k}(\alpha_i).
$$
Integrate against the gradient with components $\sqrt{2v_{d,k}(\alpha_i)/k}$ on the changing coordinates and zero elsewhere. The straight diagonal realizes equality. Reflections and periodicity allow folding into $[0,\pi]^d$. For each $0<x<\pi$, $1-R<1-R^2<2(1-R)$, so
$$
 \sqrt2\,S_{d,1}<S_{d,2}<2S_{d,1}\qquad(d=2,3).
$$
Also $S_{d,k}$ strictly increases with $d$ at fixed $k$, by the extra $\Theta_t(0)>1$ factor.

## 2. Fourier reduction and the logarithmic endpoint

For $d=2$ collect the modes by $n=m\cdot e_k>0$. Their weight is
$$
 A_{k,n}=\sum_{m\cdot e_k=n}|m|^{-4}
 =\frac{\pi k}{2n^3}\frac{1+r}{1-r}
   +\frac{\pi^2}{2n^2}\frac{4r}{(1-r)^2},
 \qquad r=(-1)^{(k-1)n}e^{-2\pi n/k}.
$$
For $k=1$ the squared length is $n^2+l^2$, and for $k=2$ it is $2[(l-n/2)^2+(n/2)^2]$. Sum $[(l-h)^2+b^2]^{-1}$ by Poisson, obtaining $\pi b^{-1}\sum_{j\in\mathbb Z}e^{-2\pi b|j|}\cos(2\pi jh)$, and apply $-(2b)^{-1}\partial_b$. In both cases the sum is geometric before differentiation.

The potential is $(4/\pi^2)\sum_{n\ge1}A_{k,n}(1-\cos 2nx)$. Its slowly decaying part uses
$$
 T(x)=\sum_{n\ge1}(1-\cos 2nx)/n^3,\qquad T''(x)=-4\log(2\sin x).
$$
Use Abel damping or local uniform convergence of the second derivative on $(0,\pi)$. Both $T(0)$ and $T'(0)$ vanish. Integrating the Euler product expansion of the logarithm gives, for $0<x\le\pi/2$,
$$
 \frac{T(x)}{x^2}=3-2\log(2x)+
 4\sum_{m\ge1}\frac{\zeta(2m)(x/\pi)^{2m}}{m(2m+1)(2m+2)}.
$$
In terms of $\operatorname{sinc}(x)=\sin(x)/x$ this gives
$$
 \frac{v_{2,k}(x)}{x^2}=\frac{2k}{\pi}\frac{T(x)}{x^2}
 +\sum_{n\ge1}\left[\frac{8kr}{\pi n(1-r)}+\frac{16r}{(1-r)^2}\right]
 \operatorname{sinc}^2(nx). \tag{1}
$$
In particular $v_{2,k}(x)=a_k x^2\log(1/x)+b_k x^2+O(x^4)$, with $a_k=4k/\pi$. The remainder follows from exponential summability with two extra powers of $n$.

## 3. Error budget

Cut the two sums in (1) at $N=65$ and $M=28$. On the real integration interval the pointwise error in $v_{2,k}/x^2$ is bounded by
$$
 \epsilon=8\cdot4^{-N}+27e^{-\pi(M+1)}<10^{-36}.
$$
Indeed $\zeta(2m)\le2$, $x/\pi\le1/2$, $|r|\le e^{-\pi n}$, and the bracket in (1) has modulus at most $25e^{-\pi n}$. Summing geometric tails gives the bound. The two modes $\pm(1,0)$ alone give $v_{2,k}/x^2\ge32/\pi^4>1/4$ by the chord bound for $\sin x$. Hence the square root error is at most $2\epsilon$. Before multiplication by $2\sqrt{2k}$ the integrated error is at most $2\epsilon\pi^2/8$.

Put $x=(\pi/2)e^{-t}$. The script integrates $x^2\sqrt{v_{2,k}/x^2}$ with (1) truncated on $0\le t\le68$, using 192-bit Arb complex ball integration with the analyticity check passed to the square root. All other functions of $t$ in the transformed truncation are entire. The quadrature error is part of the returned ball. Summing over maximum-norm shells of $8j$ points gives $V_2\le32\zeta(3)/\pi^2<6$. Thus the omitted contribution to the action is at most $10(\pi/2)e^{-68}$. The decimal endpoints include both analytic errors. Agreement between two graded quadratures by itself would leave these errors open.

## 4. What the two actions determine

For an auxiliary nearest-neighbor model of two Ising signs with bond energy
$-J(\sigma\sigma'+\tau\tau')-K\sigma\sigma'\tau\tau'$, the two bond penalties are $2J+2K$ and $4J$. Setting them to $\sqrt b S_{2,1}$ and $\sqrt b S_{2,2}$ determines $J,K$ uniquely with $0<K<J$. This fits two numbers. A reduction of the four-dimensional measure would additionally have to bound interactions among several bonds, fluctuations outside the commuting angles, and the neutral spectrum. Neither the auxiliary critical point nor a Wilson transfer gap follows from this fit.

There is also an elementary exact diagnostic for the Ising stack in Route E. Write $f(r)=\log Z_{\rm Ising}(1,r)$ and $c=\pi/12$. The stated pressures give, at $r=s/a$,
$$
 s^2[p_2(s,a)-p_1(a)]=2c+r(f(r)-cr).
$$
Modular symmetry $f(r)=f(1/r)$ gives $f'(1)=0$. At the square the derivative in $r$ is
$$
 f(1)-2c\ge \log(1+e^{-\pi/4})-c>0.1138510664,
$$
by retaining the first two terms in the positive trace. Thus the real-period monotonicity (A76) fails locally. The revised Route E script also detects an increase. With a unique longest spatial side $x$ and other sides $y,z$, the normalized time trace of the stack has leading excited term $yz\,e^{-\pi t/(4x)}$. This multiplicity need not be an integer for real lengths. The integer-sheet construction and the continuation in lengths have different hypotheses. For a separate example with integer spectra at real lengths see [the companion modular construction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/sharp.md).
