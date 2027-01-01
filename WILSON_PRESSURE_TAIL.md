# A uniform test for a gap above an unknown number of levels

[Purity and truncation](WILSON_PURITY_ANGLE.md) · [Stationary wall records](WILSON_PRESSURE_WALL.md) · [Ordered levels](WILSON_SCALE_CLOSURE.md) · [Four-period theorem](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md)

The condition below allows arbitrarily small purity. The price is that the estimate must hold on the whole tail of large **physical** sizes. The threshold is an absolute constant independent of how many levels survive. One test uses only three ordinary partition functions on each spatial cube. A weaker version uses the operator norm of a polynomial in the transfer. Both are conditional. I have no upper bound meeting either threshold for the refining Wilson dynamics.

## 1. Two tests and their scope

Use the symmetric positive rectangular readings [K1344](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) above a fixed length $R$, with a common full bulk subtraction,
$$
 Z(t,X)=\sum_i e^{t\eta_i(X)},\qquad
 h(X)=\eta_1(X)\ge0,\qquad \eta_1\ge\eta_2\ge\cdots .
$$
The lists count integer multiplicities, with finite sums at every $t>R$. Use the ordered level comparison [§3, (7)](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) including local absolute continuity and constant rank. Put $W(L)=Z(L,L,L,L)$ and $c(L)=Lh(L,L,L)$. For the tests in this section assume also $\log W(L)=o(L^4)$, as follows for instance from [the bulk pressure bounds](WILSON_BULK_TRACE.md#2-a-two-sided-remainder).

On the spatial cube of side $L$, take $s=L/2$, $Z_j=Z(js,L,L,L)$ and set
$$
 \pi_i=\frac{e^{s\eta_i}}{Z_1},\qquad
 \Pi=\frac{Z_2}{Z_1^2}=\sum_i\pi_i^2,\qquad r_i=\frac{\pi_i}{\Pi},\qquad
 \mathcal J(L)=\sup_i |r_i^2-r_i| .
$$
There exists an absolute $\epsilon_0>0$ such that
$$
 \boxed{\qquad \limsup_{L\to\infty}\mathcal J(L)<\epsilon_0 \qquad}       \tag{1}
$$
implies the conclusion [K1346](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md). For some finite $k\ge1$, some $\mu>0$ and all sufficiently large $a=\min X$ with $\max X\le4a$,
$$
 \max_{i\le k}a|\eta_i(X)|\le e^{-\mu a},\qquad
                  \eta_{k+1}(X)\le-\mu.                             \tag{2}
$$
Use $-\infty$ for a missing exponent. In particular $W(L)\to k$. The threshold is existential and the rate can depend on the extraction.

A sufficient scalar hypothesis, with another absolute $\epsilon_1>0$, is
$$
 \boxed{\qquad \limsup_{L\to\infty}
    \frac{1}{\Pi}\left(\frac{Z_1Z_3}{Z_2^2}-1\right)<\epsilon_1 .\qquad}   \tag{3}
$$
Indeed the expression equals $\sum_i r_i(r_i-1)^2$. If the sum is at most $\epsilon<1$ then $r_1\le1+\sqrt\epsilon$ since $\max\pi_i\ge\Pi$, and $\mathcal J^2\le(1+\sqrt\epsilon)\epsilon$. All these quantities are invariant under adding a common constant to the exponents on the given cube.

[Gemini's Wave 4, Theorem 4.1](mass_gap_swarm_20261221/route_a_pressure/WAVE4_ADJOINT_SEED.md) studies variance and the precision needed to infer a nearly integral trace at one size. Here the individual levels need only fall into two separated bands of **fixed** widths, uniformly in the possible rank. A trace error proportional to the rank is allowed initially. The improvement comes from the propagation across sizes in §§3–5. It uses the interpolation idea of K1352 in the four-period theorem, with a tail sum at a clock depending on the longest spatial side.

## 2. From an almost projection to two separated bands

Suppose $\mathcal J\le\epsilon$ on the tail for a small fixed $\epsilon$. Each $r_i$ is either at most $2\epsilon$ or within $2\epsilon$ of one, by splitting at $1/2$. The number $k$ in the upper group is finite and at least one. It is constant there by continuity of each ordered $r_i$ and exclusion of $1/2$. The equality $\sum r_i=\sum r_i^2$ gives
$$
 (1-2\epsilon)\sum_{i>k}r_i
 \le\sum_{i>k}r_i(1-r_i)=\sum_{i\le k}r_i(r_i-1)
 \le 2\epsilon(1+2\epsilon)k .                                      \tag{4}
$$
Write $E_i=L(\eta_1-\eta_i)=2\log(r_1/r_i)$, $z=\sum_i e^{-E_i}$ and $Y=\log z$. For $i\le k$, $0\le E_i\le C\epsilon$, and for $i>k$, $E_i\ge2\log(1/(2\epsilon))$. In view of (4), $e^{-E_i}=(r_i/r_1)^2$ and $r^2|\log r|\le C r$ for $0<r<1$,
$$
 |Y-\log k|\le C\epsilon,\qquad z^{-1}\sum_i E_i e^{-E_i}\le C\epsilon .
$$
All constants $C$ below are absolute and may change between estimates.

It matters that the same pressure has four readings. Put $u=\log L$, $F(u)=\log W(L)$ and let $S(u)=Y+z^{-1}\sum E_i e^{-E_i}$ be the entropy at period $L$. Differentiating the four clocks equally as in [K1347 and the following identity](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) gives $F'=4(F-S)$. Since $e^{-4u}F(u)\to0$,
$$
 F(u)=4\int_0^\infty e^{-4v}S(u+v)\,dv=\log k+O(\epsilon).
$$
Thus $0\le c(L)=F-Y\le C\epsilon$. With $D_i=-L\eta_i=E_i-c(L)$ we obtain
$$
             \max_{i\le k}|D_i|\le\delta,\qquad D_{k+1}\ge M           \tag{5}
$$
on every sufficiently large cube, for any prescribed absolute $\delta>0$ and $M<\infty$ by taking $\epsilon$ sufficiently small. A missing $D_{k+1}$ is $+\infty$.

## 3. A sufficient condition on the cube levels alone

We now prove that (5) by itself implies (2) for sufficiently small absolute $\delta$ and sufficiently large absolute $M$. We can drop the subvolume growth assumption on $\log W$ in this part. Take $\delta\le1$ and $M\ge1$. First, $c(L)\le\delta$ and
$$
 \frac{dW}{d\log L}=-4\sum_iD_i e^{-D_i}
       \le4k\delta e^\delta-4M(W-k e^\delta).
$$
Hence eventually $W\le Ck$. By K1347 the normalized pressure decreases in each side, and enlarging a cube of side $a$ to a rectangle $Y$ costs in $\log Z$ at most $(\prod Y_i/a^4-1)c(a)$. Consequently $Z\le Ck$ eventually on every rectangle of aspect at most two.

For spatial triples let $a=\min X$, $b=\max X$, $D_i(X)=-a\eta_i(X)$. For $b\le2a$, go from $(a,a,a)$ to $X$ by changing two coordinates one at a time. For each such coordinate $x$ with spectators $Y$ the ordered comparison gives
$$
 |\partial_x\eta_i(x,Y)|\le \frac{2h(x,Y)}x+
                   \frac{h(a/2,Y)-\eta_i(x,Y)}{x-a/2}.
$$
For $a$ large, K1347 gives $a h(x,Y)\le4\delta$ and $a h(a/2,Y)\le32\delta$ by comparison to spatial cubes of sides $a$ and $a/2$, respectively. Thus in the variable $x/a$ the absolute derivative of $D_i$ is at most $72\delta+2|D_i|$. Integrating the log of $36\delta+|D_i|$ in either direction costs at most four over both segments. Since $D_i\ge-4\delta$, (5) yields, throughout these triples,
$$
 \max_{i\le k}|D_i(X)|\le\sigma,\qquad D_{k+1}(X)\ge m,\qquad
 \sigma=37 e^4\delta,\quad m=e^{-4}M-36\delta.                      \tag{6}
$$
Take $\sigma$ small and $m$ large, with absolute choices specified by absorption below.

## 4. Controlling the first two moments without a rank factor

Let $\mathcal X_L$ denote triples with $a\ge L$ and $b\le2a$. For $X\in\mathcal X_L$ define
$$
 q(X)=b/2,\qquad E(t,X)=\sum_{i>k} e^{-(t/a)D_i(X)},\qquad
 M_j(X)=\sum_{i\le k} D_i(X)^j,\quad j=1,2 .
$$
Use the decreasing suprema
$$
 H(L)=\sup_{\mathcal X_L} E(q(X),X),\qquad U(L)=\sup_{\mathcal X_L}M_2(X).
$$
Both are finite for large $L$. In fact $U\le k\sigma^2$ and the rectangles $(q(X),X)$ have aspect two and minimum at least $L/2$. When $t\ge5q(X)/4$, (6) gives $E(t,X)\le e^{-m/8}H(L)$ because $q(X)\ge a/2$. For $1/2\le t/a\le2$, Taylor's formula gives
$$
 Z(t,X)-k=-(t/a) M_1(X)+\tfrac12(t/a)^2 M_2(X)
                     +O(\sigma U(L))+E(t,X).                       \tag{7}
$$
The bound uses $\sum_{i\le k}|D_i|^3\le\sigma M_2$, with no error proportional to $k$ alone. Put $V(L)=\sigma U(L)+e^{-m/8}H(L)$.

**Interior rectangles.** For a four-tuple $Y$ with $\ell=\min Y\ge L$ and aspect at most $3/2$, we claim
$$
                         |Z(Y)-k|\le C V(L).                        \tag{8}
$$
Indeed in each reading $t/q(X)\ge4/3$. On dividing (7) by the product of the four lengths, $G(Y)=(Z(Y)-k)/\prod Y_i$ agrees with an affine function of the clock, at fixed spectators, up to $C V(L)/\ell^4$.

Here are the details passing from separate affine approximations to (8). Use $p=21/20$ so $p^6\le3/2$. For each of $p^jY$, $0\le j\le5$, replace arbitrary coordinates by the same two nodes $p^5\ell,p^6\ell$. All such points stay in $[p^j\ell,(3/2)p^j\ell]^4$. Successive affine interpolation in each coordinate therefore approximates $G$ at all six points by the same polynomial of degree at most one in each coordinate, with error $C V(L)/\ell^4$. The interpolation coefficients are bounded by absolute constants since the node gap is a fixed multiple of $\ell$. On the diagonal ray this polynomial has degree at most four. Thus, with $S_p G(Y)=G(pY)$,
$$
 \left|\prod_{j=0}^4(S_p-p^j)G(Y)\right|\le C V(L)/\ell^4.
$$
On $p^nY$ the right side gains $p^{-4n}$. Every intermediate difference tends to zero by the uniform bound on $Z$ from §3. Invert the factors successively using
$g_n=-\sum_{v\ge n}p^{-j(v+1-n)}f_v$ when $g_{n+1}-p^jg_n=f_n$ and $g_n\to0$. The geometric sums preserve the $p^{-4n}$ bound, proving (8).

**Reaching the entire spatial range.** Fix $t/a=5/4$ or $11/8$ and consider $Z(t,a,x,y)$ for $a\le x,y\le2a$. First hold $y\le3a/2$. For $5a/4\le x\le2a$ read $x$ as time. The new spatial triple has minimum $a$ and $q\le a$, so (7) agrees with a quadratic in $x/a$ up to $CV(L)$. At $x/a=5/4,11/8,3/2$, (8) applies. Quadratic interpolation at those three nodes extends the bound to $x\le2a$, using (8) directly for $x<5a/4$. Now fix any such $x$. The same argument in $y$ extends from $y\le3a/2$ to $y\le2a$ because the three node values were just bounded and the new $q$ remains at most $a$.

In the original orientation both chosen $t$ obey $t\ge5q/4$. Solving the two independent linear equations (7) at these clocks gives
$$
 \sup_{\mathcal X_L}|M_1|+U(L)\le C V(L).
$$
Choose $\sigma$ so small that $C\sigma<1/2$. Then the left side is at most $C' e^{-m/8} H(L)$. This also bounds the absolute deviation of the **low** part of $Z(t,X)$ from $k$ throughout $1/2\le t/a\le2$, even at $t=q(X)$.

## 5. A contraction by changing the clock

Order the spatial triple as $X=(a,x,b)$ and take $t=b/2$. Read the same rectangle with clock $b$ and spatial triple $X'=(b/2,a,x)\in\mathcal X_{L/2}$. Now $b/\min X'=2$ and $b/q(X')=2b/x\ge2$. The low estimate of §4 and the high tail at this later clock give
$$
 |Z(t,X)-k|=|Z(b,X')-k|\le C e^{-m/8}H(L/2).
$$
The original low part contributes $k+O(e^{-m/8}H(L))$ by §4. Subtracting it and taking the supremum proves
$$
                   H(L)\le C e^{-m/8}H(L/2).                        \tag{9}
$$
The constant is independent of $m,\sigma,k$. Choose $m$ so large that the factor is below $1/2$. Iteration from a finite starting supremum gives $H(L)\to0$ and hence $U(L)\to0$. In particular $c(L)^2\le U(L)$ and $W(L)\to k$. The hypotheses of K1345 now hold, giving (2), with this same $k$ by the limit of $W$.

This argument uses neither a prescribed upper bound for $k$ nor a limiting rate in (1), (3) or (5). Its contrapositive rules out a fixed sufficiently small error on **every** large size in any gapless extraction obeying the hypotheses.

## 6. Operational versions and the remaining Wilson issue

At a fixed physical $L$, write $A=P^{n/4}$ for the positive Perron-normalized transfer on a spatial cube of $n$ ticks with $4\mid n$, $n/D\to L$ for $D$ ticks per physical unit. For any nonzero self-adjoint Hilbert–Schmidt $B$ define
$$
 p(B)=\frac{\operatorname{Tr}B^4}{(\operatorname{Tr}B^2)^2},\qquad
 R_B=\frac{B^2\operatorname{Tr}B^2}{\operatorname{Tr}B^4},\qquad
 J(B)=\|R_B^2-R_B\|_{\rm op}.
$$
The eigenvalues of $R_A$ are exactly the finite-cutoff $r_i$. For the physical limit use convergence of the normalized traces at all fixed multiples of $L/2$ on the common extraction. This also gives convergence $J(A)\to\mathcal J(L)$. Indeed $\operatorname{Tr}R_A^d$ converges to $\sum r_i^d$ for every positive integer $d$. The finite measures placing mass $r_i$ at $r_i$ have uniformly bounded support and mass at fixed $L$. Polynomial approximation gives weak convergence. Any spurious subsequential limit of eigenvalues away from zero would carry positive mass, and each nonzero limiting atom must be approximated. This proves convergence of the supremum for the continuous function $|r^2-r|$ vanishing at zero.

* **Stationary observations.** In [the wall setting, §§1–2](WILSON_PRESSURE_WALL.md), put $B=M_{n/4}$ for the pair likelihood operator of the actual Wilson wall records. Equation (2) there gives the same limiting power sums under its earlier-clock bounds. Thus $J(B)$ gives (1) after the mesh limit. For (3) the corresponding expression is
$$
 \frac{(\operatorname{Tr}B^2)^2}{\operatorname{Tr}B^4}
 \left(\frac{\operatorname{Tr}B^2\operatorname{Tr}B^6}
                  {(\operatorname{Tr}B^4)^2}-1\right).
$$
* **Truncated kernels.** Suppose $\|A-G\|_2\le\epsilon\|A\|_2$ with self-adjoint $G\ne0$. Put $\rho=2\epsilon/\sqrt{p(G)}$. If $J(G)\le1$ and $\rho\le1/64$, then
$$
                         J(A)\le J(G)+336\rho .                    \tag{10}
$$
To verify this, normalize $A,G$ separately to Hilbert–Schmidt norm one, writing the results as $X,Y$. Then $\|X-Y\|_2\le2\epsilon$. Write $p=p(G)\le1$. Since $\|Y^2/p\|_{\rm op}\le2$, we have $\|Y\|_{\rm op}\le\sqrt{2p}$ and $\|X\|_{\rm op}\le(\sqrt2+\rho)\sqrt p$. Thus $\|X^2-Y^2\|_2\le4\rho p$ and $|p(A)-p|\le(2\sqrt p+4\rho p)4\rho p\le12\rho p$. Dividing the squared operators by their respective purities gives $\|R_A-R_G\|_{\rm op}\le28\rho/(1-12\rho)\le56\rho$. The two operator norms are at most three and two, respectively, so factoring the difference of the squares by telescoping proves (10). This estimate requires the truncation error to reflect the purity. Its purpose differs from [the high-purity threshold](WILSON_PURITY_ANGLE.md), which works at a single size and gives a quantitative finite-cutoff gap there.

For the Wilson application all rectangles use the same actual isotropic coefficient on each reference, with periodic untwisted integrals in all sectors. Assume the [A6 reference bound and common physical extraction](WILSON_SCALE_CLOSURE.md#5-the-remaining-wilson-input). Take the mesh limit at each fixed physical size before sending $L$ to infinity. With the ordered limits, local approximation, reconstruction and density hypotheses cited there, (2) implies $E_H((0,\mu))=0$ for the chosen continuum fields. Vacuum uniqueness requires separate work. In particular, a gapless reconstructed limit under those hypotheses must have $\limsup\mathcal J\ge\epsilon_0$ and the limsup in (3) at least $\epsilon_1$. No estimate here establishes smallness of either quantity on the actual Wilson tail.

## 7. Why a scalar test pays one inverse purity

Within these rectangular assumptions the exponent of $\Pi$ in (3) is sharp for an absolute threshold. Use the [compact Maxwell partition function, (7)–(8)](WILSON_MAXWELL_OBSTRUCTION.md#4-fixed-physical-sizes-and-the-continuum-trace) at a fixed positive coupling. For each positive integer $N$ take the direct sum
$$
                   Z^{(N)}(Y)=N+Z_{\rm Maxwell}(Y).
$$
This adds $N$ exponent-zero states in every clock reading. All four readings remain positive discrete power sums with the same subtraction. The largest exponent is still the unique Maxwell top $h(X)>0$. Scale invariance gives bounded cube trace for each $N$ and $Lh(L,L,L)=h(1,1,1)>0$, precluding (2). There are also the original Maxwell oscillator excitations at energies proportional to $1/L$. The ordered comparison applies as in §1. In particular adding constant zero branches is consistent with the individual inequality since $h\ge0$.

Write $z_j=Z_{\rm Maxwell}(j/2,1,1,1)$, so $Z^{(N)}_j=N+z_j$ for **all** $L$. The purity and curvature are
$$
 \Pi_N=\frac{N+z_2}{(N+z_1)^2},\qquad
 d_N=\frac{N(z_1+z_3-2z_2)+z_1 z_3-z_2^2}{(N+z_2)^2}.
$$
The coefficient $z_1+z_3-2z_2=\sum_i v_i(v_i-1)^2$ with $v_i=e^{\eta_i(1,1,1)/2}$ for Maxwell is finite and strictly positive by the top term. Hence $d_N/\Pi_N$ tends to this positive coefficient, whereas $d_N/\Pi_N^\alpha\to0$ for every $\alpha<1$. For any such power and any proposed positive universal ceiling, a **fixed** sufficiently large $N$ meets the ceiling at every size while remaining gapless. Even exact constancy in the common scale of all these statistics, hence zero total variation along that scale, holds in the example. This obstruction concerns the rectangular assumptions. The direct sum supplies no assertion about the allowed sectors of the Wilson action.
