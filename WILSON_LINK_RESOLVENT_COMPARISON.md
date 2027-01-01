# A local comparison for single-link Wilson updates at any volume

28 December 2026 · Proof for review · [Physical patch test](WILSON_REFERENCE_LINK_GAP.md) · [Sharp rate on smaller boxes](WILSON_LINK_RATE_SCALING.md) · [Controls](scripts/wilson_link_resolvent_checks.py)

## 1. Statement

Use the unit three-sphere metric and the four-dimensional Wilson probability proportional to $\exp(-S)$ with
$$
         S=\beta\sum_p (1-\operatorname{Re}P_p),\qquad \beta>0.
$$
Here $P_p$ is a plaquette quaternion and the real part is half the trace. Use a periodic lattice with periods at least five. Take any free link set $F$, with **arbitrary** pins on all other links. Use one orientation per link. Write $D_i$ for the gradient, $D_i^*$ for its adjoint under this conditional law, $Q_i$ for identity minus averaging just link $i$ given everything else, $H=\sum_{i\in F}Q_i$, and $\mathcal L=\sum_{i\in F}D_i^*D_i$. All sums over links below use free links. Put
$$
  \begin{aligned}
     d_p&=|1-P_p|,\qquad k_i=6+\sum_{p\ni i}d_p,\qquad g_i=1/(\beta k_i),\\
     T&=\sum_i D_i^*g_iD_i,\qquad c_\beta=1+1/(12\beta),\\
     r_i&=\beta\,|\text{sum of the six unit staples at }i|,\qquad
     R=\sum_i D_i^*\frac{1}{\max(3,r_i+1/2)}D_i .
  \end{aligned}
$$
Choose the staple convention so that the conditional log density at $i$ is the Euclidean scalar product of its quaternion with $\beta$ times the sum. In particular $r_i$ is independent of that link.

The following comparisons hold in quadratic-form order.
$$
 \boxed{\displaystyle
      T(T+c_\beta)^{-1}\ \preceq\ H\ \preceq\ R,\qquad
      \mathcal L(\mathcal L+14\beta)^{-1}\ \preceq\ H .}            \tag{1}
$$
For the first inequality the variation of $g_i$ itself is included. No condition on the largest plaquette angle appears. At flat configurations both diffusion coefficients are asymptotic to $1/(6\beta)$ for large $\beta$. At arbitrary configurations $6\le k_i\le18$. The rates in (1) describe conditional updates, with no physical time interpretation by themselves.

## 2. Sharp tilted-spin estimate

On $S^3$ with density proportional to $e^{rt}$, $t$ the first coordinate and $r\ge0$, the diffusion gap satisfies
$$
      \max(3,r+1/2)\ \le\ \lambda(r)\ \le\ r+1/2+O(1/r)
                    \quad\text{as }r\to\infty,                      \tag{2}
$$
where the lower bound holds at every $r$. The uniform 3 follows from [the tilted-spin proof](WILSON_STAPLE_WALL.md#5-from-conditional-updates-to-diffusion). Here are the additional details for the growing bound.

Put $a=1-t^2$ and $w_1=e^{rt}a^{3/2}$. For the part of zero angular mean on each $S^2$ latitude, substitute $f=\sqrt a\,\psi$ and use angular gap 2. For a first nonconstant radial eigenfunction use $\psi=f'$ and differentiate its eigenvalue equation. As in the cited proof the required Rayleigh bounds are for
$$
         \int\big(a|\psi'|^2+(3+jrt)|\psi|^2\big)w_1\,dt,
                  \qquad j=1,2
$$
respectively, with squared norm in the same weight. First use $j=1$. Completing the square gives the identity
$$
 \int\left[a\left|\psi'+\frac{\psi}{1+t}\right|^2+
       \left(r+\frac12+\frac{1-t}{2(1+t)}\right)|\psi|^2\right]w_1\,dt
            =\int\left[a|\psi'|^2+(3+rt)|\psi|^2\right]w_1\,dt .
$$
Indeed $(a w_1)'=(ra-5t)w_1$. The boundary term vanishes since $\psi$ is bounded for the smooth tests under consideration and $a w_1/(1+t)$ vanishes at both ends. For $j=2$ put $v=e^{rt/2}\psi$. In weight $a^{3/2}$ the transformed potential is
$$
              3+r^2a/4+(j-5/2)rt
$$
with the same kinetic coefficient $a$. The potential at $j=2$ is the convex combination with weights $2/3,1/3$ of the potential at $j=1$ and its reflection. The $j=1$ square applies also to the reflected test after the conjugation. This proves the lower bound and hence $H\preceq R$ by conditioning.

For sharpness use a transverse coordinate. Its variance is $\mathbb E a/3=\mathbb E t/r$ by integration by parts, and its Dirichlet energy is one minus its variance. For $r\ge1$, substitution $s=r(1-t)$ in $e^{rt}\sqrt a\,dt$ yields $\mathbb E(1-t)^2=O(r^{-2})$ by comparison with $e^{-s}\sqrt{s}$ and a denominator bound on $0<s<1$. Thus $2(1-\mathbb E t)=3\mathbb E t/r+O(r^{-2})$. The quotient $r/\mathbb E t-1$ proves the upper asymptotic.

## 3. A signed face calculation

Let $w_i$ be any link vectors, setting them to zero on pins. Write $S_{ij}$ for the mixed covariant Hessian. The ordered sum satisfies
$$
       \sum_{i\ne j}\langle w_i,S_{ij}w_j\rangle
                         \ge-\beta\sum_i k_i|w_i|^2.                \tag{3}
$$
This is pointwise. For one face use the parallel frames of [the signed face proof](WILSON_BALL_SHELL.md#3-signed-plaquette-estimate) and $P=\cos\theta+I\sin\theta$, $0\le\theta\le\pi$. For $i<j$ the entry after division by $\beta$ is
$\cos\theta\,u_i\cdot u_j+\sin\theta\, I\cdot(u_i\times u_j)$
where $u_i$ is the rotated oriented variation. In the axial direction the eigenvalues are $3\cos\theta,-\cos\theta$ with the latter repeated three times. Both are at least $-1-d$ for $d=2\sin(\theta/2)$, since $4+d-3d^2/2=(2-d)(2+3d/2)$.

On the perpendicular complex plane extend by $u_{i+4}=e^{2\mathrm i\theta}u_i$. For shift angle $\phi=\theta/2+j\pi/2$, $j=0,1,2,3$, the eigenvalue is
$$
           2\cos(\phi-\theta)+(-1)^j .
$$
The first term counts the two adjacent sides, the other term counts the opposite side once. The two even values are $1\pm2\cos(\theta/2)$, the odd ones $-1\pm d$. Thus the smallest eigenvalue on the full face is exactly $-1-d$. The endpoint angles follow by continuity. Summing proves (3).

A second bound for the same sum replaces every $k_i$ by 14. For explanation, the signed face proof cited above with adjacent weight 1 and opposite weight 2 costs 16 per link after its vertex correction. With adjacent weight 1 and opposite weight 0, the row bound costs 12 per link. Averaging gives 14. Both arguments extend by zero on pins, including all incident faces and both endpoints of each free link.

## 4. Distributing the diffusion over the links

First replace $d_p$ in $g_i$ by $\sqrt{d_p^2+\epsilon^2}$ with $\epsilon>0$, keeping $k_i$ in (3) unchanged. Call the smoothed coefficients $g_i$ temporarily. For smooth $f$ set $v_i=D_i f$, $w_i=g_i v_i$, $T_i f=D_i^*w_i$, $T=\sum T_i$. Conditional integration gives $Q_i T_i f=T_i f$. Two integrations by parts for distinct links give
$$
 \langle T_i f,T_j f\rangle
     =\mathbb E\big[\langle D_j w_i,D_i w_j\rangle+
                                  \langle w_i,S_{ij} w_j\rangle\big].
$$
Tensor indices are matched by transposing the second mixed derivative. To check the sign, commute $D_j$ past $D_i^*$ in $D_jD_i^*w_i$. The logarithmic derivative in the adjoint contributes $+S_{ji}w_i$, and the product connection has zero cross curvature.

Identify both mixed derivatives with tensors in the same order. They equal $g_i(Y+A)$ and $g_j(Y+B)$ respectively, for $Y=D_iD_jf$, $A=v_i\otimes D_j\log g_i$, $B=D_i\log g_j\otimes v_j$. Their inner product is at least
$$
        -g_i g_j |A-B|^2/4\ \ge\ -g_i g_j (|A|^2+|B|^2)/2 .
$$
Every distinct neighbor occurs in at most one common plaquette. Quaternion multiplication and inversion are isometries, so $|D_j\log g_i|\le1/6$ on at most 18 other links and it vanishes elsewhere. The use of **ordered pairs** thus costs at most
$$
       \sum_i g_i |v_i|^2\sum_{j\ne i}g_j |D_j\log g_i|^2
                       \le \frac1{12\beta}\sum_i g_i |v_i|^2 .
$$
The Hessian cost in (3) is bounded by $\sum_i g_i |v_i|^2$ since $\beta k_i g_i\le1$. Expanding the square of the sum now gives
$$
                \sum_i\|T_i f\|^2
                     \le\|Tf\|^2+c_\beta\langle f,Tf\rangle.       \tag{4}
$$
For unit mobility the derivative correction vanishes and the second bound in §3 gives the same inequality for $\mathcal L$ with $14\beta$.

For every $h$,
$$
  \langle h,Hh\rangle\ \ge\
     2\langle h,Tf\rangle-\sum_i\|T_i f\|^2
       \ \ge\ 2\langle h,Tf\rangle-\|Tf\|^2-c_\beta\langle f,Tf\rangle .
$$
The first step is $\sum_i\|Q_i h-T_i f\|^2\ge0$. Take $f=(T+c_\beta)^{-1}h$, first for smooth $h$ using compact ellipticity, then by density. This proves the two lower bounds. To pass to the unsmoothed $g_i$, the positive form coefficients converge uniformly and stay bounded below at fixed $\beta$ for $\epsilon\le1$. Subtract the two resolvent equations in weak form and test with the difference. Cauchy–Schwarz gives convergence in the first Sobolev norm. This proves (1).

## 5. Removing gauge charges from the physical test

For one interior vertex $x$ let $A_x$ be Haar averaging over gauge changes there. All eight incident links are free. On the orthogonal complement of its range,
$$
     \boxed{\displaystyle H\ \succeq\ (1+16\beta)^{-1}.}            \tag{5}
$$
Indeed use only the eight links of its star. The diffusion on those links costs at least $3/8$ on this complement. Apply the Haar gap 3 along the orbit and integrate over the configuration. The squared gradient along the orbit is at most eight times the sum of the squared link gradients by Cauchy–Schwarz. The star diffusion commutes with $A_x$. Each of these links has only six cofacial neighbors in the star, so the unit-mobility proof of (4) uses $6\beta$ by the row bound. The lower comparison gives $(3/8)/(3/8+6\beta)$, proving (5). This argument holds even on conditioning on all other links.

All $A_x$ commute, and each $Q_i$ commutes with every such gauge change by covariance of the conditional probability. Thus (5) holds on the orthogonal complement of the range of $A=\prod_x A_x$ over any interior vertex set. Decompose by the first failed projection in a fixed ordering. For $H_w=\sum_i w_i Q_i$ with fixed positive weights the bound is multiplied by $\min_i w_i$.

In [the reference inequality (1)](WILSON_REFERENCE_LINK_GAP.md#1-the-local-test) write $b_*$ for the desired local coefficient. Whenever
$$
                 L^2\min_i w_i\ \ge\ b_*(1+16\beta),
$$
the supremum of the deficit is **exactly unchanged** by restricting to interior-gauge-invariant readings. The averaging $h\mapsto Ah$ preserves the sup bound, the two forms split orthogonally, and the discarded part has zero conditional mean and nonpositive deficit. This works for every exterior separately. In particular it applies eventually for the unweighted test if $\beta=o(L^2)$ and for the weights with floor $1/(2L)$ if $\beta=o(L)$.

## 6. An alternative sufficient inequality at physical length

Keep the other assumptions of [the reference argument](WILSON_REFERENCE_LINK_GAP.md) and suppose $\beta\to\infty$, $\beta=o(L^2)$. For the unweighted row it suffices to prove, for invariant real $|f|\le1$,
$$
     V(f)\ \le\ \frac{L^2}{b_*}
              \mathbb E\sum_i\frac{|D_i f|^2}{\beta(6+\sum_{p\ni i}d_p)}
                                  +o(1)                           \tag{6}
$$
uniformly in the indicated class, with the actual reference boundary average. Here $V$ is expected conditional variance. The Sobolev class suffices, or use smooth fiber tests and bounded approximation. To see the implication, put $f=c_\beta(T+c_\beta)^{-1}h$. This is a gauge-equivariant Markov average, hence preserves invariance and the sup bound. Its energy satisfies
$$
       \|h-f\|^2+c_\beta^{-1}\langle f,Tf\rangle
             =\langle h,T(T+c_\beta)^{-1}h\rangle\le\langle h,Hh\rangle.
$$
A positive deficit for the reference test requires $\langle h,Hh\rangle\le b_*/L^2$. For these $h$, $V(h)\le V(f)+2\sqrt{b_*}/L$ by orthogonal projection and contractivity. Apply (6) and use $c_\beta-1=o(1)$. The exceptional additive error still tends to zero. Then apply §5.

In particular $b_*=10$ in (6) would suffice for the conditional mass $\sqrt2/(3a)$ of that argument. **Inequality (6) on a physical patch is open.** The comparison is independent of volume but does not bound collective diffusion rates there.
