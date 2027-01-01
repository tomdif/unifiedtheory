# The sharp single-link time scale on growing Wilson boxes

28 December 2026 · Proof for review · [Local operator comparison](WILSON_LINK_RESOLVENT_COMPARISON.md) · [Earlier diffusion estimates](WILSON_CONDITIONAL_DYNAMICS_GUIDE.md) · [Corner obstruction](WILSON_LINK_CORNER_MODES.md)

## 1. What can be compared through refinement

Take homogeneous four-dimensional $SU(2)$ Wilson probability with coefficient $\beta$ for **half** the trace. Take $F$ to be the links touching an $m^4$ vertex cube. All periods exceed $4m+8$. The conditional operators act on $F$, leaving the exterior fixed. Norms and quadratic forms average over the true exterior. Write $P$ for expectation given that exterior and $V(h)=\|(1-P)h\|^2$. With the notation of [the local comparison](WILSON_LINK_RESOLVENT_COMPARISON.md#1-statement) let
$$
           A=m^2 H,\qquad C=\frac{m^2}{6\beta}\mathcal L.
$$
Thus $A$ accelerates the process with a separate rate-one resampling clock at every free link.

**Comparison.** Suppose $m,\beta\to\infty$ with $\log m=o(\beta)$. For each continuous function $\Phi$ on $[0,\infty]$,
$$
 \boxed{\displaystyle
    \sup_{|h|\le1}\|(\Phi(A)-\Phi(C))h\|_2=o(1).}                    \tag{1}
$$
Use real bounded readings with arbitrary exterior dependence. This comparison needs no gauge-invariance restriction or diffusion gap. In particular the two stationary conditional evolutions agree in this sense at each fixed positive scaled time. The range includes subexponential growth beyond the sizes at which the rates below have been identified.

**Sharp rate in the existing diffusion range.** Write $B=\sqrt\beta$. If
$$
         B\le m\le B^{1+1/2000},\qquad \min\text{ period}>400m,
$$
then on readings invariant under gauge transformations at the interior vertices, $|h|\le1$, the earlier Wilson diffusion estimates imply
$$
 \boxed{\displaystyle
    V(h)\ \le\ (1+O(B^{-1/1000}))\frac{2}{\pi^2}\langle h,A h\rangle
                                                   +O(B^{-\infty}).} \tag{2}
$$
The leading rate $\pi^2/2$ is optimal even allowing a uniform $o(1)$ additive error. For $m/B\to\infty$ the sharp statement also holds on **all** readings. The uniform error $O(B^{-\infty})$ means a bound by $C_D B^{-D}$ for every fixed $D$.

On these boxes the inverse-square coefficient $10$ in [the physical test](WILSON_REFERENCE_LINK_GAP.md#1-the-local-test) would therefore be false. The physical test uses a different sequence of boxes. Neither (1) nor (2) supplies a mass gap.

## 2. Rare faces and bounded resolvents

The [uniform plaquette insertion inequality](UnifiedTheory/Audit/WilsonOneBoxPlaquette.lean) gives
$\mathbb E\exp\{\beta(\operatorname{Re}(qP_p)-\operatorname{Re}P_p)\}\le1$
for each fixed unit quaternion $q$. This uses the fundamental representation at parameter $\beta/2$ in the [full trace convention](WILSON_ONE_BOX_LEAN.md). Integrate $q$ over Haar. The resulting estimate is
$$
       \mathbb E e^{\beta d_p^2/2}
          \le \left(\int e^{-\beta(1-\operatorname{Re}q)}dq\right)^{-1}
          \le C_0\beta^{3/2}\qquad (\beta\ge1).
$$
The last bound uses the geodesic ball of radius $1/\sqrt\beta$ on $S^3$. Let $M$ be the maximum of $d_p$ over plaquettes meeting $F$. There are $O(m^4)$ such faces, so
$$
       \mathbb P(M>t)\le C_1 m^4\beta^{3/2}e^{-\beta t^2/2}.         \tag{3}
$$
Take $\eta=(\log(m\beta)/\beta)^{1/4}=o(1)$, so $\mathbb P(M>\eta/2)$ beats every fixed inverse power of $m\beta$. Denote such errors by $\epsilon_\infty$ below. In the range of (2) one may instead use $\eta=B^{-1/2}$.

The exceptional set cannot be discarded in an integral of a squared gradient merely because the reading is bounded. We use only the gradient of a specific regularization there. Let $|h|\le1$ and
$$
          u=c_\beta(T+c_\beta)^{-1}h,\qquad
          |u|\le1,\qquad |Tu|\le 2 c_\beta .
$$
Take $\chi$ the piecewise linear ramp of $M$ from zero at $\eta/2$ to one at $\eta$. Its free gradient norm is at most $4/\eta$ almost everywhere, since a single face involves at most four unit-speed isometries. Test the weak equation against $\chi^2u$. Absorbing the cross term gives
$$
    \mathbb E\sum_i \chi^2 g_i |D_i u|^2
           \le 4c_\beta\mathbb P(M>\eta/2)
                 +4\mathbb E\sum_i g_i|D_i\chi|^2=\epsilon_\infty .
$$
Here $1/(18\beta)\le g_i\le1/(6\beta)$. On $M\le\eta$ we have $1/(6\beta)\le(1+\eta)g_i$. Consequently
$$
       \langle u,Cu\rangle\le(1+\eta)m^2\langle u,Tu\rangle
                                                        +\epsilon_\infty.
$$

## 3. Two form bounds and continuous functions

Put $q=(1+\eta)c_\beta$ and $p=(1-\eta^2/2)^{-1}$. For real $|h|\le1$,
$$
 \begin{aligned}
       \langle h,A h\rangle
         &\ge m^2\|h-u\|^2+q^{-1}\langle u,Cu\rangle-\epsilon_\infty\\
         &\ge \langle h,C(q+C/m^2)^{-1}h\rangle-\epsilon_\infty,\\
       \langle h,A h\rangle
         &\le p\langle h,C h\rangle+\epsilon_\infty .                \tag{4}
 \end{aligned}
$$
The first line uses [the smoothing identity](WILSON_LINK_RESOLVENT_COMPARISON.md#6-an-alternative-sufficient-inequality-at-physical-length). The second minimizes the quadratic cost over $u$ by spectral calculus. For the third, $r_i\ge6\beta(1-\eta^2/2)$ whenever $M\le\eta$, by projecting the staple sum onto the current quaternion. The event that this **staple** bound fails is measurable off link $i$. On that event charge conditional variance at most one, using (3) and summing. Otherwise use [the tilted-spin bound](WILSON_LINK_RESOLVENT_COMPARISON.md#2-sharp-tilted-spin-estimate). No such conditioning on the event $M\le\eta$ itself is allowed.

For $s>0$ fixed use the functional
$$
          J_D(v)=2\langle h,v\rangle-\|v\|^2-s\langle v,Dv\rangle .
$$
Its maximum for $D=A,C$ is attained at $v_D=(1+sD)^{-1}h$, bounded by one. By (4),
$$
    J_A(v_A)\le\langle h,(1+s C(q+C/m^2)^{-1})^{-1}h\rangle
                      +s\epsilon_\infty,\qquad
    J_A(v_C)\ge J_C(v_C)-(p-1)/4-s\epsilon_\infty ,
$$
using $sx/(1+sx)^2\le 1/4$. For $x\ge0$ the multiplier in the first upper bound exceeds $(1+sx)^{-1}$ by
$$
     \frac{sx(q-1+x/m^2)}{(q+x/m^2+sx)(1+sx)}
                    \le(q-1)/4+1/(s m^2).
$$
The difference $J_A(v_A)-J_A(v_C)$ is at least $\|v_A-v_C\|^2$. This proves (1) for resolvents. Take $s=1$, telescope powers using sup contractivity on the right and Hilbert contractivity on the left, and approximate continuous functions by polynomials in $(1+x)^{-1}$.

## 4. The sharp variance inequality

Use [the conditional variance bound](WILSON_CONDITIONAL_WILSON_VARIANCE.md#1-result) on $u$ from §2. The regularization preserves interior invariance. Smooth bounded approximation in the free factors is permissible, for instance by the ordinary conditional diffusion semigroup at times decreasing to zero, contracting in its form norm and converging there. Thus
$$
            V(u)\le \lambda^{-1}\langle u,Cu\rangle+\epsilon_\infty,
                  \qquad \lambda=(1-O(B^{-1/1000}))\pi^2/2 .
$$
In the first line of (4) use $\|(1-P)(h-u)\|\le\|h-u\|$ and complete the square on the centered space. This gives
$$
              \langle h,A h\rangle\ge
                 \frac{\lambda}{q+\lambda/m^2}V(h)-\epsilon_\infty .
$$
This proves (2), keeping the arbitrary-power error. When $m/B\to\infty$, [the star estimate](WILSON_LINK_RESOLVENT_COMPARISON.md#5-removing-gauge-charges-from-the-physical-test) gives a diverging scaled lower bound $m^2/(1+16\beta)$ on the remaining sector.

For optimality take a lowest [smooth conditional mode](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients) $f$ and set $h=\tanh(f/K)$ for a large fixed $K$. Then
$$
  \liminf K^2 V(h)=\operatorname{Var}(K\tanh(G/K)),\qquad
  \limsup K^2\langle h,A h\rangle\le\pi^2/2
$$
for $G$ standard normal. The first assertion follows from conditional convergence and the second from (4), the gradient bound for the mode, and the chain rule. The variance tends to one as $K\to\infty$, ruling out any fixed improvement. In particular a concrete obstruction to coefficient 10 is $h=\sin(f/2)$, giving
$$
       \liminf\big[V(h)-\langle h,A h\rangle/10\big]
              \ge (1-e^{-1/2})/2-\pi^2/80>0.073 .
$$
The same conclusion holds with $(m+1)^2$ in place of $m^2$.

These witnesses may use arbitrary exterior data. If only the collar of plaquettes meeting $F$ is allowed, condition the exterior on this collar and write it as a measurable function of the collar and an independent uniform seed. The inside law given the collar is independent of the rest of the exterior. Both the variance given the exterior and each single-link cost average the corresponding conditional quantity for the seeded test. Some fixed seed therefore achieves at least the mean deficit up to an arbitrarily small loss. This reduction uses the same seed for all link tests.

## 5. The bounded readings at higher rates

In the range of (2), for interior-invariant bounded readings the full list of finite rates with appreciable weight for $A$ is
$$
                \frac{\pi^2}{6}\{0,3,4,6,7,8,9,\ldots\}.
$$
Indeed [the earlier diffusion argument](WILSON_CONDITIONAL_RATE_QUANTIZATION.md#1-statement) gives this list for $C$. For any compact set avoiding the list, majorize its indicator by a continuous function supported in a bounded open set whose closure also avoids the list. Apply (1). The same proof with continuous minorants gives visibility at each listed rate. At endpoints off the list, continuous ramps and the compact-set exclusion show that the two interval projections agree up to $o(1)$ in the norm of (1). Thus the conditional Hermite expansion in the cited argument carries over after division of its rates by six. If $m/B\to\infty$, the same statements hold on all bounded readings by §4, with invariant coefficients evaluated on the gauge average.

These are implications of the existing analytic box estimates and the local comparison. The estimates on small boxes do not control the required physical-length sequence, and the factor six converts between two auxiliary stochastic clocks only.
