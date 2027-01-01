# How far a change of Wilson update rates can affect a local measurement

30 December 2026 (New York) · Analytic proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Propagation estimate](WILSON_HEAT_PROPAGATION.md) · [Wave bound](WILSON_LINK_WAVE_CONE.md) · [Interior memory](WILSON_LOG_TIME_MEMORY.md)

## 1. A comparison with the entire exterior frozen

Use the ordinary isotropic four-dimensional periodic $SU(2)$ Wilson law with $d$ ticks per physical unit. All periods in ticks are at least eight. Put $Q_i=1-P_i$ for conditional averaging in one geometric link. For deterministic rates $0\le a_i\le1$ define
$$
          L_a=d^2\sum_i a_i Q_i,\qquad S_t^a=\exp(-tL_a).
$$
The underlying probability law stays fixed, including when a rate becomes zero. Let $U$ be a product of four coordinate intervals, with circle distances in physical units. Use the midpoint of a link. Let $D_i$ be its maximum coordinate distance from the intervals. A reading supported on $U$ here means $Q_i f=0$ for $D_i>0$. The intervals may fill any of the coordinate circles.

Suppose $a,a'$ agree at all links with $D_i<R$. The rates can otherwise differ arbitrarily. For $\|f\|,\|g\|\le1$ supported on $U$, $0<\Delta<R$, $r=R-\Delta$ and fixed $t>0$, we obtain
$$
 \begin{split}
 \limsup_{d\to\infty}\|(S_t^a-S_t^{a'})f\|
       &\le \frac{12\sqrt{2t}}{\Delta}\exp[-r^2/(6t)],\\
 \limsup_{d\to\infty}|\langle g,(S_t^a-S_t^{a'})f\rangle|
       &\le C\left(\sqrt t/\Delta+(r^2/t)(1+r^2/t)\right)\exp[-2r^2/(3t)] .
 \end{split}                                                        \tag{1}
$$
The limsup allows all the data, including the readings and Wilson coefficient, to vary. These are bounds in ordinary $L^2$ of the finite laws. There is no hypothesis on mixing, the action coefficient, the number of active links, pressure, gauge symmetry of the readings or reconstruction. In particular the first estimate permits **every** exterior rate to be turned off, leaving just the local generator with the actual random pins. The second estimate concerns a signal that must travel out and back.

In the limiting wave identity the corresponding time intervals of insensitivity have radii $\sqrt{2/3}\,R$ and $2\sqrt{2/3}\,R$ respectively. Section 5 makes the spectral sense of this assertion precise.

## 2. Integrated energy away from the reading

Write $h_s=S_s^a f$ and $E_J(s)=d^2\sum_{i\in J}a_i\|Q_i h_s\|^2$, using $E$ for the full sum. For any real weights $w_i$ put $W_w=d^2\sum_i a_i w_i^2\|Q_i h_s\|^2$. Use $L_{aw}$ for the linear combination even when the auxiliary weights exceed one. Direct differentiation gives
$$
 W_w'=-2\|L_{aw} h_s\|^2
     -d^4\sum_{i,j}a_i a_j(w_i-w_j)^2
                               \Re\langle Q_i h_s,Q_j h_s\rangle .  \tag{2}
$$
For distinct noncofacial links the projections commute, hence the inner product is nonnegative. On the remaining ordered pairs bound its negative by half the sum of the two squared norms.

For a single coordinate let $d_i$ be the distance from its interval and take $w_i=\sinh(z d_i)$, $z>0$. As in [the weighted heat proof](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter),
$$
 W_w'\le A_d(z)(W_w+E),\quad
 A_d(z)=d^2\max\{2(e^{z/d}-1)^2+4(e^{z/(2d)}-1)^2,\
                              12(e^{z/(2d)}-1)^2\}\longrightarrow3z^2 .
$$
Indeed the cofacial row in that coordinate has either two distances $1/d$ and four $1/(2d)$, or twelve $1/(2d)$, with the remaining distances zero. Taking distances to an interval can only decrease the differences. Use $|w_i-w_j|\le(e^{z|d_i-d_j|}-1)\sqrt{1+w_i^2}$ and its reverse. Rate weights on the other endpoint are at most one.

Since $W_w(0)=0$, integrating the differential bound and changing order gives
$$
   \int_0^t (W_w+E)(s)\,ds\le
       \int_0^t e^{A_d(z)(t-s)}E(s)\,ds\le \tfrac12 e^{A_d(z)t}.
$$
Use $\int E\le\|f\|^2/2$ and $1+w_i^2=\cosh^2(z d_i)$. For the time-weighted version note $W_w(s)\le A_d(z)e^{A_d(z)s}/2$ from the same differential inequality. Summing over the four possible coordinates gives, with $A=A_d(z)$,
$$
 \begin{split}
     \int_0^t E_{\{D_i\ge l\}}(s)\,ds
                             &\le8\exp[-2zl+At],\\
     \int_0^t e^{-As} E_{\{D_i\ge l\}}(s)\,ds
                             &\le8(1+At)\exp[-2zl].
 \end{split}                                                        \tag{3}
$$
There is no cost proportional to the number of links on a section.

## 3. Controlling the change of generator in norm

Let $0\le w_i\le1$ vanish for $D_i\le r$. Suppose on every cofacial edge in both orders we have
$$
                     a_j(w_i-w_j)^2\le M^2/d^2.
$$
Any edge with a nonzero difference has both endpoints at $D\ge r-1/d$. Each link has at most 18 cofacial neighbors. Keep the first term in (2), integrate and use (3). Since $W_w(0)=0$ and $W_w(t)\ge0$,
$$
       \int_0^t\|L_{aw}S_s^a f\|^2\,ds
            \le9M^2\int_0^t E_{\{D_i\ge r-1/d\}}(s)\,ds
            \le72M^2 e^{-2z(r-1/d)+A_d(z)t} .                      \tag{4}
$$
This bound on the squared norm of the **sum** avoids a loss from either the number of links or the accelerated rate. Duhamel's identity, contraction and Cauchy–Schwarz now give
$$
    \|(S_t^a-S_t^{a(1-w)})f\|
                      \le\sqrt{72t}\, M e^{-z(r-1/d)+A_d(z)t/2}.
$$
For the first line of (1) take $w_i$ linear in $D_i$ from zero at $r$ to one at $R$, clipped outside that interval. Then $M=1/\Delta$. Both evolutions compare to the same tapered generator. Add the two bounds, pass to the mesh upper limit and choose $z=r/(3t)$.

## 4. Two interior readings and the zero-rate endpoint

Now use $x_i=\min(1,\max(0,(R-D_i)/\Delta))$ and $v_i=x_i^4$. For $0\le u\le1$ write $b_i(u)=v_i+u(1-v_i)$ and $H(u)=L_{ab(u)}$. The operator at zero is common to both rate lists. Fix $0<u_0<1$. For $u\ge u_0$ differentiate $\langle g,e^{-tH(u)}f\rangle$ under the time integral in the Duhamel formula. The insertion is $L_{a(1-v)}$, supported at $D_i\ge r$, with rates at most $u^{-1}a_i b_i(u)$. By Cauchy–Schwarz first in links and then in time, its derivative in absolute value is at most
$$
 \begin{split}
 \frac1u\int_0^t\sqrt{E_{\rm far}^{g,u}(t-s)E_{\rm far}^{f,u}(s)}\,ds
       &\le\frac{8}{u}(1+A_d(z)t)\exp[-2zr+A_d(z)t/2].
 \end{split}                                                        \tag{5}
$$
Here the energies on $D_i\ge r$ use $H(u)$. The time-weighted inequality in (3) gives the factor $e^{A_d(z)t/2}$ because the two times add to $t$. Integration costs $\log(1/u_0)$.

It remains to compare $u_0$ to **zero**, where the bound in (5) is not integrable. Put $u=u_0$, $b_i=b_i(u)$ and
$$
                     w_i=\frac{u(1-v_i)}{b_i}.
$$
Then $a_i b_i(1-w_i)=a_i v_i$. We verify the edge condition of §3 for base rates $a_i b_i$ with $M=8u^{1/4}/\Delta$. Along an edge order $x=x_i\le y=x_j$. Write $b_x=x^4+u(1-x^4)$ and similarly for $b_y$. We have $y-x\le1/(d\Delta)$, $b_y-b_x\le4/(d\Delta)$, and $b_x\ge u$. At fixed $u,\Delta$ this gives $b_y\le2b_x$ for sufficiently large $d$. Therefore
$$
 \sqrt{b_y}|w_i-w_j|
   =\frac{u(y^4-x^4)}{b_x\sqrt{b_y}}
   \le\frac{8u y^3}{b_y^{3/2}}(y-x)
   \le 8u^{1/4}(y-x).
$$
The last inequality uses $u,y^4\le b_y$. The larger endpoint bounds both orders, including links with zero original rate. By (4) with $z=0$ the cost in norm is at most $8\sqrt{72t}\,u_0^{1/4}/\Delta$.

Set $z=2r/(3t)$ in (5) and $u_0=\exp(-8r^2/(3t))$ in the endpoint estimate. First take the mesh limit at these fixed parameters. Then both exponents give $-2r^2/(3t)$. Applying this comparison to each list gives the second line of (1). In particular this argument does not require control at meshes uniform in arbitrarily small $u_0$.

## 5. A precise wave statement

For the same $f$ and **any** unit-norm $g$ take weak subsequential limits on $[0,\infty]$ of
$$
       \nu_d=\langle g,(E_{L_a}-E_{L_{a'}})f\rangle .
$$
The total mass is zero, total variation at most two. Under the hypotheses of the first line of (1) put $T=\sqrt{2/3}\,R$. If $g$ is also supported on $U$, take $T=2\sqrt{2/3}\,R$. Then every limit satisfies
$$
      \nu(\{\infty\})=0,\qquad
      \boxed{\displaystyle \int\cos(s\sqrt x)\,d\nu(x)=0
                                       \quad (|s|\le T).}           \tag{6}
$$
To see this, fix any $0<T'<T$. Choose $\Delta$ so the Gaussian exponent in (1) strictly exceeds $(T')^2/(4t)$. Absorb the polynomial factor for $0<t\le1$ into the excess. Thus $|\int e^{-tx}\,d\nu|\le C_{T'} e^{-(T')^2/(4t)}$ there. First take $t\downarrow0$ to rule out mass at infinity by the zero total mass. Apply the [Gaussian support argument](WILSON_LINK_WAVE_CONE.md#3-from-real-heat-times-to-a-support-interval) to the bounded continuous cosine integral. Explicitly, its integral against $e^{-v s^2}ds$ on $s\ge0$ is $O(v^{-1/2}e^{-v(T')^2})$ at large $v$. The moments of its $e^{-s^2}ds$-weighted pushforward under $s\mapsto e^{-s^2}$ give a Stieltjes transform extending across $(e^{-(T')^2},1]$. Testing the imaginary part against compactly supported continuous functions proves vanishing on that interval, separately for real and imaginary measures. Continuity and $T'\uparrow T$ give (6).

For example let $\phi(x)=\int_{-T}^T p(s)\cos(s\sqrt x)\,ds$ for an integrable $p$. It is continuous through infinity with value zero. For the shorter $T$ the **norm** of $(\phi(L_a)-\phi(L_{a'}))f$ tends to zero, by taking the normalized discrepancy as $g$ along any violating sequence. For the longer $T$ this conclusion holds for interior matrix elements. Equation (6) does not assert pointwise convergence of the unintegrated finite-mesh cosines.

## 6. Consequences for a local conditional experiment

Set $a=1$ and $a'_i={\bf1}_{\{D_i<R\}}$. Denote the latter region by $B$ and its conditional averaging by $P_B$. With $g=f$, the stopped pairing is exactly
$$
          \langle f,S_{2t}^{a'} f\rangle
             =\|P_B f\|^2+\|S_t^{a'} f-P_B f\|^2 .                  \tag{7}
$$
This uses projection onto exterior readings, which are fixed by the stopped semigroup. Its second term is the mean conditional variance of the conditional heat prediction after time $t$. One runs **only** the updates in $B$. For $t=c\log R$ and $\Delta=R/2$, (1) applied at $2t$ bounds the discrepancy from the full pairing by less than any fixed inverse power of $R$ as $R$ increases after refinement. The [interior test](WILSON_LOG_TIME_MEMORY.md#1-a-test-on-the-interior-with-all-other-links-frozen) controls the first term using exterior information and identifies the estimate still needed on the second. Neither (1) nor (6) gives long-time forgetting by itself.

[Finite checks](scripts/wilson_tapered_heat_checks.py) · [Record](data/wilson_tapered_heat_checks.json) · [15 Lean deductions](UnifiedTheory/Audit/WilsonTaperedHeatBounds.lean) · [Axiom queries](scripts/CheckWilsonTaperedHeatBounds.lean)

The finite checks use interacting sign rings, including comparisons to direct heat matrices, and scalar rate inequalities. They do not formalize the limiting argument or evaluate the Wilson mass.
