# What can be removed from the Wilson ball test

30 December 2026 (New York) · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Network bound](WILSON_CONNECTED_LINK_CHAINS.md) · [Full target](WILSON_SHRINKING_BALL.md) · [Additive gauge obstruction](WILSON_ADDITIVE_NETWORK_CONTROL.md)

## 1. The error at the physical scale

Use the [ball notation and patch hypotheses](WILSON_SHRINKING_BALL.md#3-a-sufficient-test-with-equal-mean-link-energies). The one-link residuals are $Q_i$, $d$ is the number of ticks per physical unit, $\ell=(\log b)/b$, $R=\lfloor c d\sqrt\ell\rfloor$. Let $F$ denote the links touching the open cube of physical side four at zero. Let $S\subset F$ be a deterministic set of links as in [the network theorem](WILSON_CONNECTED_LINK_CHAINS.md#1-bounds-and-hypotheses), $P=P_S$ averaging over those links. Write $\Pi=P_F$. Use the squared norm in the joint law with the passive seed. Thus for a reading $h$ satisfying the local caps,
$$
      |h|\le w(Z),\qquad \mathbb E w^{21/10}\le1,\qquad
      \|Q_i h\|^2\le d^{-6}\quad(i\in F).
$$
The actual ambient marginal with $w=1$ is allowed. All averages over the collar are under the appropriate Wilson torus. Set $\log d/b\to\kappa$ in $(0,\infty)$ for the displayed powers. This additional scale assumption is explicit here.

Let $a=3$ for the path and long cycle case or $a=5$ for the network case. For each fixed $m>0$, choose $T>(4+21m)\kappa$ and take the separation in that theorem with this $T$. Then
$$
     \boxed{\displaystyle \varepsilon^2:=\|(1-P)h\|^2
          \ \le\ d^{-2+a/\kappa+o(1)}+o(d^{-m}).}                  \tag{1}
$$
Indeed $|S|\le C d^4$, and the energy sum over $S$ is at most $C d^{-2}$. For the exception, Hölder gives $\mathbb E w^2{\bf1}_{\mathcal B}\le\Pr(\mathcal B)^{1/21}$. The set of exterior links includes $Z$. Taking the marginal from the entire torus gives exactly the same conditional operations by Wilson locality. For paths the arbitrary-exterior estimate is also available with $a=9/2$ and zero exceptional term.

For example, choosing $\kappa=3\pi^2/11$ as suggested by the [scale comparison](WILSON_SCALE_COMPARISON.md#1-an-intrinsic-scale-to-within-a-bounded-factor) gives exponents $-0.88547$, $-0.32820$ and $-0.14244$ for $a=3,9/2,5$ respectively. This numerical schedule is an assumption. Deriving the physical scale is a separate problem. For every $\kappa>a/2$ we have $\varepsilon=o(\ell^j)$ for every fixed $j$. The latter conclusion only needs $\liminf\log d/b>a/2$ and $\log d=O(b)$, with $T$ chosen accordingly. Taking squared-log separation avoids choosing $T$.

The same proof works on the whole torus at fixed physical period with $|h|\le C$ and physical energy $\langle h,Lh\rangle\le C$, where $L=d^2\sum_i Q_i$. Indeed one can use $C d^{-2}$ directly for the energy sum. This version does not require equal link energies.

## 2. Ball restricted to the network

Write $A=R^2\sum_i p_{0i}Q_i$ with the endpoint-averaged quadratic ball profile, and let $A_S$ use only $i\in S$. The operator $A_S$ kills $\operatorname{ran}P$, so
$$
    0\preceq A_S(1+A_S)^{-1}\preceq 1-P .
$$
Thus with $D_S=\langle h,A_S(1+A_S)^{-1}h\rangle$ and $V_S=\|(1-P)h\|^2$,
$$
           4D_S+4\alpha\ell^4 V_S\le(4+4\alpha\ell^4)\varepsilon^2
                                                    =o(\ell^4).     \tag{2}
$$
This proves the restricted response bound even without its energy term. The actual ball has many other active links, and the actual variance omits the entire side-four patch. Neither can be replaced by the smaller quantity in (2) when proving an upper bound.

## 3. Keeping the full ball

Consider the simple case $\theta=1,\gamma=0$ of [inequality (7)](WILSON_SHRINKING_BALL.md#3-a-sufficient-test-with-equal-mean-link-energies). Write $f=Ph$, $D(h)=\langle h,A(1+A)^{-1}h\rangle$, $w_0(h)=\langle h,Ah\rangle$ and $V(h)=\|(1-\Pi)h\|^2$. Then
$$
       |D(h)-D(f)|\le 2\varepsilon,\qquad
                     V(h)=V(f)+\varepsilon^2 .                     \tag{3}
$$
The first follows by contraction and $\|f\|\le\|h\|\le1$. The second uses $P\Pi=\Pi P=\Pi$ since $S\subset F$. In particular the original deficit changes by $o(\ell^4)$ on replacing the inputs of both terms on the left by $f$ and **retaining the original energy** on the right. No energy contraction under $P$ is being assumed.

Here is a test on the complement of $S$ that also compresses the energy. On $\operatorname{ran}P$ set
$$
     K=P(1+A)^{-1}P,\qquad B=K^{-1}-1,\qquad
     \mathcal E_B(f)=\langle f,Bf\rangle .
$$
The inverse exists at each finite mesh since $(1+\|A\|)^{-1}I\preceq K\preceq I$ on this space. These operators include interactions with the integrated links. In particular simply dropping their terms in $A$ need not give $B$. We have
$$
 \begin{split}
    \mathcal E_B(f)
      &=\inf_{Pg=f}\{\langle g,Ag\rangle+\|(1-P)g\|^2\},\\
    D(f)&=\langle f,(1-K)f\rangle .
 \end{split}                                                        \tag{4}
$$
For the first identity minimize $\langle g,(1+A)g\rangle$ on $Pg=f$. The minimizer $(1+A)^{-1}K^{-1}f$ has the prescribed projection and is orthogonal to $\ker P$ in the $1+A$ inner product. Subtract $\|f\|^2$. Consequently $\mathcal E_B(f)\le w_0(h)+\varepsilon^2$. With $s=2+\sigma\ell$ and $t=4\alpha\ell^4$, (3) gives the one-sided estimate
$$
 \boxed{\begin{split}
   4D(h)+tV(h)-s w_0(h)
   &\le 4\langle f,(1-K)f\rangle+tV(f)-s\mathcal E_B(f)\\
   &\hspace{8mm}+8\varepsilon+(s+t)\varepsilon^2 .
 \end{split}}                                                        \tag{5}
$$
Thus an upper bound $o(\ell^4)$ on the first line on the right for the projected class would suffice. Enlarging that class to all bounded readings on the complement can introduce arbitrary readings far outside the active ball with zero ball energy and nonzero patch variance. The class matters. With $\mathcal E_B(f)$ replaced by the infimum of $w_0(h)$ over all admissible original lifts with $Ph=f$, (3) gives a two-sided comparison of the suprema up to $o(\ell^4)$. It does not evaluate that constrained infimum.

## 4. A test using a single compressed physical resolvent

There is another route which avoids constraints on local lifts and retains the full physical update process. Work on the ambient torus with one $S$ as in §1, now allowed to span the torus. Use
$$
       J=(1+L)^{-1},\qquad K_L=PJP\big|_{\operatorname{ran}P},
       \qquad \mathcal V(g)=d^{-4}\sum_z\|(1-P_{F_z})g\|^2 .
$$
Here $F_z$ is the original side-four patch about $z$, with **every** link included. $K_L$ is a positive self-adjoint Markov contraction, defined by averaging on $S$ before and after the full resolvent. The following remains a sufficient **open** estimate for some $\lambda,\eta>0$ independent of the physical period $P_{\rm phys}$.
$$
 \boxed{\displaystyle
 \|(1-K_L)f\|^2\ \ge\
       \lambda\langle f,K_L(1-K_L)f\rangle
                      +\eta\mathcal V(K_L f)-o_{P_{\rm phys}}(1).}  \tag{6}
$$
Test just real $|f|\le1$ with $Pf=f$ at sufficiently large fixed periods. No local Gram constraint is required. The stronger full generator inequality [(9) in the ball argument](WILSON_SHRINKING_BALL.md#4-from-the-local-test-to-physical-units) implies (6). To see this, put $h=Jf$. We have $Lh=f-h$, $\|h\|_\infty\le1$ and energy bounded by one. Hence $\|(1-P)h\|=o(1)$ by (1). Writing $v=\|(1-P)h\|^2$, the exact identities are
$$
 \|f-h\|^2=\|f-K_Lf\|^2+v,\qquad
 \langle h,f-h\rangle=\langle K_Lf,f-K_Lf\rangle-v .
$$
Projection changes $\mathcal V$ by at most $2P_{\rm phys}^4\sqrt v$.

Conversely, here is why (6) would suffice for the use made of that generator inequality. For a bounded positive-time probe let $F'=(F-\tau_2 F)/2$ with $\|F\|_\infty\le1$. For fixed integer $j\ge2$ use $g=J^{j-1}F'$ and $f=Pg$. All positive powers of $J$ preserve the sup bound and have physical energy bounded by one by spectral calculus. Therefore $g-f=o(1)$ in norm, and $K_L f-J^jF'=o(1)$ by contractivity and (1) applied again. It follows that (6) gives, with $h_j=J^jF'$,
$$
     \|Lh_j\|^2 \ge \lambda\langle h_j,Lh_j\rangle+
                          \eta\mathcal V(h_j)-o_{P_{\rm phys}}(1).
$$
Only norm differences of bounded vectors were used here, since $Lh_j=g-h_j$. In particular there is no application of an unbounded limiting generator to a small error.

In an ordered limiting spectral measure for $F'$, dropping the variance gives $\int x(x-\lambda)(1+x)^{-2j}\,d\rho(x)\ge0$. A compact subinterval of $(0,\lambda)$ with positive weight would dominate the positive tail above $\lambda$ at large $j$, a contradiction. Also $\|LJ^j\|\le1/j$ by $(1+x)^j\ge jx$, so the limiting patch variance sum is at most $1/(\eta j^2)$. The [patch covering and repair argument](WILSON_SHRINKING_BALL.md#4-from-the-local-test-to-physical-units) applies with these powers since their spectral multipliers tend to the zero projection. Under the same separate repair, exterior sign, wave, transfer and selected-field hypotheses the proposed bound would again be $m_{\rm selected}\ge\sqrt{2\lambda/3}$.

## 5. The missing estimate

Small variance over each admissible network gives (1) uniformly for the original bounded-energy input. Successively conditioning on overlapping networks changes both the law and the energy. It is invalid to sum (1) over a covering and conclude small joint variance or (6). In the full plaquette graph every interior link has 18 neighbors, and many faces contain four free links. The proof of [the network estimate](WILSON_CONNECTED_LINK_CHAINS.md#2-from-intervals-to-the-graph) would need many interaction deletions inside a single core, each potentially costing $e^{2b}$. The scale budget in (1) in the example permits one such deletion on top of the path cost.

The [additive gauge control](WILSON_ADDITIVE_NETWORK_CONTROL.md) has uniform conditional gaps on every induced graph of maximum degree three, yet can violate the response target. A proof still needs information about the remaining joint Wilson field. Neither (5) nor the sufficient condition (6) asserts that information.

## 6. Further estimates on the remaining field

The [dimension test](WILSON_INVARIANT_SLOW_COUNT.md#1-replacing-a-uniform-estimate-by-a-dimension-bound) uses the compression above only in one symmetry class and allows many slow modes under its additional hypotheses. The [rate comparison](WILSON_TAPERED_HEAT.md) instead allows every update far from the tested box to be frozen with a quantitative error. It leaves a [conditional variance in the interior](WILSON_LOG_TIME_MEMORY.md#1-a-test-on-the-interior-with-all-other-links-frozen). A separate [test on alternating spatial cuts](WILSON_CUT_MEMORY_DENSITY.md) avoids assumptions on the acceleration of single-link updates. The slow-mode count and both memory bounds are open.
