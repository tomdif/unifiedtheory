# A single four-cut inequality with no prescribed error rate

27 December 2026 (New York) · Conditional result for review · [Fixed-box argument](WILSON_SMALL_BOX_TAIL.md) · [Four-cut calculation](WILSON_FOUR_CUT_ANGLES.md) · [Route with fewer analytic inputs](WILSON_MOVING_ANCHOR.md)

## 1. The remaining dynamical estimate on this route

Use the original periodic isotropic four-dimensional $SU(2)$ Wilson cubes. Assume all the sampled-history, posterior, pressure and analytic estimates stated in [the fixed-box argument](WILSON_SMALL_BOX_TAIL.md) and its [gradient proof](WILSON_WINDOW_GRADIENT.md), including the local expansions and grouped seed hypotheses there. Assume the transfer and field reconstruction inputs of [the open-box passage](WILSON_THREE_PROBABILITIES.md) on **that same family**. In particular this statement retains the input on bounded approximations to the primary insertions. Neither these analytic assumptions nor their applicability to a chosen construction are certified by the checks below.

Fix **one** positive integer $\ell$. Read the four full spatial cuts $X_0,X_1,X_2,X_3$ at physical times $0,\ell,2\ell,3\ell$. Use $I=(X_0,X_3)$, and an ordered upper limit, first the fine mesh and then physical period $P$. The open Wilson hypothesis is that for **one** $0<\rho<1/2$,
$$
 \boxed{\displaystyle
     \overline{\lim}\ 
       \sup_{|A(X_1,I)|\le1}
          \big[(1-\rho^2)\mathbb E\operatorname{Var}(A\mid I)
                 -\mathbb E\operatorname{Var}(A\mid X_2,I)\big]=0 .} \tag{1}
$$
Tests are real, with separate spatial gauge invariance allowed as a restriction. The endpoint data may enter the test functions themselves. This is an integrated statement with one additive error uniform over the bounded tests at each mesh. Time reflection gives the reversed test. If (1) holds, then
$$
                \boxed{\displaystyle
        m_{\rm selected}\ge\frac1{\ell}
                   \operatorname{arcosh}\!\left(\frac1{2\rho}\right).} \tag{2}
$$
For instance at $\rho=2/5$, retaining $21/25$ of the first prediction error with an arbitrary vanishing additive allowance would give $(\log 2)/\ell$. No extra test on a remote time slice is used. The additional cost compared with [the two tests](WILSON_TWO_PREDICTION_FRACTIONS.md) is the use of the sampled-history estimates and the local analytic inputs. **Inequality (1) is unproved for Wilson.**

## 2. Making the remainder insensitive to every small physical cube

Choose $0<s<\ell/10$ and an open physical box of maximum radius less than $s/4$ strictly inside times $(\ell/4,\ell/3)$. Take a real $|F|\le1$ in this box, and fix $n\ge1$. Put
$$
       G=\tau_{n\ell}(F-\tau_{2\ell}F).
$$
Use a grid $\mathcal X$ of $m+2$ consecutive spatial cuts at spacing $\ell$, including indices $-1,0$ near its center and indices $n$ through $n+3$. Use only $m$ for which the grid fits in half the time period. Define
$$
       f=\mathbb E[\Theta F\mid\mathcal X],\quad
       g=\mathbb E[G\mid\mathcal X],\quad
       H=\mathcal P^T f ,
$$
where $\Theta$ reflects at zero and $\mathcal P$ averages the $m$ individual conditional updates of the interior grid sites. The original Wilson bridge law gives $\mathbb E[(\Theta F)G]=\langle f,g\rangle$ and $\mathbb E[H G]=\langle H,g\rangle$. In fact $f$ uses $-1,0$ only and $g$ uses at most $n,n+1,n+2,n+3$. These projections can be taken gauge invariant on all cut variables since interior readings use no boundary vertices. The updates preserve this property, by the independent gauge symmetries at each cut.

Write $\epsilon$ for the finite supremum in (1). Take $m\to\infty$ slowly enough that $m\sqrt\epsilon\to0$ and $m\ell<P/3$, and set $T=m^2$. For example one can take the integer part of the minimum of $\sqrt{P/\ell}$ and $\epsilon^{-1/4}$, with the usual convention at zero and arbitrary bounded defaults where the grid does not fit. For each fixed $n$ the defaults are irrelevant in the ordered limits. The [stopped path estimate (2)](WILSON_CLOCK_TRANSPORT.md#2-a-stopped-interval-of-updates), using just the cut identity and (1), gives for
$$
                  r=\frac{1-\sqrt{1-4\rho^2}}{2\rho}
$$
the two bounds
$$
 \begin{aligned}
   \sum_{i\in\mathcal X}
     \|H-\mathbb E[H\mid\mathcal X\ \text{except site }i]\|_2&=o(1),\\
      |\langle f-H,g\rangle|&\le 16r^n/\sqrt{1-4\rho^2}+o(1).
 \end{aligned}                                                     \tag{3}
$$
The first line includes **both inactive ends**. They contribute at most a constant times $r^{\lfloor m/3\rfloor}+m\sqrt\epsilon$ by that estimate. The second uses two initial sites and four final sites with final gradient norms at most two. Only the projection part of the stopped path estimate is used.

A physical cube of radius $s$ meets at most one of the observed cuts. If it meets a cut, the record of all other grid sites is included in its fine exterior. Otherwise $H$ itself is an exterior reading. By contraction of the best prediction error and (3), $H$ satisfies (1) of [the fixed-box result](WILSON_SMALL_BOX_TAIL.md) **uniformly in the center**. Apply that result to $\tau_{n\ell}F$ with displacement $2\ell$, which is an even integer. It gives $\overline{\lim}\ |\mathbb E H G|=0$. Thus for all these local readings
$$
        \overline{\lim}\ |C_F(n\ell)-C_F((n+2)\ell)|
                       \le 16r^n/\sqrt{1-4\rho^2},                 \tag{4}
$$
where $C_F(t)=\mathbb E[(\Theta F)\tau_t F]$.

## 3. Passing to the mass

Take the positive reflected measures for $F$ in $x=e^{-\Delta E}$, with $\Delta E$ a signed physical energy difference. Along a further extraction their fixed moments pass to a limit supported on $[0,1]$ by boundedness of the next moment and the bounds on every limiting moment, as in [the local passage](WILSON_LOCAL_TO_SELECTED.md#2-a-difference-test-that-tolerates-stationary-weight). One may argue on sequences witnessing a proposed violation of the open-box criterion and take countably many moments. Impose the ordered upper bounds used in (4) for successively many fixed $n$ in choosing the sequence. The residue estimate is uniform since it applies to arbitrary choices of the readings on the family. Consequently
$$
               \int x^{n\ell}(1-x^{2\ell})\,d\mu_F(x)
                              \le 16 r^n/\sqrt{1-4\rho^2}
                                      \qquad(n\ge1).
$$
A compact subinterval of $(r^{1/\ell},1)$ with positive weight contradicts this inequality for large $n$. Hence for $q=r^{1/\ell}$ the integral of $(1-x)(x-q)$ is nonpositive. Taking $F$ to be any sequence of events in the small open box proves [the three-probability criterion](WILSON_THREE_PROBABILITIES.md#1-statement) with $t=0$. This gives (2) under its reconstruction hypotheses.

In particular the residual was tested only against one local difference. The argument does not upgrade weak integrated bridge bounds to a uniform conditional spectral gap. A fixed-cutoff proof of positivity or a finite list of measured correlations still does not supply (1).
