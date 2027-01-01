# Existence of a universal second coefficient for the Wilson plaquette price

29 December 2026 · Proof for review · [Local score](WILSON_LOCAL_ACTION_SCORE.md) · [Summable products](WILSON_COMPOSITE_CURVATURE_BOUNDS.md) · [Short intervals](WILSON_SHORT_COUPLING_INTERVALS.md)

## 1. Statement

Use probability Haar measure per link and the $SU(2)$ Wilson density proportional to $\exp(-b\sum_f X_f)$ on the periodic four-cube with $n$ vertices per side. Here $X_f=1-\operatorname{Re}U_f$ in unit quaternions. Put $A=\sum_f X_f$ with six positively oriented faces per vertex. The following claim is uniform over $n\ge b$ as $b\to\infty$:
$$
 \boxed{\displaystyle \frac b{n^4}\mathbb E A
              =\frac92+\frac c b+o(b^{-1}) .}                    \tag{1}
$$
The coefficient is a single real constant. The argument specifies it by an absolutely convergent series of limits of Gaussian expectations, without presupposing an asymptotic expansion of the partition function or differentiating a little-oh error. No numerical evaluation is needed for the [pressure consequence](WILSON_SHORT_COUPLING_INTERVALS.md). This assertion concerns a local mean. A spectral gap in physical units would require other estimates.

## 2. Decomposition

Use $B=\sqrt b$, $g=1/B$ and an open patch of side $L\asymp B^{7/10}$ about a given face $f_0$. Put $F_f=B\operatorname{Im}U_f^C$ in the Coulomb representative. Use the [patch estimates](WILSON_COULOMB_PATCH_MOMENTS.md), [last smoothed curvature](WILSON_LAST_SMOOTHED_CURVATURE.md), [local score identities](WILSON_LOCAL_ACTION_SCORE.md) and [compact bands](WILSON_COMPOSITE_CURVATURE_BOUNDS.md). All errors from exceptional sets in polynomially many operations are negligible by the chart and cutoff bounds. For $S$ dyadic comparable to $L$ but small enough to fit the stencils, write
$$
 F_{f_0}=\sum_{s\le S}F_s+F_*,\qquad
 F_s=F(h_s),\qquad h_*=\phi_{2S},\qquad F_*=F(h_*).
$$
The sums here are dyadic, with $s=1$ the first band and the final index $*$ placed after them. Set $t(*)=2S$ and otherwise use $t$ for both a band and its scale. The estimates used below are
$$
\begin{split}
 &F_s=\delta\eta_s+g Q_s+g^2 R_s,\qquad
   \|\eta_s\|_1+\|\xi_s\|_1\le C s,\qquad
   \|Q_s\|_2\le C s^{-1/50},\quad \|R_s\|_2\le C s,\\
 &\|F_t\|_2\le C(t^{-3/2}+g B^{2\epsilon}),\qquad
   \|F_*\|_2=o(g),\qquad \epsilon=1/1000 .
\end{split}                                                        \tag{2}
$$
Use the same notation for $L^2$ norms of random color vectors and Euclidean norms of deterministic coefficients. Let $P$ be the infinite-grid orthogonal projection on curls, with symbol $d d^*/\Delta_2$ off momentum zero. Thus $d\eta_s=P h_s$. Define
$$
 C_{st}=\mathbb E(F_s\cdot F_t)-3\langle P h_s,h_t\rangle .
$$
We prove that $g^{-2}\sum_{s,t} C_{st}$ tends to a universal finite limit $K$. By symmetry we need only $s\le t$, with multiplicity two off the diagonal.

## 3. First integration by parts

For an ordinary band $s$ and any $t\ge s$, pair its score with $F_t$. The [color trace (3)](WILSON_LOCAL_ACTION_SCORE.md#2-the-trace-improvement-and-the-score) gives
$$
 \begin{split}
 g^{-2} C_{st}&=M_{st}+\mathbb E(R_s\cdot F_t)+g^{-1}\mathbb E(Q_s\cdot F_t),\\
 M_{st}&=\sum_{e,f}\eta_s(e)h_t(f)\,\mathbb E T_{fe},\qquad
                       |M_{st}|\le C s\, t^{-2}.
 \end{split}                                                       \tag{3}
$$
Negligible cutoff errors are suppressed. The leading trace is exactly $3\langle d\eta_s,h_t\rangle$. The bound uses $\sum_f|h_t(f)|K_2(f,e)\le C t^{-2}$ uniformly in $e$. The estimate is summable over $s\le t$ and contributes $O(1/L)$ for the final $t=*$. Similarly
$$
 |\mathbb E(R_s\cdot F_t)|\le C s(t^{-3/2}+gB^{2\epsilon}).
$$
The first term is summable over the same pairs. The sum of the second terms is $O(gB^{2\epsilon}L)=o(1)$. For fixed ordinary $s,t$ both expressions have joint-moment limits by the score analysis. For the last term in (3) at $t=*$, use (2) directly:
$$
       g^{-1}\sum_{s\le S}|\mathbb E(Q_s\cdot F_*)|
                  \le g^{-1}\|F_*\|_2\sum_{s\le S}\|Q_s\|_2=o(1). \tag{4}
$$
This is where the strict little-oh in the terminal curvature estimate is needed.

## 4. Second integration by parts

For ordinary $s\le t$, the last term in (3) is
$$
 \begin{split}
   N_{st}+\mathbb E(Q_s\cdot Q_t)+g\,\mathbb E(Q_s\cdot R_t),
    \qquad N_{st}
    &=g^{-1}\sum_{e,j}\eta_t(e)\mathbb E\big[u_j\cdot L_{e,j}Q_s\big] .
 \end{split}                                                       \tag{5}
$$
The middle term is absolutely summable by (2). The last term has absolute sum at most $C g L=o(1)$. To bound the first, each product inside $Q_s$ is a cross product of fields $a$ or $F$ at bounded offsets. For direction $j$ the leading derivative of either factor is a scalar times $u_j$, so its cross product has zero $u_j$ component. The [derivative estimate (1)](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives) and bounded field moments bound the remaining derivative in that component by $C g H(x,e)$ in $L^1$ for a product centered at $x$. Uniformly in $x$,
$$
 \sum_e |\eta_t(e)| H(x,e)\le C t^{-2}\log(2+t).
$$
Indeed the ball sum is at most $C t\log(2+t)$ before multiplication by $C t^{-3}$. Hence
$$
                         |N_{st}|\le C s t^{-2}\log(2+t),          \tag{6}
$$
again summable. At fixed $s,t$ the normalized derivatives in (5) have limits jointly with the local products by (1) of the score analysis. The same applies to the undifferentiated quadratic products.

Finally $C_{**}=o(g^2)$ since $\|h_*\|_2^2=O(L^{-4})=o(g^2)$ and $\|F_*\|_2=o(g)$. It follows by first taking a fixed number of scales, then sending that number to infinity in (3)–(6), that
$$
  K=\sum_{1\le s\le t<\infty}(2-{\bf1}_{s=t})
           \lim_{B\to\infty}
      \big\{ M_{st}+\mathbb E(R_s\cdot F_t)+N_{st}+\mathbb E(Q_s\cdot Q_t)\big\}       \tag{7}
$$
exists and has the claimed meaning. The limits use the infinite-grid transverse Gaussian potential and curl and the first corrections of the frame derivatives, which themselves are limits of absolutely summable kernel expressions. The estimates apply along every sequence of ambient sides $n\ge b$, and the limiting entries are independent of that sequence. This proves uniformity. Since the sum recovers the same expectation for each fixed choice of the admissible cutoff and patch, the answer is also independent of those choices.

## 5. Returning to the price

At the same face $P(f_0,f_0)=1/2$ by permutation symmetry and rank three on the six face types at almost every momentum. The bands including the last test add to the unit mass at $f_0$. Thus
$$
              \mathbb E |F_{f_0}|^2=\tfrac32+g^2K+o(g^2).
$$
On the chart the real part of the face holonomy is positive and
$$
 b X_{f_0}=\tfrac12|F_{f_0}|^2+\tfrac18 g^2 |F_{f_0}|^4+
                       O(g^4 |F_{f_0}|^6).
$$
The excluded event is negligible even with $bX\le2b$ there. The [fixed local Gaussian law](WILSON_COULOMB_PATCH_MOMENTS.md#6-the-potential-and-its-local-limit) gives $\mathbb E |F_{f_0}|^4\to 15/4$ by the three independent color variances $1/2$. Higher moments are uniformly bounded. Multiply the one-face answer by six to obtain (1) with
$$
                              c=3K+\frac{45}{16}.                   \tag{8}
$$

