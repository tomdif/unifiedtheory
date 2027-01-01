# Predicting one future record from two different distances

27 December 2026 (New York) · Conditional argument for review · [Separation of hidden fields](WILSON_PREDICTION_GUARDS.md) · [Recurrence](WILSON_SECOND_READING.md) · [Passage to local fields](WILSON_LOCAL_TO_SELECTED.md)

## 1. Only two triple laws

Use the four locations of [the earlier argument](WILSON_SECOND_READING.md) on the original Wilson cubes. Fix integers $\ell\ge1$ and $k\ge2$, and use **physical** times. For each fixed $j\ge0$ put
$$
         V=J_{(j+1)\ell},\quad X=J_{j\ell},\quad
            U=J_{(j+1-k)\ell},\quad W=J_{P/2}.
$$
We give two choices of the individual record $J_t$.

* Use the complete fine spatial cut at $t$. No intermediate history is needed in the probability inequality.
* Under the [sampling and posterior assumptions](WILSON_PREDICTION_GUARDS.md#1-setting-and-measurements), use instead **one rounded strip** as in that proof, with its three additional signs. Assume translation and reflection covariance of the joint raw law at aligned planes. Use even physical periods, $N>h$, $r=P D_h$ and choose $h$ before taking the mesh limit at each $P$, with $w/D_h\to0$ as $P\to\infty$. For example take the first $D_h\ge(\log(2P))^2$ on an admissible fixed calendar. Then $\log D_h=O(\log\log(3P))$ by the polylogarithmic step bound and $w/D_h\to0$. Only a finite table at each period is needed, independently of further refinements.

For any real $H=H(V,W)$, $|H|\le1$, define
$$
        Q_1(H)=\mathbb E\operatorname{Var}(H\mid X,W),\qquad
        Q_k(H)=\mathbb E\operatorname{Var}(H\mid U,W).
$$
Thus the two errors are computed on **different three-record marginals**. Both have the same target and the same remote anchor. Our proposed sufficient input is
$$
 \boxed{\qquad
          Q_1(H)\ge c Q_k(H)-e_j,\qquad
    \frac1k<c<1,\qquad
          \limsup_{P\to\infty}\limsup_{\mathrm{mesh}}e_j=0 .\qquad} \tag{1}
$$
The nonnegative error must work for all such $H$ at each mesh, with the ordered limit for each fixed $j$ separately. A sufficient version **linear in these two laws** is
$$
     \mathbb E|H(V,W)-A(X,W)|^2
                  \ge c\,\mathbb E|H(V,W)-H(U,W)|^2-e_j            \tag{2}
$$
for every $H$ as above and every $|A(X,W)|\le1$. Take the best predictor on the left and bound the optimal error on the right by the specified predictor. In particular one can choose $k=3$ and $c=2/5$ as numerical targets. For independent records (1) holds with one and (2) holds with one half.

Neither (1) nor (2) is established here for the refining Wilson law. Under the [reconstruction hypotheses](WILSON_LOCAL_TO_SELECTED.md#1-statement), (1) suffices for the physical gap
$$
          \boxed{\displaystyle
              m\ge\frac{\log z}{2\ell},\qquad
                    \sum_{v=1}^{k-1} z^{-v}=(1-c)/c,\quad z>1 .}  \tag{3}
$$
An alternative sufficient input, at the same locations, is the [common-decision condition](WILSON_PREDICTION_DYNAMICS.md) at $\phi>1/\sqrt k$, or the [middle-record conditional inequality (4)](WILSON_SECOND_READING.md#1-a-sufficient-inequality-linear-in-the-four-cut-law) at $c>1/k$. Those tests use all four records jointly.

## 2. An exact martingale with approximately sufficient endpoints

Let $a=k-1$. Use a bounded positive-time fine cylinder $F$ as in [the one-step argument](WILSON_PINNED_PREDICTION.md), $|F|\le1$. For fixed $n\ge1$ translate it by $(n+1)\ell$ to obtain $G$. Take $P$ sufficiently large that the entire translated support is before $P/2-2\ell$. Put
$$
  \mathcal F_i=\sigma(W,J_{-a\ell},\ldots,J_{i\ell}),\qquad
  M_i=\mathbb E[G\mid\mathcal F_i],\qquad
  L_i=\mathbb E[G\mid W,J_{i\ell}]\quad(-a\le i\le n).
$$
The intermediate list in $\mathcal F_i$ is in steps of $\ell$. Then
$$
         \|M_i-L_i\|_2=o(1),\qquad
         b_i=\|M_i-M_{i-1}\|_2^2\quad(i>-a).                       \tag{4}
$$
All $o(1)$ statements use the ordered limits, with $n$ fixed, uniformly over bounded readings of the stated support. For full cuts the equality $M_i=L_i$ is exact. For strips take the earlier records on one side and the support of $G$ on the other in [the separation estimate (1)](WILSON_PREDICTION_GUARDS.md#1-setting-and-measurements) with planes $i\ell,P/2$. These lists stay at least $3w$ away in strip grid units. The mean TV bound gives an $O(r^{-7})$ bound on the $L^1$ difference of conditional means by conditioning on the earlier list. Boundedness gives (4).

Use $H=L_{j+1}$, with $0\le j<n$, in (1), summing the estimates for the two real parts in the complex case. Both prediction errors change by $o(1)$ upon replacing $L_{j+1}$ by $M_{j+1}$ since conditional projections are contractions. By the tower property the projections of $M_{j+1}$ on the earlier pairs are exactly $L_j,L_{j-a}$. Therefore
$$
     Q_1(L_{j+1})=b_{j+1}+o(1),\qquad
     Q_k(L_{j+1})=\sum_{i=j-a+1}^{j+1} b_i+o(1).
$$
Consequently
$$
            b_{j+1}\ge\frac c{1-c}\sum_{i=j-a+1}^{j} b_i-o(1).     \tag{5}
$$
This use of the target at the **latest** of the three near times eliminates the need for a joint predictor from both sides of the middle time.

For the alternative middle-record input, take $L_j$ as the test. Its error given $(U,W)$ is $x+o(1)$ where $x=\sum_{i=j-a+1}^j b_i$. In the prediction given also $V$ use the particular predictor $cL_{j-a}+(1-c)L_{j+1}$. Its error is $c^2 x+(1-c)^2 b_{j+1}+o(1)$ by (4) and martingale orthogonality. This gives (5) again. The binary input implies that middle-record inequality by the level-set proof.

Iteration as in [the recurrence proof](WILSON_SECOND_READING.md#2-a-many-step-inequality-for-nonnegative-increments) and $b_n\le1$ now give
$$
                            b_0\le c^{-1} z^{-n}+o(1).             \tag{6}
$$
No limit with a growing number of strip reveals has been taken.

## 3. The two reflections

Write $C(t)=\mathbb E[(\Theta F)\tau_t F]$ at physical delay $t$. For full cuts the first reflected pairing equals $\|L_0\|^2$. For strips use **raw** strips $T$ at $0,P/2$. Conditional independence up to the first error in [the separation estimate](WILSON_PREDICTION_GUARDS.md), applied to $G,\Theta G$, gives
$$
   C(2(n+1)\ell)\le
     \|\mathbb E[G\mid T]\|_2\,\|\mathbb E[\Theta G\mid T]\|_2+o(1)
                   =\|\mathbb E[G\mid T]\|_2^2+o(1).
$$
The equality uses ordinary reflection symmetry of the joint law on the raw bands, which are mapped onto themselves. We do not need the rounded list of walks to be closed under reflection. By (3) of that comparison and boundedness, the right side is $\|L_0\|_2^2+o(1)\le\|M_0\|_2^2+o(1)$.

For the other comparison take the fine reflection plane at $-\ell/2$ with opposite plane $P/2-\ell/2$. These are site or link reflections according to the parity of $\ell D_N$. All the records of $\mathcal F_{-1}$ are inside the negative half, including their full forward sampling cones for sufficiently large $P$. Indeed the cone enlargement in physical units plus $w/D_h$ tends to zero. For any $B'$ measurable on $\mathcal F_{-1}$ the conditional mean given the fine field is a function of just that negative half, with norm at most $\|B'\|_2$. Apply **fine Wilson** reflection positivity as in [the anchor argument](WILSON_PINNED_PREDICTION.md#3-why-this-controls-energy-differences), or use even $\ell$ to need only site reflections. Taking $B'=M_{-1}$ gives
$$
                     \|M_{-1}\|_2^2\le C((2n+3)\ell).
$$
Thus
$$
      C(2(n+1)\ell)-C((2n+3)\ell)\le c^{-1}z^{-n}+o(1).
$$
In the ordered limits the left side is the integral of $x^{2n+2}(1-x)$ with $x=e^{-\ell E}$ against the positive reflected measure supported on $[0,1]$. The [moment argument](WILSON_PINNED_PREDICTION.md#3-why-this-controls-energy-differences) excludes $(z^{-1/2},1)$, leaving a possible stationary atom. This proves (3) with the stated field hypotheses. No positivity of a transfer built from the observed strips has been used.

## 4. Threshold comparison

For the [independent sign rings](WILSON_PREDICTION_THRESHOLD.md) on the limiting stationary arc with an independent anchor, put $t_I=\prod_{i\in I}t_i$. In the expansion of $H$ in sign monomials at fixed anchor the coefficients of $Q_1,Q_k$ and the raw difference on the right of (2) before scaling are respectively
$$
                        1-t_I^2,\quad 1-t_I^{2k},\quad 2(1-t_I^k).
$$
Thus (1) and (2) both hold with $c=1/k$, the second by the tangent of $x^{2/k}$ at one. For the gapless sequence there the same is true up to vanishing errors on the actual rings by the TV estimate, since all predictors may be bounded by one. Neither holds with any strictly larger constant in that limit. This also illustrates the role of **uniformity over all readings**, even when the tested law has just three records.

