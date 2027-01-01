# A perimeter times one logarithm for Wilson loop fluctuations

25 December 2026 AST · Proof for review · [One-step Gaussian bound](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives) · [Neutral modes](WILSON_AVERAGED_COLORS.md)

## 1. Result

On the ordinary four-dimensional $SU(2)$ Wilson torus let $U_{r,k}$ denote a coordinate rectangle of sides $r\ge k\ge1$. Use unit quaternions and coefficient $b>0$. Assume the period of its long direction is greater than $r$, and the three other periods greater than $k$. Then
$$
             \boxed{\mathbb E|1-U_{r,k}|^2
                  =2(1-\mathbb E\operatorname{Re}U_{r,k})
                            \le C\,\frac{r\log(2k)}{b}.}              \tag{1}
$$
Here $C$ is absolute. This replaces the area on the right in the earlier [rectangle estimate](WILSON_SPREAD_RECTANGLES.md#3-two-estimates-on-thin-and-wide-strips). It is a **lower bound** on the expectation of a loop. In particular contractible squares of side $o(b/\log(2b))$ approach identity in chord mean square. The logarithm is no claim about the optimal power.

The same estimate holds if $r$ equals the period and the opposite sides are interpreted as winding lines joined at their common base points. In the latter case no link repeats within a single traversal of the straight path.

A consequence for the ordinary isotropic transfer, proved in §6, uses $B=\sqrt b$,
$$
 \boxed{\begin{aligned}
           &\gamma\le C/B &&\text{on all periodic spatial rectangles},\\
           &\log z_0(n)\ge c(V/B^3)\exp(-C n/B)
                        &&(\min_i N_i\ge 40B,\quad n\ge1).
 \end{aligned}}                                                       \tag{2}
$$
Here $\gamma$ is the first excited energy in lattice units, and $z_0$ the trace in the neutral electric sector, including the Perron state and normalized by its eigenvalue to the appropriate power. The bounds are for sufficiently large $b$. Their direction is important for the continuum problem.

## 2. Comparing two open-line readings

Fix the long direction $x$ and the step direction $t$ of side $k$. Write $P$ for the straight product of $r$ spatial links from the origin to $r e_x$. For a real quaternion reading $F$ of the transverse slice with the same endpoint gauge transformation as $P$, let
$$
          D_j(F)=\|F(X_0)-U_0(0,j)F(X_j)U_r(0,j)^{-1}\|_2
$$
using the two time transporters at the endpoints. In particular $D_j(P)^2$ is the left side of (1) with height $j$.

For even $j$ smaller than the time period,
$$
                   D_j(F)\le\sqrt j\, D_1(F),\qquad
                   D_j(F)\le\sqrt 2\,\|F\|_2.                         \tag{3}
$$
To verify this, let $T$ be the ordinary positive transfer, $S$ the self-adjoint transfer with quaternion endpoint action inserted, and $M_F$ multiplication from scalar functions to quaternion-valued functions. At time period $l$ the paired expectation is
$$
       a_j=\frac{\operatorname{Tr}(M_F^* S^j M_F T^{l-j})}
                       {\operatorname{Tr}T^l},\qquad
       D_j(F)^2=2(a_0-a_j).
$$
This is [the strip comparison](WILSON_SPREAD_RECTANGLES.md#3-two-estimates-on-thin-and-wide-strips) with an arbitrary bounded reading in place of the unit path. Use $a_0=\|F\|_2^2$ and $a_j\ge0$ by positivity of both powers for even $j$. Summing $s^j t^{l-j}\ge j s t^{l-1}-(j-1)t^l$ for eigenvalues $s$ of $S$ and $t\ge0$ of $T$ proves both inequalities. We only use polynomial readings here. The insertion maps the quaternion by a unit orthogonal transformation and the transfer is self-adjoint by reversal even when the two endpoints coincide. For odd $j>1$ one can split off the final tick at cost $D_1(F)$ by the triangle inequality.

## 3. Two transverse averages with no factor two loss

Use the two remaining directions $y,z$ of the spatial slice. On the real Hilbert space of quaternion readings in its actual marginal, let $U_y$ be translation by one in $y$ followed by bringing the endpoints back to the original points by unit links. It is unitary by translation invariance and its inverse uses a negative step. $U_z$ has the same definition. Their powers use straight paths at the two ends. These two unitaries need not commute.

For dyadic $w\ge1$ put
$$
             A_\mu=\frac{1}{(w+1)^2}\sum_{i,j=0}^w U_\mu^{\,i-j}
                                    \qquad(\mu=y,z).
$$
Each is a positive contraction since it is an average times its adjoint. For $0\le A\le I$,
$$
             \|(I-A)u+Av\|^2
                   \le \langle u,(I-A)u\rangle+\langle v,Av\rangle .
$$
The difference of the right and left sides is $\langle u-v,A(I-A)(u-v)\rangle$. Use $u=P$, $v=(I-A_z)P$, $A=A_y$. By contraction of $A_y$ and $(I-A_z)^2\le I-A_z$,
$$
 \begin{aligned}
       \|P-A_y A_z P\|_2^2
         &\le \langle P,(I-A_y)P\rangle+\langle P,(I-A_z)P\rangle\\
         &\le \max_{\mu=y,z,\ 1\le j\le w}
                           \|P-U_\mu^j P\|_2^2 .                     \tag{4}
 \end{aligned}
$$
Indeed each summand in the first line is half the average squared distance with offsets $i-j$ and either sign gives the same norm. The terms on the last line are the original rectangles with shorter transverse sides. This comparison needs two **additional** coordinate directions. A triangle estimate between the two offset averages would spoil the single logarithm below.

## 4. Replacing the endpoint connectors

For $k$ large take $w$ the largest power of two at most $\sqrt{k}/4$. Thus $w\ge\sqrt{k}/8$, $2w<r$ and the patch fits. Write $A_y A_zP$ as a path average with displacement $(Y,Z)$ in $[-w,w]^2$ of the long line. These two offsets are independent differences of pairs of uniforms in $[0,w]$ on the integer grid, each with largest atom at most $1/(w+1)$. The original paths start with the $y,z$ corrections, go the whole length $r$ in $x$ and undo the corrections.

Keep just the central straight line from $(w,Y,Z)$ to $(r-w,Y,Z)$ and connect it to the endpoints as follows. For simplicity take $k\ge1024$, hence $w\ge8$. From the left endpoint visit independent uniform lattice points in $[d,2d)^3$ for $d=1,2,4,\ldots,w/4$, joined by coordinate paths. Continue to $(w,Y,Z)$ in order $y,z,x$. At the right use a fresh such chain with $x$ reversed relative to the endpoint, terminating at $(r-w,Y,Z)$, and traverse it in reverse. Average the products over all the choices, including offsets. Call the result $F$. It is a polynomial of length at most $C r$ per word and each unoriented link occurs at most a fixed number of times per word. Indeed the dyadic portions are coordinate monotone, and each last connection has three straight segments. Coinciding endpoints when the long line winds cause no change to the bounded multiplicity.

We have
$$
             \|F-A_y A_zP\|_2\le C w/\sqrt b,\qquad
             D_1(F)^2\le (C/b)(1+r/w^2)\qquad(r\le b).                \tag{5}
$$
For the first estimate compare each new connector with the old two transverse segments and the removed portion of length $w$. Commuting each segment of a scale-$d$ step through the standard later coordinates of length $O(w)$ creates at most two rectangles. Their chord cost is $C\sqrt{d w/b}$ by the earlier area estimate, allowing odd sides by splitting off one step. The last connection needs a bounded number of width-$O(w)$ exchanges. Sum the geometric series, using unit multiplication for all unchanged pieces. All transverse displacements have magnitude at most $w$ and the longitudinal connections are shorter than the $x$ period. The area estimate for these exchanges only needs both actual sides smaller than their respective periods.

For the second estimate let $p_i$ be the expected number of occurrences of a fixed unoriented link. The dyadic portions have $\ell^2$ load bounded by an absolute constant, by the shell count in [the path construction](WILSON_AVERAGED_COLORS.md#2-choice-of-paths). The last connection in order $y,z,x$ has pointwise load $O(w^{-2})$. For the $y$ segment the transverse coordinates are from the final random anchor, for $z$ they are the random anchor's $x$ and the final $Y$, and for $x$ they are $Y,Z$. In each case they are independent with largest atom $O(1/w)$. The central line has the same pointwise bound. Their total load is $O(r)$, so
$$
                         \sum_i p_i^2\le C(1+r/w^2).                 
$$
For each derivative order $j\ge1$ of the polynomial with ambient conjugations for inverses, fix the first differentiated coordinate at link $i$. In each unit word all product derivatives are bounded by the counts of distinct slot assignments. The expected count for a specified list is at most $C^{j-1} p_i$ by bounded multiplicity, and its sum over the remaining list is at most $(C r)^{j-1}p_i$. Multiply the two bounds and sum over the first coordinate. Thus
$$
                    \|D^j F\|_{\rm HS}^2
                              \le C(C r)^{j-1}\sum_i p_i^2
$$
where $D^j$ here means ambient derivative, distinct from the subscripted distance. Apply [the one-tick inequality](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives). The sum is bounded by $(C/b)\exp(C r/b)\sum p_i^2$. This proves (5). The modification near the two ends eliminates the cost of a long concentrated segment at each endpoint.

## 5. Iteration

For $r>b$ inequality (1) is immediate by bounded chords. Otherwise fix $r$ and its axis and consider the largest normalized distance
$$
       H(k)=\sqrt{b/r}\max_{\mu,\ 1\le j\le k}D_j^{(\mu)}(P)
$$
in the three transverse directions of this same torus. All hypotheses needed to compare the three directions hold since their periods exceed $k$. For an even $k\ge1024$, (3)–(5) give
$$
 \begin{split}
   D_k(P)&\le D_k(F)+D_k(P-F)\\
          &\le \sqrt{k}D_1(F)
                   +\sqrt2\big(\|P-A_y A_z P\|_2+Cw/\sqrt b\big)\\
          &\le \sqrt{r/b}\left(C+\sqrt2 H(w)\right).
 \end{split}
$$
Here $k(1+r/w^2)\le C r$ and $w\le\sqrt r$. The same bound with a changed absolute constant covers odd $k$ by splitting off one tick of the original $P$. At short lengths $H(k)\le C$ by the elementary area estimate. Applying the comparison to each $j\le k$ and taking the maximum yields
$$
                 H(k)\le C+\sqrt2\,H(\lfloor\sqrt k\rfloor).
$$
After $l$ iterations with $k^{1/2^l}<1024$, the geometric sum is $O(2^{l/2})$. Taking the first such $l$ proves $H(k)\le C\sqrt{\log(2k)}$, giving (1).

For a winding long line the original one-step estimate still uses $r$ distinct transverse slots, and even-height comparison (3) is valid with the endpoint action a conjugation. In the connector comparison the central long arc may be cut at the common endpoint and the two short replacements take place on the corresponding sides of the cut. Thus the proof also gives the winding assertion.

## 6. Consequence for the neutral spectrum

Use [the averaged-color argument](WILSON_AVERAGED_COLORS.md) with $R$ now the largest dyadic integer at most $B=\sqrt b$ and with **$m=4$ fixed**. Here are all the changes. Work first in boxes with each period at least $40R$. For any of the comparisons within radius $C r$ in that argument, the actual exchange rectangles have both sides at most $C r$, smaller than the periods. Thus (1) gives the bound $C\sqrt{r\log(2r)}/B$ for one rectangle. There are at most $C\log(2r)$ rectangles in the comparison of the hierarchical paths at that radius. The resulting uniform cost is
$$
                     h(r)=C\sqrt r\,\log^{3/2}(2r)/B .
$$
For the transverse color grids, side lengths above the physical patch size merely repeat this bound with fixed multiples of $R$. All exchanges remain within the actual coordinate ranges of the patches, of length at most $8R$ per axis. The color error (4) there is now at most $h(R)$ and the two estimates (14) there become $h(R)$ and $C/B$ respectively. For the second, sum $C h(d)/d$ over dyadic $d\le32R$. The series $\sum_{j\ge0}(1+j)^{3/2}2^{-j/2}$ is finite. This is the step that removes the logarithm in the scale of the excitation.

The sign-averaged entropy cost is now $C(1+R^2/B^2)$, bounded. The displacement error in (16) divided by $\delta$ is $O(h(R)+1/B)=o(1)$. The $L^2$ operator error of $K-P$ is $O(h(R))$ by (6) there, so the high-probability event uses $\sigma=C' h(R)$. With $m=4$, $(1-\sigma)^m\to1$ and $\sigma^m=O(B^{-2}\log^6(2B))=o(\delta)$. The derivative estimates (9)–(13) there work unchanged with fixed $m$ and $R\le B$, even using the unrefined operator estimate in (10). The support, predictor, spectral and trace arguments are identical. For short periods the old bound $C s/b$ with $s<40R$ gives the first line of (2).

In particular in the large spatial boxes at least $c V/b^{3/2}$ neutral excitations have energy at most $C/\sqrt b$, and a bounded local center-even phase of diameter $O(\sqrt b)$ exhibits the corresponding lower bound on vacuum correlations. The trace inequality and the vanishing early angle of [the weak-seam calculation](WILSON_WEAK_PURITY.md) concern different experiments. A lower gap estimate for the ordinary transfer must deal with these neutral modes.
