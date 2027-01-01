# A fixed covariance threshold on three spatial shapes

27 December 2026 (New York) · Conditional proof for review · [Time curvature](WILSON_CLOCK_VARIANCE.md) · [Cut cosines](WILSON_CUT_COSINES.md) · [Bounded-aspect alternative](WILSON_SIX_SHAPES.md) · [Arithmetic and Lean](WILSON_SLOPE_BARRIER_TESTS.md) · [Dynamics](WILSON_CONSTANT_SWEEP.md)

## 1. Statement

Use the common-coefficient rectangular extraction and the reconstruction hypotheses in [the six-shape argument §1](WILSON_SIX_SHAPES.md#1-statement). In particular use the one-reference bound A6, the ordinary rectangular thermal series, A69–76, the pressure normalization above bulk and [the common physical field inputs](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). All transfers are the original Wilson transfers in Perron units, in all sectors.

Set $P_j=5^j P_0$. At each sufficiently large $j$ take the following spatial triples and time periods:
$$
  \boxed{\qquad
       P_j\,(1,1,1),\quad P_j\,(5,1,1),\quad P_j\,(5,5,1),
               \qquad \frac{P_j}{10j}\le v\le 2j^2 P_j .\qquad}    \tag{1}
$$
The shortest length still grows exponentially in $j$. The largest aspect is $O((\log P_j)^2)$. Use the same bare coefficient on the auxiliary boxes as on the original reference box at each cutoff.

Let $D$ bound the mesh lower limit of the opposite-pair supremum on one such box,
$$
  D_s=\sup_{|f|\le1,\ f(x,y)=f(y,x)}
          \operatorname{Cov}\big(f(X_0,X_{s/4}),
                                  f(X_{s/2},X_{3s/4})\big),
$$
where $s$ is the time length in ticks and $16\mid s$. Use the complete cuts and allow all real gauge-invariant readings of the two cuts. Take the supremum before the mesh limit. A sufficient **open** estimate for a strictly positive selected physical gap is the fixed threshold
$$
                       D\le10^{-32}.                              \tag{2}
$$
This is an absolute constant, with no required decay in $j$. The value was chosen to simplify the inequalities. A dense subset of times inside (1), together with the exact physical cube at each size, suffices. Simultaneous spatial symmetries can be imposed on the tests except at the exact physical cubes. Here and below tests are on one ordinary ring at a time.

There are three ingredients. A curvature estimate uses the **change** of the thermal log trace, eliminating its additive constant. A comparison with two powers bounds the thermal slope in the middle of the time interval. A scalar pressure inequality bounds growth of the cube log partition by four slope integrals. There is no interpolation with several short spatial sides in this argument. Its time range is wider than in the six-shape argument.

## 2. A pressure inequality using only four slope integrals

Use $p_k$ as in [the pressure comparison](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison), $F$ the log partition above bulk and $X(P)=F(P,P,P,P)$. Put $c(P)=P^4p_3(P,P,P)$. At a fixed $P$ write $Y_A(t)$ for the log trace in Perron units on spatial triple $P A$ at time $Pt$, and define
$$
          W(P)=\max_{A\in\{1,5\}^3}\{Y_A(1)-Y_A(5)\}.
$$
Permutations give only four values. We claim
$$
       \boxed{\quad c(P)\le3W(P),\qquad
                    X(5P)\le X(P)+1872 W(P).\quad}                 \tag{3}
$$

Fix $y,z\in\{1,5\}$ and let $m=yz$. Put
$$
  g(x)=P^4p_3(xP,yP,zP),\quad g_\infty=P^4p_2(yP,zP),\quad
  S(x)=m x g(x),\quad B(t,x)=F(tP,xP,yP,zP).
$$
For functions of $x$ define $J(f)=\tfrac34 f(1)+\tfrac14 f(5)-f(2)$, which annihilates affine functions. By A76 in the form of [the pressure inequality (3)](WILSON_SIX_SHAPES.md#2-two-scalar-pressure-comparisons),
$$
        g(2)-g_\infty\le\tfrac14[g(1)-g_\infty],
                    \qquad g(5)\ge g_\infty.
$$
Consequently
$$
               J(S)\ge \tfrac14 m[g(1)-g_\infty]
                         \ge \tfrac14 m[g(1)-g(5)].                \tag{4}
$$
On the other hand
$$
     4 S(x)=B(5,x)-B(1,x)+Y_{(x,y,z)}(1)-Y_{(x,y,z)}(5).
$$
The last difference is nonnegative for every $x$, and bounded by $W(P)$ at 1 and 5. Also $J(B(1,\cdot))\ge0$ by convexity. Taking $x$ as time in $B(5,x)$, its linear part cancels, so
$$
   J(B(5,\cdot))=J(Y_{(5,y,z)})\le W(P)
$$
by monotonicity. We obtain $J(S)\le W(P)/2$. This only uses an upper bound on the decrement with spectators in $\{1,5\}$. In particular no such bound is needed at $x=2$.

Replace the three sides of the spatial cube from 1 to 5 in succession. The three values of $m$ in (4) are $1,5,25$. Thus
$$
      c(P)-P^4p_3(5P,5P,5P)
                    \le 2(1+1/5+1/25)W(P).
$$
Applying A76 in the three directions gives $p_3(5P,5P,5P)\le[1-(24/25)^3]p_3(P,P,P)$ since $p_0=0$. We have $2(1+1/5+1/25)<3(24/25)^3$. This proves the first inequality of (3). Integrate $X'(u)\le4u^3p_3(u,u,u)\le4u^3p_3(P,P,P)$ from $P$ to $5P$ for the second.

## 3. A bound for the middle of the interval

Let $P=P_j$, $A\in\{1,5\}^3$, $Y(t)=Y_A(t)$, $u(t)=-Y'(t)$, and
$$
       R_j=1+\max_{0\le k\le j} X(P_k),\quad
       l=1/j,\quad L=j^2,\quad a=10^{-18}.
$$
Here $l,L$ are time ratios. The decreasing nonnegative function $u$ is the mean energy in units inverse to $P$. From [the clock variance estimate (1)](WILSON_CLOCK_VARIANCE.md#1-thermal-notation-and-statement) and (2), for $l\le t\le L$ we have
$$
      0\le -u'(t)
          \le \frac a{t^2}[1+Y(t/8)-Y(2t)]
          \le \frac a{t^2}+\frac{2a}{t}\,u(t/8).                  \tag{5}
$$
Indeed $10^{13}\cdot10^{-32}=10^{-19}$ leaves slack. The time windows needed around $t$ fit inside (1), including the all-5 case by using the first spatial row at $j+1$ with the time ratio divided by five. All earlier times required to justify the limiting comparisons exceed the reference for large $j$. The second inequality integrates $u$ over $[t/8,2t]$. Using the trace **decrement** here is essential.

The following boundary estimates have an absolute constant:
$$
       u(L)\le C R_j/L,\qquad
       u(t)\le C R_j t^{-4}\quad(l/8\le t\le l).                  \tag{6}
$$
In the first, use $(L-1)u(L)\le Y(1)\le125 X(P)$, by pressure monotonicity and the product of the spatial lengths. In the second use $u(t)\le 2Y(t/2)/t$. Choose $k\le j$ with $tP/10\le P_k\le tP/2$, possible on this range for late $j$. The pressure per volume on the rectangle is bounded by that on the $P_k$ cube, giving $Y(t/2)\le C t^{-3}R_j$. No future values of $R$ enter (6), even with the all-5 spectators.

Integrate (5) backward from $L$ to obtain
$$
       u(t)\le C R_j/L+a/t+(\mathcal T u)(t),\qquad
       (\mathcal T f)(t)=2a\int_t^L f(x/8)\,\frac{dx}{x}.
$$
For $q>0$ we have
$$
       \mathcal T[t^{-q}]\le (2a\,8^q/q)t^{-q}.
$$
For $q=1,6,1/4$ the multiplier is less than $1/4$. Let
$$
       V(t)=2a/t+C'R_j\{l^2t^{-6}+L^{-3/4}t^{-1/4}\}.
$$
With sufficiently large absolute $C'$ we have $V\ge u$ on $[l/8,l]$, and $C R_j/L+a/t\le V(t)/2$ on $[l,L]$. Since $\mathcal T V\le V/4$, the maximum of $u/V$ on $[l/8,L]$ cannot exceed one. Otherwise its value $b>1$ occurs at $t\ge l$ and satisfies $b\le1/2+b/4$. Hence
$$
      \boxed{\displaystyle
               u(t)\le 2a/t+C R_j j^{-3/2}
                   \qquad(1/2\le t\le5).}                         \tag{7}
$$
The exponents in (1) were chosen to make this error summable before the factor $R_j$.

## 4. Closing the comparison

Integration of (7) gives $W(P_j)\le2a\log5+C R_j j^{-3/2}$. Use (3) to get
$$
                R_{j+1}\le(1+C j^{-3/2})R_j+C a .
$$
The infinite product of the factors is finite on any tail. Therefore $R_j=O(1+j)$ and $R_j j^{-3/2}\to0$. Returning to (7) on the spatial cube shows that
$$
        Y_{(1,1,1)}(1/2)-Y_{(1,1,1)}(1)\le 2a\log2+o(1).
$$
Apply [the cosine estimate (2)](WILSON_CUT_COSINES.md#1-the-ratio-test) at time 1 in these units. It needs the unrestricted signs on the physical cube and passes to the limit by convergence of the two traces. It gives
$$
         1-\exp[-Y_{(1,1,1)}(1)]
                       \le 2a\log2+\pi\,10^{-32}+o(1).
$$
Thus at a sufficiently late **fixed** $j$, $Y_{(1,1,1)}(1)<10^{-15}$ and $Y_{(1,1,1)}(1/2)<1$. This is strictly inside [the one-cube test](WILSON_ONE_CUBE_SEED.md#1-one-small-number-on-the-symmetric-geometry) with its parameter $1000$. Under the hypotheses of that test the selected mass is at least $1/(60P_j)$. The mesh refinement is taken at this fixed size. Uniform reference data and a common tail of (2) give a uniform stopping size by (3), (6)–(7) and the prior bound at the start of the tail.

## 5. Scope

The new threshold holds fixed as the size changes. The longer interval of times in (1) is used to control the slope of the log trace when the log trace itself might be large. Using just the value on the cube for that argument would skip (5). The proof needs no ordered spatial eigenvalue comparison or multi-variable polynomial interpolation. It still requires (2), or a sufficient [dynamical estimate](WILSON_CONSTANT_SWEEP.md), on actual Wilson fields with the indicated common tuning. No such estimate in the continuum scaling regime is proved here.
