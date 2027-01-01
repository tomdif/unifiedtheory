# An exact rectangular expansion with a scale-independent cost

23 December 2026 AST · Proof for review · [Log integral with pins](WILSON_SYM27_DECORATED_GAS.md)

## 1. Norm and statement

Take a four-dimensional torus with periods $m_\nu$ and caps $\ell_\nu=\lfloor m_\nu/4\rfloor$. Use the capped metric $d_*$ of the compact comparison. Put $d_B=\operatorname{diam}_* B$. A support can be a product of intervals of lengths at most the respective caps and whole axes. Its dependence in a whole axis can include the period. Write
$$
   {\cal E}_{b}(u)=\sup_x\sum_{B\ni x}\frac{m_B}{|B|}
                         e^{\lambda(d_B-Hb)_+},\qquad
       |u_B|\le m_B,\qquad u=\sum_B u_B.                              \tag{1}
$$
Allow repeated supports and use common numerical envelopes over the backgrounds being considered. In particular $\sum_{B\subset X}m_B\le{\cal E}_b(u)|X|$. The division by $|B|$ allocates a term uniformly over its support for this bound. For an estimate of **all incident** terms, it costs only a polynomial in $b$ to remove the division and decrease the tail rate by a fixed factor, since $|B|\le C(1+d_B)^4$.

Let $H,\lambda>0$ with $\lambda H=D$, and let $b_+=b+O(1)$ be the next parameter. Require $\min\ell_\nu\ge 10H b$. Suppose a set function of a hidden integration domain $X$ satisfies $F(\varnothing)=0$ and
$$
 \begin{split}
    |F(X)|&\le E |X|,\\
    |F(X\cup I\cup J)-F(X\cup I)-F(X\cup J)+F(X)|
      &\le C b^p |I||J| e^{-(3\lambda/2)d_*(I,J)}                    \tag{2}
 \end{split}
$$
for disjoint $X,I,J$. Assume $F(X)$ can be computed from background data within a collar of $X$ of radius $r\le H b/256$. The formula may use the whole record of a label meeting this collar. The same convention applies to every local function below.

There is an exact expansion $F(\text{torus})=\sum_B u_B$ with supports as in (1) and
$$
    {\cal E}_{b_+}(u)
          \le C_0 E+ e^{-1.2D b},\qquad C_0=4^4\,256^8,               \tag{3}
$$
for sufficiently large $b$. $C_0$ is a numerical constant independent of $D,H,\lambda$ and the collar coefficient. The lower threshold on $b$ may depend on all the parameters in (2). The construction commutes with translations and uses common formulas on short intervals when $F$ has this property. In particular a dependence introduced by closing an axis is assigned a support covering that whole axis.

## 2. Differences and the closing term on a circle

Use one coordinate circle of length $m$, cap $\ell$, and temporarily fix all the other axes to a product $P$. For a circular interval $J=[p,q]$ following the positive orientation define
$$
 \begin{split}
 L(J)= {}&F(P\times J)-F(P\times[p+1,q])\\
         &-F(P\times[p,q-1])+F(P\times[p+1,q-1]).
 \end{split}
$$
Use empty sets for zero or negative lengths, with lifted endpoints throughout this formula. On an ordinary arc $A$ of length $<m$, summing $L(J)$ over its nonempty subintervals gives $F(P\times A)$ by telescoping. On the circle use all $L(J)$ of lengths $1,\ldots,\ell$ and one further functional
$$
         L(*)=F(P\times\text{circle})-\sum_{1\le|J|\le\ell}L(J).
$$
Every $L(J)$ of length at least two and at most $m-\ell$ is a mixed difference at its two endpoints. Its absolute bound from (2) is $C b^p |P|^2 e^{-(3\lambda/2)\min(|J|-1,\ell)}$.

For the closing functional, take a central interval $I$ of length $\ell$ and let $A$ extend it by $\ell$ on each side. The complement of $A$ has length at least $\ell$. By (2), omitting $P\times$ in the arguments,
$$
  F(\text{circle})=
     F(\text{circle}\setminus I)+F(A)-F(A\setminus I)
                           + O(C b^p m^2 |P|^2 e^{-(3\lambda/2)\ell}).
$$
Indeed the two changes are $I$ and the outside of $A$, with base $A\setminus I$. Also $F(A\setminus I)$ splits into the two individual interval values at the same accuracy, by using empty base. Expand all four ordinary arcs by telescoping. Each interval of length $\le\ell$ has total coefficient one. Those meeting $I$ are counted just by $A$. Those avoiding $I$ are counted by its complement, with the contributions inside the two guards canceling. Every remaining interval has endpoints at capped distance $\ell$, and there are at most $4m^2$ of them. This gives
$$
                 |L(*)|\le C' b^p m^2 |P|^2 e^{-(3\lambda/2)\ell}.    \tag{4}
$$
Using two guards and a gap here keeps the rate at the full cap. A comparison from a single central point to the edges of a window of length $\ell$ would yield only half that distance.

## 3. Averaging adjacent endpoint differences

Take $W=\lceil H b/128\rceil$. In each axis keep the closing functional. Replace the other functionals by
$$
       \widetilde L(p,t)= W^{-2}
          \sum_{j,k=0}^{W-1} L([p+j,p+t-1-k]),
                  \qquad 1\le t\le\ell+2(W-1).                        \tag{5}
$$
A summand is zero unless its indicated length belongs to $[1,\ell]$. Sum over all starts $p$ and displayed $t$. Each short $L$ occurs exactly $W^2$ times before division, including at the maximum length. For $t\le\ell$, (5) telescopes to four evaluations of $F$ divided by $W^2$, on intervals obtained by moving either endpoint inward by $0$ or $W$, with the two signs at each end. Negative lengths still use zero. Thus there is no unsmoothed short-length boundary term. Any effect of the upper cutoff occurs only near the cap.

Apply this decomposition in all four axes, taking the tensor product of the linear combinations of evaluations. Their sum is the exact value on the torus. For an averaged axis give the term the entire width-$t$ interval enlarged by $r$ on both sides, promoted to the full axis if the result exceeds $\ell$. A closing functional has full axis there. These supports include all background data by assumption.

### 3.1 Terms with $d_B\le H b_+$

No promoted or closing axes occur. Each width is at most $H b_++1\le 2H b$. By telescoping in all axes the absolute cost for fixed starts and widths is at most
$$
                         4^4 E (2H b)^4/W^8 .
$$
For given widths the number of starts giving a support containing a specified point is exactly $|B|$. This cancels the denominator of (1). Sum over at most $(2H b)^4$ width choices to get $C_0 E$. Estimating the differences without averaging would introduce a power of $b$ at each step.

### 3.2 Terms with $d_B>H b_+$

Choose an axis realizing $d_B$. For a closing functional use (4). For an averaged one every nonzero summand in (5) has length minus one at least $d_B-2r-2W-1$, including promoted widths. Thus the endpoint bound applies with distance at least $0.96 d_B$ for large $b$. On the other axes it is enough to use absolute sums of the defining coefficients. They cost at most a fixed polynomial in $1+d_B$. Indeed even a full axis has length at most $4d_B+3$ and a closing functional uses at most $1+4m^2$ evaluations on that axis. The size of $P$ in (4) also has this polynomial bound.

The number of indices of a given $d_B$ with support meeting a specified point is polynomial in $1+d_B$, by counting widths and then starts in each axis. This includes the promoted cases. The cost at diameter $d_B=h$ in (1) is therefore bounded by
$$
              C b^p(1+h)^q e^{-1.44\lambda h+\lambda(h-H b_+)} .
$$
Its sum for $h>H b_+$ is bounded by $e^{-1.2D b}$ for sufficiently large $b$. This proves (3).

## 4. The change of scale

Here is the estimate that lets the mixed-difference bound reappear at each step. Suppose (1) is at most $e^{-D x}$ with $x=b+O(1)$. Project the arguments of each term by cell division by two, preserving each whole axis, and include an extra collar of at most $H b/1024$ in output units. Use the projected set $B'$ **before any need to simplify its shape**, so that
$$
     d_{B'}\le d_B/2+H b/512+2,\qquad
     \sum_{B'\subset X}m_B\le16 |X|e^{-D x}.                          \tag{6}
$$
The first inequality follows in each capped coordinate, including a circle of odd length after division. The second follows because the whole input set $B$ is inside the inverse projection of $X$ if $B'\subset X$. For $a=1.7\lambda$ the tilted interaction norm is bounded by
$$
   \sup_y\sum_{B':\,y\in B'} (1+|B'|) e^{a d_{B'}}m_B
                                                 \le e^{-0.1 D b}.   \tag{7}
$$
To see this, sum (1) over the polynomially many input points projecting within the extra collar of $y$. Every contributing $B$ has at least one such point. Undo its denominator and include $1+|B'|$ at a cost polynomial in $1+b+d_B$. The exponent to bound, aside from this polynomial, is
$$
       -D x +1.7\lambda(d_B/2+H b/512+2)-\lambda(d_B-H b)_+ .
$$
It is maximal at $d_B=H b$, at most $-0.14 D b+O(1)$, and decreases with slope $-0.15\lambda$ thereafter. This proves (7).

Thus an input term with nearly the full allowed diameter can be treated as a small measurable perturbation in the compact and discrete comparisons at respective rates $1.7\lambda$ and $1.5\lambda$. Those comparisons require $\lambda$ sufficiently small, which can be achieved after fixing $D$ and all other finite collar coefficients, by enlarging $H$. The constant $C_0$ stays unchanged. In particular one can choose $D$ first so that $e^{D\sigma}>128 C_0$ for a fixed decrease $x-x_+\ge\sigma>0$.

