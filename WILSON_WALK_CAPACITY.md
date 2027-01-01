# Summing lattice paths using the six counts at each vertex

29 December 2026 (New York) · Proof for review · [Path weights](WILSON_RADIAL_WALK.md) · [Area theorem](WILSON_RADIAL_AREA.md) · [Finite verifier](scripts/wilson_radial_walk_checks.py) · [Record](data/wilson_radial_walk_checks.json)

## 1. Statement

Use a spatial cubic torus with all periods even and at least six. For each walk $v$ from $a$ write $n_x$ for the number of departures from $x$ and $q_x$ for the incidence triple of the edges used exactly once. Use
$$
    w(v)=\prod_x V_{n_x}(B)c^{h(q_x)}
$$
with [the vertex factors](WILSON_RADIAL_WALK.md#4-from-edge-factors-to-independent-vertex-factors) and [the credit table](WILSON_PAIR_TILT.md#4-which-spatial-links-to-integrate). Let $\rho=.99999$. Select one coordinate and let $D(v)$ be the signed displacement in that coordinate before reduction modulo its period. Use either sign convention. The following parameters work.

| $B$ | $c$ | $\theta$ | Upper bound at the empty state | Upper bound at first hit |
|---:|---:|---:|---:|---:|
| 1.070 | .6512 | .12 | .999628 | .845890 |
| 1.060 | .6470 | .24 | .998184 | .846802 |
| 1.050 | .6430 | .33 | .999023 | .846120 |
| 1.040 | .6400 | .39 | .999499 | .847391 |
| 1.020 | .6310 | .50 | .998216 | .845118 |
| 1.001 | .6250 | .59 | .998272 | .843391 |

For a fixed $d\ne a$, summing over first hits at arbitrary positive times gives
$$
       \sum_{v:\,a\to d\ {\rm first}}\rho^{-|v|} e^{\theta D(v)}w(v)
             \le .848 .                                             \tag{1}
$$
For all paths of any fixed length $m\ge1$ we also have
$$
       \sum_{|v|=m}\rho^{-m} e^{\theta D(v)}w(v)\le3 .                \tag{2}
$$
Let $r$ be the shortest coordinate distance from $a$ to $d$ in the chosen direction. Averaging both signs gives an ordinary first-hit sum at most $.848/\cosh(\theta r)$ and a length-$m$ sum at most $3\rho^m$. The lift takes care of all winding paths.

## 2. A local recursion

Order the six directions with the distinguished positive and negative directions first, then two opposite pairs. Write $\bar i$ for reversal and $\sigma_j=1,-1,0,0,0,0$ for the displacement of a step. Attach positive numbers $t_j(l)$ to the $l$-th use of an undirected edge when that use is in direction $j$. Both ends see the same number on that step. The constants are listed in the verifier as integers divided by $10^5$, in three rows of five indexed by positive, negative and transverse directions. Use entry five for all further uses.

After any departure from a vertex record the vector $s$ of its six incident use counts. This counts both arrivals and departures. At an ordinary vertex it has even total $2n$ and at $a$ it has odd total $2n-1$. The empty state is used at an unvisited ordinary vertex. Let $q(s)$ count the entries equal to one within each pair. We require positive $F(s)$ such that
$$
 F(0)=1,\qquad
 F(s)\ge G(s)=\rho^{-n} V_n(B)c^{h(q(s))},\qquad n=\lceil|s|_1/2\rceil .
$$
For every possible incoming incidence $i$, put $u=s+e_i$. Impose
$$
 \sum_{j=1}^6 e^{\theta\sigma_j}t_j(u_j+1)F(u+e_j)
          \le t_{\bar i}(s_i+1) F(s).                               \tag{3}
$$
At the very first step put
$$
 A=\sum_j e^{\theta\sigma_j}t_j(1)F(e_j).
$$
The last column of the table bounds $A\sqrt c/\min_j t_j(1)$. The verifier also checks $A/(c\min_{j,l}t_j(l))<3$.

## 3. Why these inequalities sum paths

At the initial departure take the summands of $A$ divided by $A$ as probabilities. After each arrival, take the summands of (3) divided by its right side. This is a subprobability rule, with any missing mass going to termination. It is defined even for immediate backtracking and repeated visits at $a$. In particular the total probability of all paths of a fixed length is at most one. The same holds on the family of first-hit paths because no such path extends another one.

For a prefix of length $m\ge1$ let $s_x^-$ be the state after the last departure from $x$, zero if none. At the last vertex this omits the final arrival. If the last step points in direction $j$ and was the $l$-th use of its edge, the product of probabilities is exactly
$$
       \frac{e^{\theta D(v)}}{A}\ t_j(l)\prod_x F(s_x^-).            \tag{4}
$$
Indeed each outgoing edge factor cancels against the corresponding incoming denominator at the next step except at the final arrival. The $F$ factors telescope separately at each vertex, starting with $F(0)=1$ away from $a$.

At a first hit the last vertex has no departure and the missing arrival contributes precisely $\sqrt c$ to the path weight. The last edge is new. Use (4) and the bound on $A\sqrt c/\min_j t_j(1)$ to get (1). In a general prefix the number of departures at the endpoint has not changed with the missing arrival, and $0\le h\le1$. The change in credit costs a factor at most $1/c$. This proves (2), including paths returning to $a$.

## 4. Reproducing the finite test

For $n\ge6$ take
$$
                  F(s)=\frac{(B/(2\rho))^n}{(n+1)!}.
$$
This dominates $G$ since the ratio of sphere integrals is at most one and $h\ge0$. Inequality (3) here follows from
$$
 \frac{B}{2\rho(6+2)}
 \,\frac{\max t}{\min t}\sum_j e^{\theta\sigma_j}<1 .
$$
For $n<6$ take the maximum of $G(s)$ and the six continuation costs in (3) divided by their incoming factors. At $n=0$ test the continuation alone against one and set $F(0)=1$. Within the four transverse directions, reversing either pair or swapping the pairs preserves the recursion. In this quotient the finite part below six visits covers 966 even states and 634 odd states.

To obtain upper bounds on $V_n(B)$, let $a_j$ be the coefficient of $x^{2j}$ in $z(Bx)^6$. The square of the expectation factor in (5) of the [path expansion](WILSON_RADIAL_WALK.md#4-from-edge-factors-to-independent-vertex-factors) is at most
$$
  1-\frac{1}{z(B)^6}\sum_{j=0}^{13}a_j
       \left(1-\left[\frac{(j+1)!(n+1)!}{(n+j+1)!}\right]^2\right).
$$
All omitted subtractions are nonnegative. Use Arb at 160 and 240 bits. At the boundary $n=6$ round up the formula for $F$ to units of $10^{-22}$ when used on the left at $n=5$. The tail itself uses the exact formula. Round all bases and successive maxima upwards to the same units. In the integer recursion round each exponential upwards to units of $10^{-14}$. Thus every upper continuation cost is feasible if used as the next lower bound on $F$. The empty state and first step are tested last. The two precisions give identical recorded bounds.

