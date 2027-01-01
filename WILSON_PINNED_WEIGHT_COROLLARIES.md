# Response of a conditional mean to a change of one observed link

27 December 2026 · Proof for review · [Variance weights](WILSON_WEIGHTED_POSTERIOR_GAP.md) · [Score moments](WILSON_AVERAGED_SCORES.md) · [Exchange](WILSON_FIXED_RANGE_EXCHANGE.md)

## 1. A spatial bound in gradient norms

Use the [actual Wilson stack](WILSON_AVERAGED_STACK.md#1-statement), $N=2^J$, and write $U$ for all integrated links in the simultaneous tree section. Write $D=(V,U_F)$ with $F$ any deterministic subset of the free links. Take a smooth scalar reading $f(U)$ independent of the output parameter $V$ and set $H(D)=\mathbb E[f(U)\mid D]$. Use the round metric and the final-cell distance $d$. The following estimates are uniform over rectangular periods divisible by $N$ and over $F$.

There is a polynomial $P=C N^a$ such that for $b\ge P$, $1\le r<\infty$, any output link $v$,
$$
 \boxed{\displaystyle
 \|\ |\nabla_v H|\ \|_{L^r(D)}
  \le P r^2\left(\sum_{e\notin F} e^{-d(v,e)/P}
        \|\ |\nabla_e f|\ \|_{L^{r(P+1)}(D,U)}^r\right)^{1/r}.}       \tag{1}
$$
In fact there are nonnegative weights independent of $f$, with
$$
 \begin{aligned}
 |\nabla_v H(D)|^r
    &\le\sum_{e\notin F}\mathbb E[
                    W_{ve}^{(r)}|\nabla_e f|^r\mid D],\\
 \|W_{ve}^{(r)}\|_{L^{1+1/P}(D,U)}
    &\le (P r^2)^r e^{-d(v,e)/P}.                                  \tag{2}
 \end{aligned}
$$
There is no factor growing with $b$ at fixed $J$. The moment on the right of (1) can be much higher than the moment on the left.

## 2. Score insertion on the exchanged components

Take the two posterior draws and the graph in [the fixed-range construction](WILSON_FIXED_RANGE_EXCHANGE.md). The tree section uses transformations independent of $V$, and the reference volume for the unrecorded group links does not change when $V$ changes. Differentiation under the compact integral gives
$$
          \nabla_v H=\operatorname{Cov}(f(U),S_v(U)\mid D),
$$
where $S_v$ is the last likelihood score at $V_v$ in a fixed tangent frame. The possible dependence of other coordinates in the graph construction on $V$ plays no role in this identity. All changes of variables below are made **after** differentiation.

A deterministic list of at most an absolute $D_2$ tiles suffices to read $S_v$ in the $Z$ variables. Indeed the raw score reads a bounded stencil and the map from $Z$ to $U$ has range at most $l$ with tile side at least $l$, allowing shorter whole circles. Call components touching that list selected. Exchanging all selected components, denoted by $\mathscr A$, changes the score in the first copy to that in the second. The exchange preserves the graph and joint law conditional on $D$. Therefore
$$
 \nabla_v H
     =\mathbb E\big[S_v(U)\big(f(U)-f(U^{\mathscr A})\big)\mid D\big].
$$
Here the crossed term equals the expectation of $f(U)$ times the second score, since the simultaneous exchange is an involution.

Write $R_v$ for the maximum norm of this score on the first copy after **any subset** of those selected components is exchanged. This random variable is invariant under all these exchanges. In a deterministic order given the graph there are at most $2^{D_2}$ choices, each preserving the augmented law. Thus by [the score bound (2)](WILSON_AVERAGED_SCORES.md#1-exponential-row-bound-in-every-finite-moment),
$$
                  \|R_v\|_q\le 2^{D_2} C\sqrt{q b},\qquad q\ge1.    \tag{3}
$$
Apply Jensen, telescope the difference over the ordered selected components, and bound the $r$-power of the sum by $D_2^{r-1}$ times the sum of $r$-powers. In each term undo preceding swaps by invariance. For each fixed candidate tile set $C$ touching the list, let $E_C$ mean it is a component and let $W$ redraw the raw links in $B_C$ as in [§4 of the exchange proof](WILSON_FIXED_RANGE_EXCHANGE.md#4-an-inequality-retaining-component-events). The two terms obtained by inserting $f(W)$ have the same bound because exchanging $C$ preserves $R_v$, $E_C$ and the exterior used for the redraw. Hence
$$
     |\nabla_v H|^r\le
       2^r D_2^{r-1}\sum_{C}
        \mathbb E[\mathbf 1_{E_C} R_v^r |f(U)-f(W)|^r\mid D] .       \tag{4}
$$
The redraw is defined for each fixed $C$ even when its event fails.

## 3. Projection of the weighted changes

For each $C$ concatenate the [Haar-preserving changes](WILSON_RAW_BRIDGE_COSTS.md#2-paths-and-their-density-cost) for the pair $(U,W)$. With $L_e$ the moving logarithm and $U_{e,t}$ the first member,
$$
 |f(U)-f(W)|^r
    \le |B_C|^{r-1}\sum_{e\in B_C}|L_e|^r
              \int_0^1|\nabla_e f(U_{e,t})|^r\,dt .
$$
Skip empty lists. Let $w$ denote the density on $(D,U)$ obtained for one link and time by pushing $\mathbf1_{E_C} R_v^r |L_e|^r$ times the joint law onto $(D,U_{e,t})$. As in [the projected density bound (3)](WILSON_RAW_BRIDGE_COSTS.md#3-projected-density-of-an-intermediate-link-change), for $p=1+M^{-100}$, with $r_{e,t}$ the pair density ratio,
$$
   \|w\|_p^p\le
      \mathbb E[\mathbf1_{E_C} R_v^{rp}|L_e|^{rp} r_{e,t}^{p-1}].
$$
Indeed the $p$-power of the conditional expectation of $\mathbf1_{E_C}R_v^r$ given $D,U,W$ is at most that of the integrand averaged conditionally. Only the ratio of the two raw interior densities enters the change of measure.

For $k=|C|$ the raw proof gives $\mathbb E r_{e,t}^{4(p-1)}\le e^k$ by the same argument using $\lambda=4(p-1)M^2$. Also $\||L_e|\|_q\le C\sqrt{M q/b}$ for $q\ge1$ by [the first two sections there](WILSON_RAW_BRIDGE_COSTS.md) and the single-cell exponential moment. Apply Hölder with four equal exponents, including (3). The powers of $b$ cancel, giving
$$
       \|w\|_p\le (C'\sqrt M\,r)^r
                            e^{k/(4p)}\Pr(E_C)^{1/(4p)} .           \tag{5}
$$
The constant can depend on the absolute $D_2$.

Integrate $w$ in $t$, multiply by $2^rD_2^{r-1}|B_C|^{r-1}$ and sum over $C$ in (4) for each $e\in B_C$. These are weights for the first line of (2) by disintegration. The common conull set argument of [the variance proof](WILSON_WEIGHTED_POSTERIOR_GAP.md#2-proof) applies, using continuity of the conditional covariance. At size $k$ there are at most $D_2(2+D_*)^{2k}$ such sets, $|B_C|\le M^{24}k$, and $d(v,e)\le C_0 l(k+1)$. For $k\ge2$ use the component bound $e^{-A_0 k}$ for the probability in (5), with $A_0>100(1+\log(2+D_*))$. After counting, half the exponential decay gives a factor $C e^{-d(v,e)/(C_1 l)}$. The remaining sum of $k^{r-1}$ times exponential decay is at most $(C_2 r)^r$. The singleton term uses just the distance bound and probability at most one. This proves (2) by Minkowski and an enlargement of $P$. Hölder then gives (1).

## 4. What transfers

With $F$ empty one may start even with a non-invariant smooth reading of the original lower fields for (1). First average over the omitted vertex rotations, which are independent Haar given the section and $V$. Differentiating this average in a section link acts on just the corresponding original link by an isometry. Jensen gives (1) with original gradient norms. This assertion only concerns the **mean**. The variance in the omitted rotations is a separate term for such a reading.

For example, if every link gradient is bounded by one, then the response at one observed link has $L^r$ norm at most $P' r^2$ for a polynomial $P'$, by the four-dimensional shell sum and the link count per cell. Thus $\Pr(|\nabla_v H|>eP' r^2)\le e^{-r}$ under the true data law. Summing the square of (1) at $r=2$ over $v$ instead gives a bound by a polynomial times the sum of squared higher gradient norms, independent of the number of sites in the support. A lower norm on the left and the loss with depth both matter. Iterating (1) does not give a uniform estimate on physical scales.
