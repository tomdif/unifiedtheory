# Removing the exchange sign and measuring what the sums reveal

29 December 2026 (New York) · Conditional estimates for review · [Angular calculation](WILSON_EXCHANGE_DIRECTIONS.md) · [Physical criterion](WILSON_EXCHANGE_STIFFNESS.md) · [Obstruction for arbitrary odd functions](WILSON_EXCHANGE_OVERLAP.md)

## 1. An even reading with a sharp variance lower bound

Use two independent copies given the shared data $I$, with all choices of time included there. Let $A=(f(X)-f(Y))/\sqrt2$ and $B=|A|$. Write $V=\operatorname{Var}(f\mid I)$. Then
$$
       \mathbb E[B^2\mid I]=V,\qquad
       \operatorname{Var}(B\mid I)\ge V/3 .                          \tag{1}
$$
To see this, set $s(x,y)=\operatorname{sign}(f(x)-f(y))$, zero on ties, and $h(x)=\mathbb E[s(x,Y)\mid I]$. In three independent draws the sum of the three products $s(X,Y)s(X,Z)$ and its two cyclic shifts equals one unless all the values coincide, in which case it vanishes. Hence $\mathbb E[h^2\mid I]\le1/3$. The conditional mean of $B$ is $\sqrt2\,\mathbb E[(f-\mathbb E[f\mid I])h\mid I]$. Cauchy–Schwarz proves (1). The coefficient is sharp for a uniform real reading on an interval.

In the directions of [the two-copy calculation](WILSON_EXCHANGE_DIRECTIONS.md), taking the absolute value does not increase energy. One can first use $\sqrt{A^2+\epsilon^2}$ and take the limit. The nearly binary exchange reading of the overlap proof loses its sign entirely in this operation.

## 2. A sufficient estimate on the magnitude alone

Let $S$ be the copy sums, or any specified data taken from those sums. Define the amount disclosed about the magnitude by
$$
       d_I(f)=\operatorname{Var}(\mathbb E[B\mid S,I]\mid I).
$$
An exact consequence of (1) is
$$
      \mathbb E[\operatorname{Var}(B\mid S,I)\mid I]
                  \ge V/3-d_I(f).                                  \tag{2}
$$
For $0<\eta\le1/3$, a bound $d_I(f)\le(1/3-\eta)V$ and an even inequality $\mathbb E\operatorname{Var}(B\mid S,I)\le\kappa^{-1}\mathcal D(B)$ give $\mathbb E V\le(\eta\kappa)^{-1}\mathcal D(A)$. Thus in the stationary crossing [the contraction bound](WILSON_EXCHANGE_STIFFNESS.md#1-one-crossing-and-its-copy) gives energy at least $\log(1+3\eta\kappa/b)$. One can work with an integrated disclosure bound throughout.

On the bridge, use $I$ including $J$ and $a=a(J/n)$ from [the physical criterion](WILSON_EXCHANGE_STIFFNESS.md#2-a-physical-length-with-pins). It suffices that for all relevant tests, uniformly,
$$
 \begin{aligned}
   \mathbb E[a\,d_I(f)]&\le (1/3-\eta)\mathbb E[a V]+o(1),\\
   \mathbb E[a\operatorname{Var}(B\mid S,I)]
          &\le (6\eta n/b)\mathcal D(B)+o(1)
 \end{aligned}                                                     \tag{3}
$$
with $\eta>0$ fixed. Multiply (2) by $a$, integrate and divide by $\eta$. The same irregularity tolerance as in that criterion applies. Here one can use a sufficient inequality on **even** readings in the conditional angular law. A lower bound on a gap for arbitrary odd functions is unnecessary.

There is also a direct diagnostic for failure. If $\mathcal D(A)=o(b/n)$, $\mathbb E V$ stays bounded below, and the even bound has $a$ bounded below by a positive constant, the magnitude $|f(X)-f(Y)|$ is predictable in mean square from the sums and the shared data with error tending to zero. If the estimate applies also to the square after rescaling $f$ into $[0,1]$, both endpoint values can then be recovered up to order away from the diagonal, as made precise in §4.

## 3. Zero disclosure on forests

Choose any subset of the original links forming a forest on the graph of gauge frames, and let $S$ consist of the copy sums only there. Then $d_I(f)=0$ exactly for every invariant reading. Indeed independent vertex gauges in a single copy give independent Haar links along the forest, regardless of the starting configuration. Root the trees, expose the root gauges, and expose fresh child gauges successively. This averaging leaves $f$ unchanged. The argument applies separately to each copy and so the two forests are independent of the two invariant readings. On the common frame of two adjacent fields one may not include both parallel copies of the same edge in a forest.

For partial sums, a natural energy uses the unit two-sphere cost on the observed links and **one third** the usual sum of both round gradient costs on the remaining links, with all unobserved coordinates free. The same factor of one third in [the exchange identity](WILSON_EXCHANGE_DIRECTIONS.md#2-a-factor-of-three-without-a-dimension-or-volume-loss) still holds after averaging. For a free link it follows immediately by differentiating $A$ in the two copies. Thus this is also an allowed energy in (3). With a forest of observations, one may use $\eta=1/3$ and needs only the even bound with coefficient $2n/b$ for that partial energy. The remaining conditional law has many free variables. This calculation does not assert its even estimate.

## 4. Recovering an unordered pair

It suffices to explain the diagnostic for $0\le f\le1$, by translating and scaling bounded real readings before using the square. Write $u=f(X)$ and $v=f(Y)$. Suppose predictions $\hat d,\hat e$ based on the data have vanishing mean squared error for
$$
                 d=|u-v|,\qquad e=|u^2-v^2|=d(u+v).
$$
Clip the predictions to $[0,1]$. For any fixed $\tau>0$, on $d\ge\tau$ predict the sum by $\hat s=\hat e/\max(\hat d,\tau)$, clipped to $[0,2]$. Then
$$
            |\hat s-u-v|\le (|\hat e-e|+2|\hat d-d|)/\tau .
$$
Thus $(\hat s\pm\hat d)/2$ recover the ordered high and low values in mean square on that event.

The spanning-forest argument prevents even the first magnitude prediction with vanishing error at positive variance when just those partial data are used. On the complete set of sums, (3) remains open.

