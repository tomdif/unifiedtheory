# Agreements on two separated pieces with a shared exterior

27 December 2026 (New York) · Conditional consequence for review · [Regional variance](WILSON_REGIONAL_AREA_BOUND.md) · [Prediction estimate](WILSON_INTERIOR_PRESSURE.md)

## 1. Keeping the shared data

Use the hypotheses of [the regional estimate](WILSON_REGIONAL_AREA_BOUND.md) and its $E$. Let $Z_r$ be all links outside the closed cube $Q_r(0)$. Let $A,B$ be any two other lists of links separated from each other by more than $2a$ in the physical maximum metric. They need not be separated from $Z_r$. Allow the two real readings $F=F(A,Z_r)$ and $H=H(B,Z_r)$ to depend arbitrarily on those pins. Assume $|F|,|H|\le1$.

For $r>4a$ and $P\ge100(1+r+a)$ one has
$$
 \boxed{\displaystyle
   \mathbb E\operatorname{Var}(F\mid Z_{r-4a})
       \le e^{C((1+r)^3+t)^{1+\epsilon}}\|F-H\|_2^2+e^{-t},
                       \qquad t\ge1.}                             \tag{1}
$$
Indeed apply [the regional bound](WILSON_REGIONAL_AREA_BOUND.md#1-the-estimate) at radius $r-4a$. All its small updates are contained in $Q_r$. For a cube missing $A$ the energy of $F$ is zero. Otherwise that cube misses $B$, so $H$ is measurable on its exterior and the energy is at most $\|F-H\|^2$. The polynomial count is absorbed into the constant in the exponent. In particular two almost agreeing **bits** admit a common predictor using the pins and an inner collar of width $4a$. A majority decision from that information mispredicts the first bit with probability at most twice the right side. Predicting the second costs at most this plus the original disagreement probability.

## 2. Removing the collar for nested families of readings

Let $r$ range in $[R,R+w]$, $w>0$, $4a<R$, $P\ge100(1+R+w+a)$. Allow **both** readings to change with $r$, with the separation still in force. Suppose the first family $\{F_r\}$ has, in the probability $L^2$ norm, a $\delta$-net of at most $N(\delta)$ vectors of norm at most one, uniformly in the mesh and volume. Each system has its own net. Assume measurability in $r$.

For any one fixed vector $g$ in a net, $v_g(r)=E(Q_r,g)$ is nondecreasing and between zero and one. Thus
$$
       \frac1w\int_R^{R+w}[v_g(r)-v_g(r-4a)]\,dr
                                         \le \min(1,4a/w).
$$
The difference of the two exterior projections is itself an orthogonal projection. For $g$ within $\delta$ of $F_r$, its squared norm on $F_r$ is at most twice its squared norm on $g$ plus $2\delta^2$. Sum the nonnegative terms over the net and apply (1). This gives
$$
 \begin{aligned}
    \frac1w\int_R^{R+w} E(Q_r,F_r)\,dr
          \ \le\ &2\delta^2+8N(\delta)a/w + e^{-t}\\
             &+e^{C((1+R+w)^3+t)^{1+\epsilon}}
                     \sup_{R\le r\le R+w}\|F_r-H_r\|_2^2 .        \tag{2}
 \end{aligned}
$$
No common net is required for the second family.

In particular if the agreements improve to zero uniformly over the interval in the ordered limits and the separation is bounded below by a fixed positive number, take these limits first with $a,t,\delta$ fixed. Then take $t$ arbitrarily large, $a$ arbitrarily small, and finally $\delta$ arbitrarily small. The averaged prediction error from the **unexpanded** exterior tends to zero. Dependence of $F_r$ on the mesh is allowed. The net hypothesis holds, for example, for fixed-length words in finitely many nested families of conditional projections acting on a fixed number of bounded inputs, by the [net argument for ordered projections](WILSON_INCREASING_BOXES.md#1-a-bound-independent-of-hilbert-space-dimension). For a single radius and arbitrary boundary-dependent readings, (1) still retains a collar.

## 3. Removing a logarithm for ordinary fine exteriors

In the application to time differences in [the regional rate estimates](WILSON_REGIONAL_CONSEQUENCES.md), only the fine exterior is used. Under [the full fixed-box information estimate (S17)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md#1-cutting-to-two-shells) one can therefore remove the logarithm in the numerator of (4) of [the pressure proof](WILSON_INTERIOR_PRESSURE.md#4-a-prediction-bound-without-a-spacing-loss). In that use the private signs inside $Q_{R/4}$ are compared to all fine links outside $Q_{3R/4}$. By data processing and (S17) with inner radius $R/4$ and **fixed** separation one, their mutual information is bounded by $C(1+R)^3$ for $R\ge 4$. The sign count is at least $c R^4$ for large $R$. Use (3) of the pressure proof and the same common observer argument for translates. This gives
$$
             \overline{\lim}\ \|\mathbb E[B\mid Z_R]\|^2\le C/R
$$
for the local time differences of order at least five under the additional assumptions specified there. Consequently the right side of the final rate bound of [the interface iteration](WILSON_REGIONAL_AREA_BOUND.md#4-reaching-the-boundary-exponent) can be taken to be $C_\alpha/(\log T)^{\alpha/3}$ for any fixed $0<\alpha<1$.

This last simplification uses only a fine exterior. The argument with a separator and sampled exterior in [the earlier proof](WILSON_EXTERIOR_PREDICTION.md) has a wider class of observations.
