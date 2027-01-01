# An outside observer of a bounded Wilson reading

27 December 2026 (New York) · Conditional theorem for review · [Interior signs](WILSON_INTERIOR_SIGNS.md) · [Two-target separator](WILSON_PREDICTION_GUARDS.md) · [Local tail consequence](WILSON_LOCAL_TAIL.md)

## 1. A bound against the entire fine exterior

Use the one-reference and local continuation assumptions of [the interior-sign estimate](WILSON_INTERIOR_SIGNS.md), and assume the uniform calendar, forward and two-target V14 inputs of [the separator estimate](WILSON_PREDICTION_GUARDS.md) on the original Wilson cubes, down to **one fixed** $h$. No smallness of a covariance or positivity of a mass is assumed. Use the same mesh and volume limits in all of these inputs. For a physical cube of maximum radius $R$ about zero let $\mathcal O_R$ contain every fine link with starting point outside the cube. One may include all hidden and sampled variables down to $h$ outside that cube as well. The metric is the periodic maximum metric. Take $P$ sufficiently large at each fixed $R$.

For every real $|F|\le1$ with support in a fixed bounded physical neighborhood of zero, positive even integer $\ell$ and integer $p\ge1$, put $B=2^{-p}(1-\tau_\ell)^p F$. Then
$$
       \boxed{\displaystyle
       \overline{\lim}\ \|\mathbb E[B\mid\mathcal O_R]\|_2^2
         \le C_{h,p,\ell,F}\left(\frac{\log(2R)}R\right)^{p/(p+2)} .}       \tag{1}
$$
The ordered upper limit is mesh first and volume second. The constant uses only the support bound on $F$, not its modulus of continuity or any choice of its values on the fine lattice. The estimate holds also with the supremum over those $F$ taken before the limits. For $p=4$ the exponent is $2/3$. The estimate concerns prediction from the full exterior, which may have many more links than the input region. It gives no exponential rate.

## 2. The information capacity of a physical boundary

Take arbitrary $M$ binary outputs $U$ generated from the fine links in the cube of radius $R/4$, using private randomness independent of the history conditional on the fine field. Let $Z$ be all fine and sampled exterior variables beyond $3R/4$ down to $h$. We claim, for $R$ sufficiently large,
$$
                    I(U;Z)\ \le\ C_h R^3\log(2R)+C_h M R^{-10}.     \tag{2}
$$
The proof needs no continuation estimates. The bound holds uniformly in $N>h$ and $P\ge4R$ subject to the scheduling and sampling inputs. In particular it does not charge the number of bits in a raw fine boundary.

Use the boundary $\Sigma$ of the cube of radius $R/2$ and retain the raw output $T$ within $w=\lceil C_h'\log(2R)\rceil$ **grid units at $h$** of this boundary. Include all orientations based there. Its number of links is at most $C_h R^3\log(2R)$. We have
$$
  \left\| \mathcal L(U,T,Z)
      -\mathcal L(T)\mathcal L(dU\mid T)\mathcal L(dZ\mid T)
                      \right\|_{\rm TV}\le C_h R^{-10}.             \tag{3}
$$
Here is the locality detail in applying the [two-target proof](WILSON_PREDICTION_GUARDS.md#2-the-two-target-argument). The exact hidden separator $S$ contains all higher links and tags in a fixed neighborhood of $\Sigma$, as in [the general separation argument](WILSON_GUARD_RECOVERY.md). Once $S,T$ are given, the two sides have no common factor. Compare the separator requests jointly with the requests for **only the interior fine links**, retaining the full level $h$ field. The two inverse read lists stay separated by order $R$ in physical units. At a step with $u_i=D_{i-1}/D_h$, the projection counts in both lists are at most $C_h(R+1)^4 u_i^4$. No exterior requests are needed, even though $Z$ can occupy most of the torus. Taking $d_i=\lfloor c w\sqrt{u_i}\rfloor$ as in that proof, V14 costs at most
$$
          \sum_{i>h} C_h(1+R u_i)^{C_h} e^{-c_h w u_i^{1/4}}
                     \le C_h R^{-10}.
$$
The first list is recovered using only $T$. The same marginalization, followed by the exact exterior kernel given $(S,T)$, proves (3), with the coins for $U$ added by data processing.

At fixed $h$, conditional on the finer inputs and tags every output noise density against probability Haar is bounded above by $e^{a_h}$ for fixed $a_h$. Conditional independence at this last step therefore bounds the joint density of $T$ given $U$ by $e^{a_h|T|}$, by mixing. The expected divergence of this density from product Haar dominates $I(U;T)$, giving $I(U;T)\le a_h|T|$.

For clarity, (3) controls the mean TV of $\mathcal L(U\mid T,Z)$ and $\mathcal L(U\mid T)$ since the $T,Z$ marginal is the same on both sides. Couple the two finite conditional laws maximally. If the probability of a mismatch is $\epsilon$, revealing the mismatch flag and the other word when necessary costs at most $h_2(\epsilon)+\epsilon M\log2$ in conditional entropy, with $h_2$ the binary entropy in nats. Hence
$$
      I(U;Z)\le I(U;T)+I(U;Z\mid T)
                   \le a_h|T|+h_2(\epsilon)+\epsilon M\log2 ,
$$
where $\epsilon\le C_hR^{-10}$. This proves (2).

## 3. From a common observer to a single center

Use the private signs and $M\ge c_0(R/d)^4$ of [the interior array](WILSON_INTERIOR_SIGNS.md#1-a-prediction-cost). The center of each translate is within $R/8$ of zero. Thus the entire exterior outside radius $R$ about that center is among the measurements of $Z$. The norms of the predictors from the individual translated exteriors are all equal by translation invariance. Translations by $4d$ physical units are aligned on every level. Projection contraction and [the entropy bound (2)](WILSON_INTERIOR_SIGNS.md#1-a-prediction-cost) now give
$$
   \begin{aligned}
    \overline{\lim}\ \|\mathbb E[B\mid\mathcal O_R]\|_2^2
       &\le \overline{\lim}\,\frac1M\sum_i
                              \|\mathbb E[B_i\mid Z]\|_2^2\\
       &\le C_{p,\ell}d^{-2p}
                     + C_h d^4\,\frac{\log(2R)}{R}+C_h R^{-10}.
   \end{aligned}
$$
Take an integer $d$ comparable to $(R/\log(2R))^{1/(2p+4)}$. The size restrictions hold eventually and the first two terms give (1). We have taken both limits at each fixed $R,d$. Nothing requires an analytic estimate uniform as the number of interior marks grows with $P$.

The same proof works for differences in any coordinate, and for complex readings by separating the real and imaginary parts. Larger fixed difference orders give any fixed exponent below one in (1), at the price of changing the tested reading. In particular this is no proof of exponential decay or of a mass gap.

