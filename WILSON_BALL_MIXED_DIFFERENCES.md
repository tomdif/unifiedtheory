# A quantitative cost for mixed differences at separated links

28 December 2026 · Analytic argument for review · [Response law](WILSON_BALL_BOUNDARY_LAW.md) · [Coefficient matching](WILSON_PATCH_PROFILE_BOUND.md)

## 1. The cost discarded in the overlap inequality

Use the notation of [the response law](WILSON_BALL_BOUNDARY_LAW.md#1-a-signed-limit). Write $E=\sum_i\|Q_i h\|^2$, and let $d_{ij}$ be the shortest Euclidean distance of the link midpoints in ticks. In ordered pairs omit identical links, pairs on one plaquette and consecutive collinear links. Call the remaining set $\mathcal P$. Its pairs commute and
$$
       N_R(h)=\sum_{(i,j)\in\mathcal P}
                   \min\{d_{ij}^2,R^2\}\|Q_iQ_jh\|^2
$$
is nonnegative. When $W>0$ and $q$ is bounded, there is an absolute $\gamma>0$ such that
$$
 \boxed{\quad
 \frac{X_p-3W+4D}W+\gamma\frac{N_R(h)}E
          \le \tfrac12 q+2(2D/W-1)+o(1).\quad}                    \tag{1}
$$
The first term is itself nonnegative. The errors are uniform in the reading for fixed upper bound on $q$. In particular at the critical ratios (1) of the response law one must have $N_R=o(E)$. This controls the **sum over all distances at once**, including intermediate lengths.

To see this use the directional squares in [the translated form proof](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms). Denote its $D,O,A,\tau$ by $D',O',A',\tau$, with radius $R$ and profile $p$. If $C_{ij}=\sum_z p_{zi}p_{zj}$, the amount discarded in the unscaled comparison on each commuting pair is the inner product times
$$
              a_{ij}=A'-(1+\tau 1_{\parallel}) C_{ij}.
$$
For all sufficiently large $R$ and pairs in $\mathcal P$ this satisfies
$$
                  a_{ij}\ge c R^2\min\{d_{ij}^2,R^2\}
$$
for an absolute $c>0$. Indeed write $C_0=\sum_xp(x/R)^2$. For bounded distances the endpoint average gives
$C_{ij}=C_0-I R^2(d_{ij}^2+1/2)+o(R^2)$.
Consequently $D'=C_0-I R^2/2+o(R^2)$, $O'=C_0-3I R^2/2+o(R^2)$, and
$$
        a_{ij}/(I R^2)=d_{ij}^2-\tfrac12-\tfrac12 1_{\parallel}+o(1).
$$
The remaining parallel pairs have $d_{ij}^2\ge2$ and the perpendicular ones have $d_{ij}^2\ge3/2$. For distances growing to infinity with $d_{ij}/R\to0$ the same translation difference estimate gives $a_{ij}/(IR^2 d_{ij}^2)\to1$. For distances bounded below by a positive fraction of $R$, compactness and strict loss of autocorrelation give a positive lower bound on $a_{ij}/R^4$ along the sequence. These three alternatives exclude any sequence violating the uniform claim.

The possible negative excess on consecutive collinear neighbors totals at worst $-o(R^2)E$, since each link has only two such neighbors. Restore the scaling by multiplying by $R^4$ and use $W=SR^2 E$ with $S/R^4\to I$. The old upper bound for $X_p/W$ now has an extra subtraction $\gamma N_R/E$ for any fixed $0<\gamma<c/I$. Rearrangement proves (1).

## 2. Exterior localization

For each fixed $t>0$ and large $R$, every link $j$ of midpoint distance at least $(1+t)R$ from $z$ is at least $tR/2$ from all links of positive profile there. Its $Q_j$ commutes with $A_z$ and hence with $Z_z$. As $Z_z^2\preceq A_z$,
$$
 \begin{split}
 \frac{R^2}W\sum_{z,j:\ |x_j-z|\ge(1+t)R}\|Q_j Z_z h\|^2
 &\le\frac{R^4S}W \sum_{d_{ij}\ge tR/2}\|Q_iQ_jh\|^2\\
 &\le\max\{4/t^2,1\}\,N_R(h)/E .
 \end{split}
$$
This proves the second line of [the localization result](WILSON_BALL_BOUNDARY_LAW.md#3-localization-of-the-singularity). In particular, resampling the entire remote region at unit rate per link for an independent exponential time of mean $s R^2$ has half mean square effect on $Z_z h$ summing to $o(W)$ at the critical ratios for each fixed $s$. This follows from $x/(1+x)\le x$. No independence of the remote links as a family was used.

## 3. What the cost measures

On any included pair, hold all other links fixed and draw two independent copies of each of the two conditional links. Wilson locality gives product conditional law for this pair. Evaluate $h$ on the four combinations and take the alternating sum $H$. Its mean square is $4\|Q_i Q_jh\|^2$ after averaging over the fixed links. Indeed the one-variable terms cancel, and each pair among the four copies of the doubly centered term has zero covariance by conditioning. Thus (1) is a restriction on an observable four-reading statistic.

A positive lower bound on $N_R/E$ for *all* invariant readings would be false. A single plaquette trace has zero mixed difference on every pair in $\mathcal P$, since at least one of the two links is absent and the projections commute. A useful lower bound would have to exploit slowness as well as invariance. The [nested bare example](WILSON_BARE_BALL_PAIRS.md) also satisfies $N_R/E\to0$ in its ordered limits. Any such argument at fixed physical radius needs information beyond that example.
