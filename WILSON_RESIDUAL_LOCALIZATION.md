# How much of an almost unchanged reading can first appear at a late cut

27 December 2026 (New York) · Proof for review · [One-site update estimate](WILSON_FOUR_CUT_ANGLES.md) · [Application to two prediction fractions](WILSON_TWO_PREDICTION_FRACTIONS.md)

## 1. Removing updates beyond a chosen time

Use the [four consecutive cut hypothesis](WILSON_FOUR_CUT_ANGLES.md#1-the-only-numerical-input) of strength $\rho<1/2$ with additive error $\epsilon$, and $\rho>0$. Write
$$
   r=\frac{1-\sqrt{1-4\rho^2}}{2\rho},\qquad
   \kappa=1-2\rho,\qquad
   C_\rho=\frac{2}{\sqrt{1-4\rho^2}} .
$$
All indices in this proof are in steps of one fixed physical length $\ell$. Use a finite grid from $-k-1$ to $k+1$ on the original fine periodic Wilson field. The sites are complete spatial cuts $X_j$, and we update only the $m=2k+1$ interior sites. Take one extra remote cut $W$ in the complementary arc, optionally including in $W$ its independent random location. This cut is never updated. Each interior update on functions of the grid alone is unchanged on adding $W$, since its kernel uses only the two neighboring cuts.

For $|f(X_{-1},X_0)|\le1$ let
$$
 P_j=\mathbb E[\cdot\mid W,\ (X_i)_{i\ne j}],\quad
 \mathcal P=\frac1m\sum_{j=-k}^k P_j,\quad
       h=\mathcal P^T f,\qquad u_j(v)=\|(1-P_j)v\|_2 .
$$
$T$ is an integer number of updates in the averaging operator. Let $\mathcal F_i$ reveal $W$ and the grid from its left endpoint through $i$. For $1\le i\le k$ the following bound holds:
$$
 \boxed{\displaystyle
       \|h-\mathbb E[h\mid\mathcal F_i]\|_2
           \le C_\rho r^i+\frac{2T\sqrt\epsilon}{m\rho\kappa}.}     \tag{1}
$$
This controls the dependence of $h$ on the unrevealed right part even when it is nearly unchanged by every individual update. No bound on its variance or on the spectral gap of the entire update operator is used.

Define $\mathcal R$ by replacing **only** $P_i$ in $\mathcal P$ by the identity. The functions $\mathcal R^T f$ use cuts only through $i$. Indeed an update at a site $j<i$ reads neighbors at most $i$, and an update at $j>i$ fixes every such function. By induction no update to the right can transmit any information. Telescope the two powers with $\mathcal P$ acting first on $f$. This gives
$$
 \begin{aligned}
   \|h-\mathbb E[h\mid\mathcal F_i]\|_2
       &\le\|\mathcal P^T f-\mathcal R^T f\|_2\\
       &\le\sum_{t=0}^{T-1}\|(\mathcal P-\mathcal R)\mathcal P^t f\|_2
        =\frac1m\sum_{t=0}^{T-1} u_i(\mathcal P^t f).
 \end{aligned}
$$
With $J$ path adjacency and $B=(1-1/m)I+(\rho/m)J$, the [gradient calculation](WILSON_FOUR_CUT_ANGLES.md#2-the-two-neighboring-projections) gives
$$
           u(\mathcal P^t f)\le B^t u(f)
                              +\frac{2\sqrt\epsilon}{\rho\kappa}\mathbf 1.
$$
Sum the powers divided by $m$. The sum is bounded entrywise by $(I-\rho J)^{-1}$, itself bounded at entry $i,j$ by $r^{|i-j|}/\sqrt{1-4\rho^2}$. Only sites $-1,0$ contribute initially. This proves (1).

## 2. Removing two sites at once

If two consecutive interior sites $j,j+1$ have $u_j(h),u_{j+1}(h)\to0$ while $\epsilon\to0$, the distance from $h$ to its conditional mean omitting **both** sites tends to zero. Indeed put $a=P_{j+1}h$ and let $Q$ remove both sites. The conditional correlation bound on these sites given their two neighboring cuts implies
$$
     (1-\rho^2)\|a-Qa\|^2
           \le \|(1-P_j)a\|^2+\epsilon
           \le (u_j(h)+u_{j+1}(h))^2+\epsilon .
$$
It applies with arbitrary exterior readings as additional parameters since the two-site bridge conditional on its two ends is independent of that exterior. Equivalently generate the exterior from the ends and a uniform random seed. Fixing the seed gives a deterministic allowed test, and averaging adds no error. Since $Qa=Qh$ this proves the assertion.

There is a useful consequence for $M_i=\mathbb E[h\mid\mathcal F_i]$. If the two sites $i-1,i$ can be removed, use $\mathcal G=\mathcal F_{i-2}$. Then
$$
 \begin{aligned}
     M_i&=\mathbb E[h\mid\mathcal G,X_i]+o_{L^2}(1),\\
     M_{i+1}&=\mathbb E[h\mid\mathcal G,X_{i+1}]+o_{L^2}(1).
 \end{aligned}                                                     \tag{2}
$$
Indeed take the conditional mean omitting both sites and project it onto $\mathcal F_i$ or $\mathcal F_{i+1}$. The still unrevealed cuts have a bridge law specified by the most recent cut and the remote anchor $W$. The projected means thus have precisely the indicated smaller dependence, so the best approximation errors are no larger than the error removing both sites. These identities do not require $h$ to be independent of all earlier readings.

## 3. Interleaved observations

For a second observation grid containing one extra cut strictly between each of the original ones, reveal the new cuts together with $W$ and the two original endpoints. Call the resulting record $Z$. In the original path law
$$
            \mathbb E\operatorname{Var}(h\mid Z)
                                 \le \sum_{j=-k}^k u_j(h)^2 .      \tag{3}
$$
Indeed the original interior cuts are independent given $Z$. Apply variance tensorization conditionally, then remove the extra information in each single-site upper bound. One may even let the new cuts leave pairs of consecutive original interior sites unobserved between successive separators, using the two-site squared costs from §2 for those pairs. Hence for fixed grid size the unchanged part can be read on shifted observations in the limit. This does not make it a function of the original endpoints. The application below instead controls the rate at which the left-to-right martingale can gain information.
