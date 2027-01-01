# A fixed physical resampling size removes the local zero rate

27 December 2026 (New York) · Conditional proof for review · [Passing gradients down the history](WILSON_WINDOW_GRADIENT.md) · [Exterior prediction](WILSON_EXTERIOR_PREDICTION.md) · [Four-cut consequence](WILSON_ONE_ANGLE.md)

## 1. The statement

Use the ordinary fine Wilson law at level $N$ together with the hypotheses of [the window gradient estimate](WILSON_WINDOW_GRADIENT.md), [the two-request V14 comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#2-local-conditional-sampling) including the tags, and [the exterior estimate](WILSON_EXTERIOR_PREDICTION.md). This last input uses the cell and pressure estimates on the actual cubes. All inputs apply to **the same family** with the same original bare parameters, in mesh limits followed by period limits. They include the selected-history and calendar assumptions stated in those proofs. No positive lower bound on a physical mass or on a uniform update gap is used here.

For a physical point $x$ and fixed $s>0$ write $\mathcal O(x,s)$ for the fine links with starting points outside its closed maximum-radius $s$ cube. Take arbitrary real fine-field readings $|H|\le1$, allowed to depend on the entire torus. Suppose
$$
       \overline{\lim}\ e_s(H)=0,\qquad
       e_s(H)=\sup_x \|H-\mathbb E[H\mid\mathcal O(x,s)]\|_1 .       \tag{1}
$$
Thus each small cube can be omitted **separately**, with no rate assumed even in the large-period limit. Use real $|F|\le1$ supported inside a fixed cube of radius $s/4$ and let $\tau_v$ denote time translation by a fixed positive **even integer** $v$ in physical units. Then
$$
       \boxed{\displaystyle
                      \overline{\lim}\ |\mathbb E H(F-\tau_v F)|=0.} \tag{2}
$$
The cube of $F$ can be placed anywhere in a fixed bounded physical region, and the readings can change on every mesh. This asserts no small variance of $H$. In particular a time-independent predictor is allowed.

## 2. A posterior bound with the whole exterior

Put $Y=U_h$, where $h$ is sufficiently high and fixed, with $h<N$. For any inner record $A$ of links or tags of the higher levels in the cube of radius $s/3$ about $x$, and the entire fine exterior $Z=\mathcal O(x,s)$, we use
$$
    \mathbb E\|\mathcal L(A,Z\mid Y)
            -\mathcal L(A\mid Y)\mathcal L(Z\mid Y)\|_{\rm TV}
                        \le C_s e^{-c_s D_h^{1/2}}.               \tag{3}
$$
Here TV is the supremum over events. The same conclusion holds for a bounded function of $A,Y$ against a bounded function of $Z,Y$, in integrated absolute conditional covariance, with the usual factor two and sup bounds.

We give details since a factor growing with $P$ in (3) would invalidate the use of fixed $h$. Take the boundary of the cube of radius $2s/3$. Use the exact hidden separator $S$ of [the history argument](WILSON_GUARD_RECOVERY.md#2-an-exact-separator-before-marginalization), keeping the entire $Y$. Namely include at every higher step the links and its tag variables within twice the maximum factor diameter of that boundary. This diameter is bounded in physical units by $\mathcal L_{b_h}/D_h$, including all steps, and is less than $s/100$ at high $h$. Conditioned on $Y,S$ the two sides are independent by the local forward density. In particular $A$ and $Z$ are conditionally independent there.

At every reverse step $i>h$ take **two simultaneous requests**, for $A$ and $S$, each with its accumulated coarser read sets. Set $u_i=D_{i-1}/D_h$ and $d_i=\lfloor c_0 s D_h\sqrt{u_i}\rfloor$ in the coarser grid for that step. With $c_0$ small, the total physical enlargements of either list are less than $s/20$ by $\sum u_i^{-1/2}<\infty$, including projection halos and rounding for high $h$. This gives the required separations $4d_i+10$. The two projection counts are each at most $C_s (1+D_h u_i)^4$ with harmless halo powers. Apply (V14) from the highest requested level down, so the correct coarser marginal is present at each replacement. Keep $Y$ throughout. As in [the local calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md#5-proof-of-the-estimates), the errors sum to at most
$$
      \sum_{i>h} C_s(1+D_h u_i)^C
                          e^{-c_s D_h u_i^{1/4}/b_h^{80}}
                     \le C_s' e^{-c_s' D_h^{1/2}} .
$$
We used $b_i^{80}\le C b_h^{80}u_i^{1/4}$ and $b_h=B+\xi\log D_h$. This compares the conditional pair $A,S$ to a product of two separate channels from $Y$. Replace them by the true marginals at a cost of at most three times the error in total. Apply the same true kernel of $Z$ given $S,Y$ and discard $S$. This proves (3). In particular there is no V14 request to simulate the full exterior.

## 3. A gradient at every fixed level

Let $H_h=\mathbb E[H\mid Y]$. For any one edge of $Y$ use (2) of [the gradient argument](WILSON_WINDOW_GRADIENT.md), directly with $H$ in place of $H_j$. Fix the center $x$ at the starting point of the output edge. The tag-retained score uses $Y$ and a higher-level record inside the $s/3$ cube for high enough $h$. In its conditional covariance with $H$ replace $H$ by the predictor given $\mathcal O(x,s)$, at integrated cost at most $C b_h e_s(H)$. Use (3) on the remaining covariance. This gives uniformly
$$
     d_h=\max_e\mathbb E|\nabla_e H_h|
              \le C b_h e_s(H)+ C_s e^{-c_s D_h^{1/2}} .            \tag{4}
$$
We reduced $c_s$ to absorb the score bound. This is a small but positive error at fixed $h$. **Merely applying a whole-box density comparison to this error would not work.** Its cost can be exponential in $D_h^4$.

Instead apply [the downward iteration](WILSON_WINDOW_GRADIENT.md#4-iteration-starting-at-a-fixed-level) to (4) at arbitrarily high fixed levels before fixing the final test box. Since the first term vanishes at every fixed level, (5) of that iteration holds. Hence for every sufficiently high fixed $h$,
$$
                       \overline{\lim}\ d_h=0.                     \tag{5}
$$
The argument also works on a sequence of meshes with $e_s(H)\to0$ and $N,P\to\infty$ if the specified uniform estimates are available. In particular it applies on further subsequences realizing the ordered limits for the exterior bounds below.

## 4. Removing the remaining signal

At fixed $h$, take any fixed $R$ much larger than the support radius and displacement of $F$. Replace $H_h$ by its conditional expectation given the $Y$ links outside the centered physical cube of radius $R$. The $L^1$ cost tends to zero in ordered limits. Indeed use (3) of [the one-window argument](WILSON_WINDOW_GRADIENT.md#2-the-cost-of-a-single-change) with the entire finite list of inside links at that fixed level. The same Haar-mean comparison, with a factor two to replace it by the conditional mean, costs at most $C_{R,h} d_h$ where $C_{R,h}$ is finite and independent of $N,P$. Now use (5).

For $B_*=F-\tau_v F$ this implies
$$
            \overline{\lim}\ |\mathbb E H_h B_*|
             \le C_{h,s,v,F}\left(\frac{\log(2R)}{R}\right)^{1/6}
$$
by [the exterior bound (1)](WILSON_EXTERIOR_PREDICTION.md#1-a-bound-against-the-entire-fine-exterior) at order one. Only a support bound enters the dependence on $F$. Outside $Y$ links are part of the permitted exterior observation. Send $R\to\infty$ at fixed $h$ to get zero.

Finally, for each of the two terms of $B_*$ separately use (3) at its own center, again replacing $H$ by the predictor in (1). This gives
$$
          |\mathbb E(H-H_h)B_*|
                 \le 4e_s(H)+ C_s e^{-c_s D_h^{1/2}} .
$$
Take the ordered limits, then send $h\to\infty$. This proves (2). The lack of a uniform rate for $C_{R,h}$ is harmless because (5) is an exact vanishing statement in the specified limits.

The proof concerns local time differences tested against bounded almost unchanged readings. It does not show that the latter are close to a constant, nor does it preclude a sequence of small positive rates with nonzero spectral weight at every positive scale.
