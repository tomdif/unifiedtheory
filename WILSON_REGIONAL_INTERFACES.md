# Matching along chosen interfaces

27 December 2026 (New York) · Conditional proof for review · [Full regional inequality](WILSON_REGIONAL_RESAMPLING.md) · [Iteration](WILSON_REGIONAL_AREA_BOUND.md)

## 1. A sparse set of small updates

Use the hypotheses, $G$, $a$, $R$ and $E=E_U$ of [the regional result](WILSON_REGIONAL_RESAMPLING.md). Fix a subset $J\subset G$ and take $\tau=a/1000$. Suppose there is a collection of cubes $Q_{s_i}(z_i)$ contained in $Q_{R+2a}(0)$ with pairwise maximum-distance separation at least $a$. Assume that
$$
 \left\{ y\in Q_{R+18\tau}(0):
                      \operatorname{dist}(y,J)>a/2\right\}
                    \ \subseteq\ \bigcup_i Q_{s_i-2\tau}(z_i),      \tag{1}
$$
with $s_i\ge 2\tau$. Distance to an empty set is infinite. Thus most of the region can be left to much larger updates in disjoint cells. Centers in $J$ will be needed only where those cells do not suffice.

For any $\epsilon>0$, uniformly on all real $|f|\le1$ and $t\ge1$,
$$
 \boxed{\displaystyle
     E(Q_R(0),f)
       \le \exp[C((1+R)^3+|J|+t)^{1+\epsilon}]
             \left(\sum_{x\in G} E(Q_a(x),f)
                          +\sum_i E(Q_{s_i}(z_i),f)\right)+e^{-t}.} \tag{2}
$$
One can restrict the first sum to $J$ in the deep-mesh part of the proof. The full sum here includes a direct fine-lattice argument at shallow depth.

## 2. Refinement with only the indicated centers

Set
$$
                     X=(1+R)^3+|J|+t+X_0 .
$$
Use §2 of the regional result with this $X$, including its choices of $H,l$ and the final prediction comparison with read radius $\tau$. The bounds requiring $\log(2+(1+R)D_h)\le C_* b_h$ still hold. Assume first $H<N$.

Run the sixteen stages of [the paired construction](WILSON_COUPLED_REFINEMENT.md) on $J$ alone. At each stage the number of inserted links at $H$ is at most $C_a |J|D_H^4$, so the initialization in (3) there can use $C_a b_{H+1}|J|D_H^4$ in place of the volume term. Indeed the inserted set is just the union of radius-$3a/4$ cubes. The two-density comparison there used only the number of inserted links. The rest of that proof uses the common enclosing region only for the logarithmic restriction on the modification count. In particular the agreement forced outside the enlarged disagreement set uses the exchange comparison with a factor depending on the **previous domination**, without a new volume term. The initialization addition, including $X$, therefore remains at most $X^{1+10\delta}$ with $\delta=\epsilon/200$ for $0<\epsilon\le1$.

The deterministic outer disagreement radius after sixteen stages is at most $R+18\tau$. Every point within $a/2$ of a center of $J$ is then in agreement because $a/8>16\tau$. By (1) the two final fields at $l$ differ only in
$$
                             D=\bigcup_i Q_{s_i-2\tau}(z_i).
$$
Use the original uniform pair as in the regional result. At the end of the first branch now take **one** transition changing the level-$l$ field to the end of the second branch and also replacing the uniforms in $D$ by those of the second array. This costs one transition on $D$. Assign any remaining uniforms in the initial disagreement region to centers of $J$ at distance at most $a/2$ by (1), and change them in at most sixteen groups. Follow the second branch back. There are at most 49 transitions. Every intermediate uniform array has the product law independently of the coupled fields on the retained path. The log marginal bound $M_*\le X^{1+\epsilon/2}$ and the same discard bound from the regional proof still apply.

For the additional transition insert the common exterior predictor at $D$ in the auxiliary law, at cost at most $4e^{M_*}E_{\mathcal V}(D,f')$ in squared change. Transfer this term by the union upper comparison to the true fine update on $\bigcup_i Q_{s_i}(z_i)$, with the same TV allowance for the enclosing region. The separation hypothesis permits conditional product variance on this union once the mesh is fine enough. Thus the additional term can be paid by the second sum of (2). All other steps use the first sum as before. The constants from Cauchy–Schwarz, the TV errors and the extension to global readings are handled as in [§§3–4 of the regional proof](WILSON_REGIONAL_RESAMPLING.md#3-a-bounded-number-of-stages). This proves (2) in the case $H<N$.

## 3. A bare comparison using ordered substitutions

For $D_N\le X^{2\delta}$ a whole-volume comparison at $N$ would use too much. Instead draw two independent samples conditional on the common exterior of $Q_R(0)$. Order all starting vertices of the cube lexicographically in an unwrapped grid. Exchange their four outgoing links in this order, keeping the two full arrays. The first field thus runs from the first endpoint to the second in at most $C(1+R)^4D_N^4$ moves.

Each intermediate pair has law dominated by
$$
                  \exp[C b_N(1+R)^3 D_N^3]
$$
times the original pair law. Indeed the deterministic prefix exchange is a reference-preserving involution at fixed exterior. A plaquette price cancels in the sum over copies unless its starting vertices straddle the prefix boundary. There are at most $C(1+R D_N)^3$ such plaquettes. To see this, the prefix is a union of at most four coordinate boxes, one for each choice of first different coordinate from the next vertex. The starting vertices of a plaquette lie within two ticks and the two-tick boundary neighborhoods of those boxes have that many sites. The full and empty cases have the same bound. Each Wilson price has oscillation at most two. Conditional normalizers are unchanged.

For each move insert the exterior predictor of $f$ for a nearest center of $G$, at distance at most $a/2$. The squared change integrates to at most four times the above domination times the corresponding small update energy. Cauchy–Schwarz on the ordered path costs at most the number of moves, and the maximum repetition count is bounded by that number as well. The log of these polynomial charges and $C b_N(1+R)^3 D_N^3$ together fit $C' X^{1+\epsilon}$ by $b_N\le C\log X$. This proves (2) at shallow depths, with no error. Enlarging constants absorbs $X_0$.

Condition (1) permits disconnected sets of interfaces. No precision about their shape on the finest lattice is needed.
