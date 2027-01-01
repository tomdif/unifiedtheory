# Bringing two fields into agreement on many cubes at once

27 December 2026 (New York) · Conditional argument for review · [Seed alignment](WILSON_WINDOW_SEED_ALIGNMENT.md) · [Exchange rule](WILSON_LOCAL_EXCHANGE_RULE.md) · [Application](WILSON_REGIONAL_RESAMPLING.md)

## 1. One stage

Let $\mu_i$ denote the actual marginal at level $i$ of the selected history. Assume the same single-law estimates as for the two linked arguments, at fixed $B$. Fix a physical size $a>0$ and $\tau=a/1000$. Take centers in a bounded part of the torus, at pairwise maximum distance at least $2a$. Write $C(u)$ for the union of closed cubes of radius $u$ at the centers. Use starting points to locate outgoing links. Let $A$ be a deterministic set containing all the current disagreements, and let $A^{+\tau}$ denote its closed physical enlargement by $\tau$. Both $A$ and all cubes of radius $2a$ used here are in a common nonwrapping box of radius $R_*$, with room for the indicated buffers.

Consider the same sequence of windows from $H$ to $l\le N$, in order of increasing $D$, each satisfying the hypotheses of [the local choice of exchange](WILSON_LOCAL_EXCHANGE_RULE.md). Write $d_h=\lceil b_h^D\rceil$ for their layer widths, with $D$ fixed there. Assume $\log(2+(1+R_*)D_h)\le C_* b_h$ with room to enlarge $C_*$ by fixed constants. Impose
$$
               \sum_{h\text{ starting a window}}
                           1000d_h/D_h <\tau/2 .                      \tag{1}
$$
Use sufficiently high starting levels so all the local read margins below fit. The number of windows is $q$.

The input is **any** subprobability on pairs of level-$l$ fields $(X^0,X^1)$ agreeing outside $A$ with each marginal bounded by $e^m\mu_l$, $m\ge1$. With a small loss we extend this pair by two fields $(T^0,T^1)$ on the same grid. The following equalities hold on the retained part.
$$
 \begin{aligned}
 T^\alpha&=X^\alpha &&\text{off } C(7a/8), \quad \alpha=0,1,\\
 T^0&=T^1 &&\text{on } C(5a/8)\ \text{and off } A^{+\tau}.
 \end{aligned}                                                       \tag{2}
$$
In particular the operation makes agreement on the new cores, with only a small enlargement of the previous disagreement set elsewhere. For a constant depending on $a$ and the history take
$$
 \begin{aligned}
 M_H&\ge m+q+1+C_a b_{H+1}(1+R_*)^4D_H^4,\\
 M_j&=b_h^{200}M_h\qquad (h\longrightarrow j).
 \end{aligned}                                                       \tag{3}
$$
Each new field has marginal at most $e^{M_l}\mu_l$. Total discarded mass is at most $20 q e^{-4M_H}$. No independence or product bound on the two input fields is required, and no conclusion about a product bound on the two new fields is made.

## 2. Preparing the three sources

Take one independent trajectory called the donor, using the true normalized law for $H$ through $l$ including all seeds. The **same** donor serves both copies. For the two original inputs draw their coarser fields from $l$ down to $H$ using common forward noises and tag uniforms. Fill the hidden seeds by [the alignment proof](WILSON_WINDOW_SEED_ALIGNMENT.md). Request agreement on every lower site within the box of modification (including a margin $a/2$ if needed) of distance at least $\tau/4$ from $A$. One can take the box to include $C(2a)$ as stipulated. Indeed the total forward radius, including the $b_h^4$ enlargement and the deterministic read halos, is less than $\tau/8$ by (1) for large $H$. At the requested sites the parent fields, step records and seeds agree. The original coarse fields also agree everywhere off the $\tau/8$ enlargement of $A$. For either branch by itself, its entire trajectory is bounded by $e^{m+q}$ times the true trajectory. The donor is independent of these records.

At grid $H$ put the donor's outgoing links on $C(3a/4)$ and the respective original's links elsewhere in the two new parents. At this point (2) holds even with the transition at the single radius $3a/4$ and with $\tau/8$ in place of $\tau$. For a **true** original and donor taken independently the new parent has density bounded by
$$
           \exp\{C_a b_{H+1}(1+R_*)^4D_H^4\}
$$
relative to $\mu_H$. Indeed for a list of $n$ links at $H$ the actual conditional densities given all the rest and the unconditional densities on that list are between $\exp(\pm C b_{H+1} n)$ against product Haar by conditioning on the input and tags of the last forward step making $U_H$. Compare the independent replacement with that conditional distribution. This bound uses volume and applies to an arbitrary union of these small cubes. It is paid once at the lowest grid of the stage.

## 3. A single refinement

At a window $h\to j$ write $b=b_h,\ d=d_h,\ \lambda=d/D_h$. For the two branches let $V^\alpha$ be the current original parents, $W$ the common donor and $Z^\alpha$ the two new parents. The original and donor window seeds have already been prepared. Use **copies** of them when exchanging. All original and donor trajectories stay available. First take fresh, conditionally independent seed arrays for the two new parents from $p_{Z^0},p_{Z^1}$ given the entire previous construction, including the original and donor trajectories.

We maintain three agreements at level $h$, with loss parameter $s$ starting at zero and increasing by $100\lambda$ after each window.

* Each new parent agrees with the respective original where the distance $t$ to the nearest center is $>3a/4+s$.
* Both agree with the donor where $t\le3a/4-s$.
* The two new parents agree at distance $>\tau/2+s$ from $A$.

Here are the three exchanges. Targets are specified on grid $h$. Rounding by one or two grid ticks is absorbed in the strict margins.

1. **Common seeds for the two new parents.** Use the two fresh arrays to supply the first array's values to the second at
   $$
                t\le a,\qquad \operatorname{dist}(\cdot,A)>
                                        \tau/2+s+10\lambda .
   $$
   Use the exchange of the [local rule](WILSON_LOCAL_EXCHANGE_RULE.md), retaining the first array unmodified and the second after the operation. Use parameter $M=M_h$.
2. **Exterior from the originals.** For each branch supply its original seeds to the new array on $t>3a/4+s+10\lambda$. Use the exterior version of the same rule with parameter $M_1=b^{51}M$. Draw paired indicators using a common family of independent uniforms across the two branches. Use a common admitted integer for the two operations as in §3 of the rule.
3. **Core from the donor.** Supply donor seeds to each new array on $t\le3a/4-s-10\lambda$, now with parameter $M_2=b^{51}M_1$, a fresh common family of uniforms and a common admitted integer for this pair of operations.

All targets have the prescribed $6d$ parent agreements. The regions touched in steps 2 and 3 are disjoint. The deterministic read radius from a site of grid $j$, after projection on $h$, for the new field is $o(d)$, including restoring frames and rounding. Thus the first two agreements hold at the next level with room to spare. To check the third, at $t>9a/10$ use the first agreement and agreement of the originals. At $t\le9a/10$ with distance from $A$ greater than $\tau/2+s+100\lambda$, the new seeds after step 1 agree on a $20d$ neighborhood of the projected site. Original seeds agree there as well. At each of steps 2 and 3 the local rule with the same integer and same uniform choices preserves agreement except for a loss of at most $6d$ of this depth. Indeed the choice for a fixed integer, including construction of indicators and graph, reads within $5d$ after rounding. The additional check of admission affects only retention. There is still enough room for the reconstruction. This proves all three agreements with $s$ increased by $100\lambda$. Condition (1) now gives (2).

## 4. Domination in the presence of common choices

There is a dependence issue in this procedure. A branch's original upper seeds can be correlated with the *other* branch even after the lower fields are known. They cannot just be regarded as fresh at both parents. We give the measure induction explicitly.

For one branch at the start of a window suppress $\alpha$. Keep its original and donor parents $V,W$, new parent $Z$, and the **unused original and donor trajectories** from there up, including this window. The marginal on these data is dominated by a measure of the form
$$
            \Gamma_h(dV\,dW\,dZ)
                    \,p^{\rm future}_V(dx)\,p^{\rm future}_W(dy),
                 \qquad (\Gamma_h)_Z\le e^{M_h}\mu_h .              \tag{4}
$$
Here the future kernels generate the successive independent-in-order true conditional windows. The comparison is on measures, with no assertion about normalized future conditional densities of the retained law. Initially take $e^{m+q}$ times the true independent original-donor parent pair with the deterministic insertion of §2. The marginal estimate follows there. Separately the actual retained original and donor trajectories always remain dominated by their initial marginal bounds, since the only changes to them are discards.

At step 1, conditional on **all** previous data, the new array in either branch after this step has sublaw at most $e^{b^{49}M}p_Z$. This uses the fixed-parent product estimate by integrating out the companion output for the changed branch, and just discarding for the unchanged one. Thus we can multiply the right side of (4) by this kernel bound. It gives actual new parent and seed domination at most $e^{M_1}$ times their true joint law. The loss at step 1 is at most $4e^{-4M}$ by marginal counting.

At step 2, for the single-branch comparison integrate only that branch's fresh indicator uniforms. At fixed arguments they have the stipulated independent distribution. Drop any extra restrictions involving the other branch, and sum over all possible integers admitted by this branch. This dominates its selected output even if the choice depended on the entire companion trajectory. The cost for this sum is already included in property 3 of [the rule](WILSON_LOCAL_EXCHANGE_RULE.md#1-what-is-shared). In the bounding measure the original seed of the current window and the fresh seed at $Z$ now have product kernels at fixed parents. The image estimate therefore gives a factor $e^{b^{49}M_1}$ after marginalizing the exchanged companion. The operation did not use the donor window seed in this majorant. We obtain new parent and seed domination at most
$$
                \exp(M+b^{49}M+b^{49}M_1)\le e^{M_2}
$$
relative to the true law, with the unused donor kernel still available. The discard bound for the two actual operations together is $8e^{-4M_1}$, using their marginal bounds before the operation.

Repeat for step 3 with the unused donor and parameter $M_2$. The loss for the two branches is at most $8e^{-4M_2}$. The estimated new parent and seed log factor over the true joint law is at most $M+b^{49}(M+M_1+M_2)\le b^{200}M$. These projections for the marginal bound integrate out the **altered** companions. To obtain (4) for the next window, use as $\Gamma_j$ the pushforward of the same single-branch majorant through the current window, keeping the **unaltered** original and donor outputs for their next parents. More precisely use the kernel after summing over admitted integers, before discarding the unaltered inputs in either of the last two operations. The estimate just given is for its $Z$-output marginal. All operations defining that majorant use only current parents and current seeds. The higher unused trajectories still have their product kernels from the unaltered outputs. This proves (4) inductively. The two majorants need not form a common joint law.

Summing the losses proves (3) and the discard bound. The distinction between a comparison on one branch and the actual three coupled trajectories permits the procedure to start with fields sharing an arbitrarily complicated exterior.
