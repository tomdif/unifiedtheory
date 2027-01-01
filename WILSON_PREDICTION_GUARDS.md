# A coarse strip separates even the hidden fine fields

27 December 2026 (New York) · Conditional proof for review · [Posterior for the separator](WILSON_GUARD_RECOVERY.md) · [Reconstruction by short loops](WILSON_BLOCKED_LOOP_READINGS.md) · [Application to prediction](WILSON_PREDICTION_LOOPS.md)

## 1. Setting and measurements

Use the actual sampled Wilson family on the original four-cubes. Assume the admissible calendar and patch, noise and posterior estimates of [the strip calculation](WILSON_BLOCKED_LOOP_READINGS.md#1-statement-and-hypotheses), on the segment from the fine level $N$ down to $h<N$, here with the original tuning. In particular [V14](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#2-local-conditional-sampling) is assumed **with tags**, for up to two simultaneous requests. Work in units of the $h$ grid, and put
$$
     r=P D_h,\qquad L_h=1+B+\log D_h,\qquad
        w=\left\lceil C L_h^{80}\log(2r)\right\rceil .
$$
Assume $P\ge1$ sufficiently large and $C$ sufficiently large, with fixed base and scheduling controls. Write $Y=U_h$. Around each of two time planes at grid sites at least $10w$ apart in circle distance take the **closed strip** of radius $w$, all spatial links and all internal time links. Call the union of the two planes $\Sigma$, and the two raw strips $T$. The planes split time into two arcs.

Let $A,B'$ be records in the opposite open arcs respectively, each at distance at least $3w$ from $\Sigma$. They may include the original fine links, the intermediate links and the tags, with the location conventions of [the separator proof](WILSON_GUARD_RECOVERY.md#2-an-exact-separator-before-marginalization). A whole macroscopic region on either side is allowed. Use the mean conditional dependence
$$
         \mathcal E(T)=
            \mathbb E\left\|\mathcal L(A,B'\mid T)
                  -\mathcal L(A\mid T)\mathcal L(B'\mid T)\right\|_{\rm TV}.
$$
For each strip measure the [45 types of short half-traces](WILSON_BLOCKED_LOOP_READINGS.md#1-statement-and-hypotheses), rounded down at $r^{-64}$, including the adjacent time slices within that strip. Add three bits, the **signs** of the half-traces on the three straight spatial periods based at the spatial origin on the central slice. Use any sign at zero. Let $J$ be the resulting two records. Then
$$
         \boxed{\displaystyle
             \mathcal E(T)\le C' r^{-10},\qquad
             \mathcal E(J)\le C' r^{-7}.}                          \tag{1}
$$
The constants and size requirements are uniform in the depth above $h$. The bits retain relative spatial periods between records which an independent center quotient could erase. No bound on correlations propagated by the common record itself is asserted.

## 2. The two-target argument

Use the exact hidden separator $S$ from [the raw proof](WILSON_GUARD_RECOVERY.md#2-an-exact-separator-before-marginalization). It contains all links and tags above $h$ within twice a bound on factor diameters of $\Sigma$. By the calendar the latter is $O((1+\log L_h)^q)$ in $h$ units for a fixed $q$, hence much less than $w$. Indeed at step $i>h$, writing $u_i=D_{i-1}/D_h\ge3^{i-1-h}$, the polylogarithmic radii in $b_i\le C_1(L_h+\log u_i)$ are divided by $u_i$. Their sum obeys the same bound. This also bounds the forward cones from individual $Y$ entries. Given $S,T$ the exact factorization gives $A\perp B'$ even for these hidden records.

Use two lists at every reverse step of [the simultaneous recovery](WILSON_GUARD_RECOVERY.md#3-the-whole-hidden-separator-has-a-nearby-posterior). The first consists of the separator requests there, the second of all hidden requests in $A$ together with their recursive reads. Any $Y$ entries in $A$ are simply kept. At step $i$ take $d_i=\lfloor c_0 w\sqrt{u_i}\rfloor$ for small $c_0$. The added radii in $h$ units sum to less than $w/4$ including the projection and tag halos, and the two requests stay at least $4d_i+10$ apart in that step's coarse units. The final reads for the separator fit in $T$, with room for edge endpoints. The V14 errors sum to at most
$$
       \epsilon=\sum_{i>h} C_2(1+r u_i)^{C_2}
                  e^{-c_2 w u_i^{1/4}/L_h^{80}}\le C_3 r^{-10}
$$
by the same calendar bound as in [the four-strip proof](WILSON_BLOCKED_LOOP_READINGS.md#2-recovering-the-fine-quotient-records). Using the total number of sites at each projection suffices for this estimate. Replacing the highest requested law first keeps the true coarser marginal at each replacement.

Consequently the joint law of $(Y,S,A)$ is within $\epsilon$ of
$$
                          \mathcal L(Y) Q_S(T,dS) Q_A(Y,dA).
$$
The second kernel may use the whole $Y$. Replacing that part by the true joint $(Y,A)$ and marginalizing leaves the law of $(T,S,A)$ within $2\epsilon$ of $\mathcal L(T,A)Q_S(T,dS)$. Replacing $Q_S$ also by the true conditional costs at most another $\epsilon$. Apply the true kernel of $B'$ given $(T,S)$ and discard $S$. Exact conditional independence now proves the first half of (1). The two requests are needed here because $A$ can contain variables not seen on the output grid.

## 3. Conditioning on rounded loops

First compare the probability kernel $K(T)=\mathcal L(A,B'\mid T)$ at two values of the raw strips. The output noises conditional on their predictors have log densities with per-link Lipschitz constants at most $C_4 L_h$. Before conditioning on $T$, use the joint law of all finer variables, their tags and the other outputs. Multiply that law by the product likelihood of the specified strip links and normalize. This defines $K$ at every strip value. For two values of $T$ at per-link angular distance at most $v$, the log ratio before normalization is bounded by $C_4 n L_h v$ with $n$ the number of recorded links, so
$$
                    \|K(T)-K(T')\|_{\rm TV}
                            \le e^{2C_4 n L_h v}-1 .               \tag{2}
$$
Also $K$ is unchanged by separate vertex gauges on the strips. Indeed extend them by the identity, lifting through the embedded anchors at every finer level and using identity on unassigned sites. This acts trivially on the two distant records. The patch and connector covariance in [the strip proof](WILSON_BLOCKED_LOOP_READINGS.md#3-which-symmetries-can-be-erased-on-a-strip) and the Wilson gauge symmetry imply the assertion. It holds for the all-values kernel by the likelihood formula. Independent **center** actions on the strips are not used.

Use $\zeta=r^{-12}$. Outside probability at most $C_5(n+6)(1+L_h)^{3/2}\zeta$, all frames have least singular value at least $\zeta$, and all needed plaquettes and straight periods have absolute scalar at least $\zeta$. This follows from [the exclusive-link and one-coordinate estimates](WILSON_SPATIAL_LOOP_READINGS.md#3-probabilities-and-rounding) and the output mixture density bound. For a straight period condition on all links except one of its $r$ distinct links. The other factors are fixed left and right multipliers.

Use the reconstruction in [§2 there](WILSON_SPATIAL_LOOP_READINGS.md#2-a-deterministic-reconstruction-on-the-quotient). Require the lifted signs to agree also on the three periods in each strip. This is possible because even along a whole period the scalar error with the correct lifts is at most
$$
            r v=O(r^{-15})<\zeta,\qquad
                    v=C_6 r^{-64}\zeta^{-4}=C_6 r^{-16}.
$$
The three added signs kill exactly the residual cohomology ambiguity. The resulting deterministic reconstruction $T_*(J)$ thus differs from $T$ by at most $v$ per link after vertex gauges. Use a fixed default in case of failure. Since $n\le 8r^3(2w+1)$ and $L_h\le C_B\log(2r)$, (2) and the exception estimate give
$$
                  \mathbb E\|K(T)-K(T_*(J))\|_{\rm TV}\le C_7 r^{-7}.
$$
This costs no continuity of a subsequent decision. Averaging conditionally on $J$ and applying the triangle inequality also bounds the mean distance between $K(T)$ and $\mathcal L(A,B'\mid J)$ by twice this quantity. The same applies to each marginal. Using the product inequality and the first half of (1) proves the second half.

The proof also gives, for a single distant reading $G$ bounded by one,
$$
           \mathbb E\,|\mathbb E[G\mid T]-\mathbb E[G\mid J]|
                          \le C_8 r^{-7}.                           \tag{3}
$$
To see this set the other record to a constant. This result concerns posterior means of **distant** readings. A decision made directly on the raw strips need not be predictable from the rounded data.

