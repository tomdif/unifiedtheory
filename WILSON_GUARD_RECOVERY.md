# Recovering a separator through the entire sampled Wilson history

27 December 2026 (New York) · Proof for review under the stated history inputs · [V14 with tags](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#2-local-conditional-sampling) · [Forward kernels](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md#2-how-the-four-observations-can-be-sampled) · [Information consequence](WILSON_GUARD_INFORMATION.md)

## 1. The conclusion

A band of the intermediate field screens the two sides in **mean conditional total variation**, even if each side has macroscopic volume. The band may also be the boundary of a general set. Here is a version that keeps the dependence on the boundary area. The use of an observed region for separation is related to [C574–576 for a different observation channel](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/orbit_separator.md). We work directly with the full sampling calendar in [T1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#1-the-calendar-and-the-limits).

Fix the output level $h$ and use **grid units at $h$**. Let $Y=U_h$ on the $r^4$ cube, $r=PD_h$ integral. The input at $N\ge h$ is the ordinary periodic Wilson law, at whatever coefficient gives the following hypotheses. Work at finite mesh. Assume the forward patch, tag and calendar bounds of the links above and the one-target posterior comparison V14, with tags, for each actual step above $h$. Use the large-size admissibility conditions there, uniformly in $N$. Constants may depend on $h$ and the fixed calendar data. No bound on a logarithm of the integrated effective action is imposed.

Locate variables by starting sites, on the continuous flat torus of side $r$, with maximum distance. Let a closed set $\Sigma$ separate the torus into open parts, which can be grouped into two sides. For example in time use **two** parallel sections of the circle. Put
$$
                 b_\Sigma=\#\{x\text{ on the }h\text{ grid}:
                                      d(x,\Sigma)\le2\}.
$$
Let $w\ge C_h$. Take $W$ to be the $Y$ variables in the closed $w$-neighborhood of $\Sigma$, possibly enlarged by **any** prescribed list of further $Y$ variables. Let $A,B$ be arbitrary sublists of the remaining $Y$ variables on opposite sides. Empty or disconnected lists are allowed. With TV the supremum of event differences, the claim is
$$
 \boxed{\quad
     \mathbb E\left\|\mathcal L(A,B\mid W)-
                 \mathcal L(A\mid W)\mathcal L(B\mid W)\right\|_{\rm TV}
                  \ \le\ C_h b_\Sigma e^{-c_h w} .\quad}           \tag{1}
$$
The expectation is over the true $W$. There is no factor exponential in the volume of either side. For $m$ parallel sections one can take $b_\Sigma\le 6m r^3$. The estimate applies when parts of the torus outside the observed band are left **unmeasured**, including in a marginal on widely spaced bands. It makes no assertion for a specified value of the conditioning data.

## 2. An exact separator before marginalization

Keep the finer variables in the whole hierarchy. At step $i>h$ write $Z_i$ for the pair of the finer links $U_i$ and the tags used to produce $U_{i-1}$, placing the tags at the corresponding coarse anchors. The joint density factors into fine Wilson plaquette factors and the site-tag, predictor-tag and output-noise factors. Each shared tag is included only once. In particular every normalization that depends on the input is included in its corresponding **local** conditional factor. This uses the generative rule in the forward-kernel link. No independent copy of a shared frame is used.

All factor diameters in the above metric have a common upper bound $a_h<\infty$. Indeed put $u_i=D_{i-1}/D_h$. Forward patch radii in these units are at most a constant times $(J_i+5)/u_i$, where $J_i$ is bounded by the calendar, for example by a fixed power of $1+\log b_i$. We have $u_i\ge3^{i-1-h}$ and $b_i\le C_h(1+\log u_i)$ as in V17. The plaquette diameter is bounded as well. Increase $a_h$ to cover rounding and take $a_h\ge2$.

Let $S$ consist of every $Z_i$ variable within $2a_h$ of $\Sigma$, over **all** $i>h$. Also retain $Y$ there as part of $W$. No remaining factor meets both open sides outside the retained variables. Indeed a shortest path between opposite sides meets $\Sigma$. Thus after conditioning on $S,W$ every factor involving unconditioned variables lies on just one side. Product reference measures and disintegration of the density give
$$
                              A\ \perp\ B\mid(S,W).                \tag{2}
$$
The proof allows zero tag weights on some fields. The conditional normalizers are positive almost surely. Conditioning on additional $Y$ entries in $W$ only fixes variables of this separated factorization. At $N=h$ the same assertion with $S$ empty is just the local plaquette property.

## 3. The whole hidden separator has a nearby posterior

For the kernel in this assertion, $W_0$ denotes just the specified $w$-neighborhood in $Y$. There is a probability kernel $Q$ such that
$$
          \left\|\mathcal L(Y,S)-\mathcal L(Y)Q(W_0,dS)
                     \right\|_{\rm TV}\le C_h b_\Sigma e^{-c_h w}.
                                                                    \tag{3}
$$
The left side is the mean posterior TV discrepancy since the two measures have the same $Y$ marginal. All the spaces are standard Borel. It suffices to consider $w\le r/2$, since otherwise $W_0$ is everything.

Here are details of the simultaneous recovery through the levels. Take
$$
                  d_i=\lfloor\delta w\sqrt{u_i}\rfloor
$$
for a sufficiently small numerical $\delta>0$, increasing $C_h$ so these radii are at least one. At level $N$ request all the variables of the separator there. Descending through $i=N,\ldots,h+1$, at step $i$ apply V14 to a **single** request consisting of that level's separator data together with all finer-stage reads required in $U_i$. Include the coarser read set in the next request. The neighborhoods in V14 add radius at most $(d_i+C)/u_i$ in level-$h$ units, with the constant accounting for projection, layers and endpoints. Even if a fixed polylogarithmic halo in $b_i$ is added for tags its total summed radius is $O_h(1)$. Since $\sum_{i>h}u_i^{-1/2}\le(1-3^{-1/2})^{-1}$, the radius of the final request is at most
$$
           2a_h+O_h(1)+\delta w/(1-3^{-1/2})\le w .
$$

The projection count at step $i$ is at most $C b_\Sigma(1+w)^4 u_i^4$. Indeed the $h$-grid sites in the definition of $b_\Sigma$ cover $\Sigma$ by unit balls, and it suffices to count points on the $(i-1)$ grid within the enlarged balls. The V14 error is bounded by
$$
 C_h b_\Sigma(1+w)^8(1+u_i)^8
                        \exp[-c_h w u_i^{1/4}],
$$
using $b_i^{80}\le C_h u_i^{1/4}$. After absorption of the polynomial factors this sums to the right side of (3), with adjusted constants independent of $N$.

To justify adding the errors, the reverse chain samples $Z_i$ given $U_{i-1}$. Its conditional law given all earlier, coarser records uses only $U_{i-1}$ by forward generation. First replace the finest requested law, then step down. At each replacement the true $U_{i-1}$ marginal is still present and all finer replacements are probability kernels on the requested variables, hence contract TV. Retaining each level's portion of $S$ is part of this operation. The final simulation from $W_0$ samples the successive requested lists going up, retaining those portions. This proves (3). Separate approximations of the marginal of each level of $S$ would not by themselves prove it.

## 4. Conditional data processing

Write $\epsilon$ for the right side of (3). Marginalize the comparison first to $(A,W,S)$ and then to $(W,S)$. Lift the latter back using the true kernel of $A$ given $W$ independently of $S$. The comparison measures on both occasions are the same law $\mathcal L(A,W)Q(W_0,dS)$. By the triangle inequality,
$$
  \|\mathcal L(A,W,S)-\mathcal L(A,W)\mathcal L(dS\mid W)\|_{\rm TV}
                           \le2\epsilon .
$$
Now apply the kernel of $B$ given $(S,W)$ and discard $S$. By (2) the first measure maps to the true joint law. The second maps to the conditionally independent law with both correct marginals. This proves (1), absorbing a factor two.

The two steps use different structures. Local **forward** factors give exact separation on a hidden record. The **inverse** estimate says how little extra information distant $Y$ entries give about that record once the observed band is present. Correlations *carried by* the observed band may still be large. Their suppression is an additional issue for the mass gap.
