# Conditioning a Wilson field on independent binary measurements

30 December 2026 (New York) · Proof for review · [Removing the observations](WILSON_NOISY_BANDS.md) · [Lean](UnifiedTheory/Audit/WilsonNoisyBands.lean) · [Checks](scripts/check_wilson_noisy_bands.py)

## 1. A bound at every bare coefficient

Use the ordinary isotropic periodic Wilson integral for $SU(2)$ on a four-cube of integer side $r\ge4$, at any $b\ge0$. The plaquette weight is $\exp(b\,\operatorname{Re}U_p)$, with real part the half-trace. Put all four real coordinates of each positive link into one vector $Y$ of length $d=16r^4$. One trial chooses $a$ uniformly from these $d$ entries and returns the index and one sign $S$ with
$$
           \Pr(S=\pm1\mid a,Y)=\frac{1\pm Y_a/2}{2}.
$$
Trials are independent given the **same** field, with replacement. Call the first $j$ answers including indices $L_j$. Take
$$
                M\ge 2^{22}(1+b)d .
$$
The constant is conservative. For disjoint lists $A,C$ of links let $D$ be the least circular maximum distance between their starting vertices. Then
$$
 \boxed{\displaystyle
  \mathbb E\,{\rm TV}\left(\mathcal L(Y_A,Y_C\mid L_M),\
              \mathcal L(Y_A\mid L_M)\otimes\mathcal L(Y_C\mid L_M)\right)
                      \le \frac43 |A|\,2^{-D}.}                    \tag{1}
$$
Here TV is the supremum of event differences. The second list may contain the entire complement of a neighborhood. This also holds with any further common prescribed *list* of true links revealed, with the values averaged in the actual joint experiment. No representation of a blocked action is needed in (1). All sign likelihoods are strictly positive.

Section 5 gives the counterpart at fixed physical resolution, under extra assumptions on the exact sampled density. There the number of trials per coordinate can be fixed independently of both physical side and mesh depth. The [variance argument](WILSON_NOISY_BANDS.md) uses the whole interval of trial counts before $M$. Equation (1) alone does not control the original unobserved law.

## 2. Joint control of large errors

For a coordinate let its estimate be twice its average recorded sign, with zero used for an empty average. Collect these four estimates at a link into $\widehat Y_e$. Let $0<\delta\le1$. Given $Y$ and the index counts $n_a$, the sign errors at distinct coordinates are independent. The probability of coordinate error above $\delta/4$ is at most $2e^{-n_a\delta^2/128}$ by the bounded sign estimate. Indeed for a sign the second derivative of its log moment generating function is a tilted variance at most one. Center, integrate twice and optimize the exponential bound at sign deviation $\delta/8$. The bound covers zero counts.

Prescribe $k$ distinct links. For an error in Euclidean norm above $\delta/2$ at each, choose a witnessing coordinate at each link. The sum of the counts at those coordinates is binomial with parameters $M,k/d$. Hence
$$
 \begin{aligned}
 \Pr(\text{all }k\text{ errors exceed }\delta/2)
   &\le 8^k\left(1-\frac{k}{d}(1-e^{-\delta^2/128})\right)^M\\
   &\le\left[8\exp\left(-\frac{M\delta^2}{256d}\right)\right]^k .
 \end{aligned}                                                      \tag{2}
$$
Use $1-e^{-x}\ge x/2$ for $0\le x\le1$. This uses only the observation law.

Draw $Y,Y'$ conditionally independently given the common data, including any extra revealed links. Call $e$ bad when $|Y_e-Y'_e|>\delta$. Assign each prescribed bad link to a copy whose error about the common estimate exceeds $\delta/2$. Both single-copy marginals have the original joint distribution with the data. Cauchy–Schwarz on the two assigned events and a union over assignments give
$$
  \Pr(\text{all }k\text{ bad})\le p^k,\qquad
     p=2\sqrt8\,\exp\left(-\frac{M\delta^2}{512d}\right).
                                                                    \tag{3}
$$
For the bare proof put $\delta^2=1/(512(1+b))$. Then $p\le2\sqrt8 e^{-16}<10^{-6}$. The bound is averaged over the data. In particular no independence of bad links in the two copies has been used.

## 3. The two-copy cancellation

Here is a useful rule for any positive density expressed by real interaction logs $F$ on sets of links. For a fixed pair define
$$
   H_F=F(Y)+F(Y'),\qquad h_F=\min_\pi H_F(\pi(Y,Y')) .
$$
The minimum is over all choices of which links in its support to exchange between the copies. It is invariant under **any** such exchange. Split the pair weight, giving an indicator two unnormalized weights
$$
               e^{h_F},\qquad e^{H_F}-e^{h_F}.
$$
Independently given the pair, take the second choice with probability $1-\exp(h_F-H_F)\le H_F-h_F$. Join all links in the support whenever the second choice is taken. On a component swap, an absent factor has invariant weight. A present factor is either unchanged or exchanged whole, preserving the sum of the two logs. One-link factors, including all sign likelihoods, need no indicator. For a countable sum of bounded terms with summable norms one may use the same rule. The expected number present is finite and the absent product converges absolutely in its logarithm.

For a Wilson face with no bad links, write each oriented unit quaternion from the two copies as $u_i\pm v_i$ with $|u_i|\le1$, $|v_i|\le\delta/2$. Reversed orientations use quaternion conjugation, which is real linear. In the sum of the two ordered products every term with an odd number of $v_i$ cancels. The constant term is invariant. There are six terms with two differences and one with four. Between any two exchange choices the pair log thus has oscillation at most
$$
        4b\big[6(\delta/2)^2+(\delta/2)^4\big]
                       \le7b\delta^2\le 7/512.                    \tag{4}
$$
In particular there is no cost of order $b\delta$. This calculation does not expand around a flat field.

At each bad link put in its whole star, consisting of that link and every link sharing a plaquette with it. Join them all. Every face touching a bad link is already covered. Use the indicator proof for the other faces. The bad set is invariant under all link exchanges. A star has at most $19$ links and contains any fixed link for at most $19$ choices of its center. Its diameter by starting sites is at most two. From each link one can pass through any of six faces to one of three other links.

If a component reaches a specified distance, use a shortest list of intersecting stars and present clean faces to get there, with no repeated member. For a prescribed list of $l$ stars and $j$ clean faces its probability is at most $p^l(7/512)^j$. First use the conditional indicator probabilities on the event that the listed faces are clean, then (3) on the stars. Summing over choices of a set containing the current link and of a different terminal link costs at most
$$
                 19\cdot18\,p+6\cdot3\,(7/512)<1/4
$$
per step. Use all walks for this upper sum after bounding the simple lists. A connection from a given link to distance at least $D$ takes at least $\lceil D/2\rceil$ steps, so its probability is at most $(4/3)2^{-D}$.

## 4. From the graph to the conditional law

Compare $(L_M,Y_A,Y_C)$ with $(L_M,Y'_A,Y_C)$, incorporating any further common reveals in the first coordinate. Their TV distance is the left side of (1) since they have the same first marginal. If no component meets both $A$ and $C$, exchange every component meeting $A$. Otherwise take the identity. This preserves the graph and the success event. For fixed common data it is a measure-preserving involution for the augmented pair law. Indeed partition by the invariant graph, indicator choices and chosen set. On each piece it permutes two copies of the product reference, and the argument in §3 preserves the joint density on that piece. Pinned entries agree and no conditional normalizer changes. The involution couples the comparisons exactly on success. A union bound over $A$ proves (1).

For any $k$ lists mutually at distance at least $D$, with total size $n$, the mean TV from the product of the $k$ separate posterior marginals is at most
$$
                            \frac43 n\, 2^{-D}.                    \tag{5}
$$
Split off each list against the remaining union in turn. Multiply the next comparison by the already separated probability kernels and add the errors. In particular the bound works when the lists are full spatial bands.

## 5. The exact sampled marginal at a fixed level

Use the [sampled history](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#1-the-calendar-and-the-limits) with the upper restriction on physical side removed, as in [the volume proof](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md). Take a fixed $h\ge1$ and write
$$
       Y=U_h,\quad r=P D_h,\quad b=b_h,\quad
       m=\exp((\log\log b)^2),\quad d=16r^4.
$$
Assume the actual density representation at $h$, the stated uniform bounds on its contributions, the [joint plaquette estimate T2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#2-a-joint-bound-for-large-plaquette-chords), [T7 and T8](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/repair.md#2-single-cluster-lower-bounds) and the [positive gas comparison V1–V8](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/gas.md). Take the divisibility and sufficiently large base and period required there, in particular $P D_{h-1}\ge b^{14}$. The proof uses these inputs on the marginal itself. It makes no change of variables in a conditional density at a changed observation and no assumption on the conditioning values.

There is a fixed $q$ depending only on the calendar bounds such that, for
$$
       M\ge T_b d,\qquad T_b=b(1+\log b)^q ,
$$
the left side of (1) is at most
$$
                       C\,|A|\,e^{-c D/b^{80}} .                   \tag{6}
$$
The same replacement applies to (5) with $n$ in place of $|A|$. In particular these constants may be fixed while the mesh depth goes to infinity at fixed $h$. Only a sufficiently large fixed $T_b$ is needed for the application.

### Protecting the large interactions under every possible exchange

Let $\mathcal L_b$ denote varying fixed powers of $1+\log b$ times constants. Use
$$
      \delta=b^{-1/2}(1+\log b)^{-Q}
$$
with $Q$ chosen below. Choose $q>2Q+2$ afterwards. By (3) the cost $p$ for prescribed bad links decays faster than every power of $b^{-1}$. Group the four outgoing links at a site for exchange. Mark sites incident on a bad link or on a plaquette whose chord can exceed $b^{-1/2}m^{3/4}$ for **some** choice of links from the two arrays. This is a finite local test. It is invariant even if individual links are exchanged. A marked plaquette has either a bad link on it or a chord in the first array above $b^{-1/2}m^{1/20}$. Indeed swapping any of its good links changes the product in chord norm by at most $\delta$ per link and $m^{1/20}+4\sqrt b\,\delta<m^{3/4}$ eventually.

Use the cells of side comparable to $b^{10}$ from [the gas construction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/gas.md#1-local-switches-and-repaired-backgrounds). Let $\mathcal D_*$ contain all cells within ten cells of the marks. All possible sets of dirty owners from any exchanged array are contained in $\mathcal D_*$, since off the marked plaquettes (T6) holds for every splicing. For any $s$ distinct prescribed cells,
$$
          \Pr(\text{all in }\mathcal D_*)\le p_b^s,\qquad
                            p_b\le e^{-c(\log b)^2}.               \tag{7}
$$
To see this take a fixed fraction of the cells mutually separated by at least 30 cells. Choose witnessing sites, incident links or faces and event types at cost at most $C b^{40}$ per cell. For at least half the chosen cells use the same type of bound, either (3) on distinct bad links or T2 on distinct sites in one actual sample. Ignore the other type. The exponents in (3) and T2 dominate $\log^2 b$ by the choices above. This proves (7) after the union bound. No joint estimate conditional on the bits has been used.

With $\mathcal D_*$ use the initial and dyadic exceptional balls of [the crossing argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/animals.md#1-witness-events), now on the $h$ grid itself. Thus the radius in sites is $\lceil C_*(R+1)b^{10}\rceil$, with $R_b=\lceil b^{60}\rceil$ the first scale. Join all sites of each ball. Initial balls are used at cells of $\mathcal D_*$. At dyadic $R\ge R_b$ use the witness V8 with $\mathcal D_*$. These choices are invariant. The bound (7) still gives the prescribed disjoint-ball costs $p_b$ and $\exp(-R/b^{50})$ used in V10. In fact the count of possible witness lists with $s$ marked cells there is $\exp(C s\log b)$, absorbed in (7), and each such dyadic witness needs $s\ge R/b^{50}$.

Use the [clipped log gas decomposition](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/gas.md#4-a-form-suitable-for-exchange). Every initial gas term and every remainder from clipping is either zero under all exchanges or has its full support inside the corresponding exceptional ball. The clipped dyadic terms are ordinary bounded logs of norms at most $e^{-R}$. This argument is on the positive gas, with no sampling of signed labels.

### Bounding the ordinary interactions

Here is the needed short-range estimate in detail. In the nongas log, assign to small bounded interactions all regular activities, the masked cubic, quartic and two-slot terms, and the part of the squared rows involving any walk longer than a sufficiently large fixed power of $1+\log b$. In the square use the actual pairs of walks and the original kept tests. By the path and support bounds in [T8](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/repair.md#2-single-cluster-lower-bounds) and [the density estimates](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md#1-density-at-the-final-coarse-scale), the sum of their sup norms per anchor, with weight $\exp(r_\alpha/\mathcal L_b)$ on a containing ball of radius $r_\alpha$, is at most $b^{-1/4}$ eventually. Indeed the masked terms use chords at most $m/\sqrt b$ on each nonzero leg and total bounds $\mathcal L_b b^{-1/2}m^C$. The regular budget is $b^{-11/10}$ with its paid support exponential. The long row tail costs $\mathcal L_b b$ times an exponential in the negative cutoff divided by $\mathcal L_b$, even on arbitrary inputs. Use half of each available exponential for the radius. These are the same global tail estimates used in [the exact comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#1-an-exact-local-comparison-of-the-two-copy-weights).

The remaining direct and truncated quadratic terms have radii and number per anchor at most $\mathcal L_b$, grouping the truncated square as one term per row. Include the full plaquette and kept-test neighborhoods. If a support meets a mark, its containing interaction is inside an initial exceptional ball. Otherwise on **every** splicing the clip uses the quadratic branch and the rows are kept, since all their tested chords obey (T6). For evaluating the pair oscillation use their ordinary smooth formulas on the real unit balls of the links. These formulas are polynomial after replacing inverses of unit quaternions by conjugates, which are linear. Products have factors of norm at most one, and differentiation of a product of length $l$ twice in a direction of maximum link norm one costs at most $l(l-1)$. The weighted row sums, cutoff, number of channels and coefficients therefore give a bound $b\mathcal L_b$ on the second directional derivative of each such smooth extension.

At the common midpoint of the two local arrays expand in opposite directions. The constant cancels between exchange choices and the first-order terms cancel between the copies. The oscillation of the pair log is thus at most $b\mathcal L_b\delta^2$. The extension is used only to compare the endpoint values. No derivative of a flag or discontinuous test is needed. Take $Q$ so large that the sum of these bounds for balls containing a fixed site, multiplied by ball size and by $\exp(2r_\alpha/b^{80})$, is at most $1/16$. This is possible because all remaining powers are polylogarithmic and independent of $Q$.

Use the indicator of §3 on these unmarked interactions, on the small bounded terms and on the clipped dyadic terms. For the latter two families use four times the sup norm as the pair oscillation bound. The sum with the same size and exponential weights is $o(1)$ for those families. For the first of them, counting centers and terminal sites costs at most a fixed power of the radius, absorbed by the paid exponential with a polylogarithmic factor. For the dyadic family sum $C(1+r(R))^8\exp(2r(R)/b^{80}-R)$. Thus the total ordinary step cost is at most $1/4$. The ordinary indicators are independent given the pair, with zero probability assigned to a skipped short interaction already covered by a marked ball. This choice depends on the invariant mark set alone.

The [V11–V12 walk count](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/animals.md#2-a-graph-that-can-include-bounded-interactions) now applies. The exceptional balls enlarged to triple radius cost at most $1/4$ in total per step. At the first scale $C(1+r(R_b))^8 e^{6r(R_b)/b^{80}}p_b=o(1)$ by (7), and the other scales have the same summable bound as there. Their disjoint subfamily enters only the count. The actual exchange uses the full invariant graph. This bounds the probability of connection to distance $D$ by $2e^{-D/b^{80}}$ for sufficiently large parameters. Apply §4, enlarging the constant for coincident starting sites, to get (6). Thus observations of the actual sampled links suffice without assuming posterior mixing under every prescribed field.

## 6. What this does and does not bound

The measured index and sign counts per coordinate are sufficient for this posterior, since the likelihood is the product of the corresponding powers of $1\pm Y_a/2$. There is no need for a continuum of output values or growing angular precision at fixed $h$. Counts at a particular coordinate are random and can be large. The entire count vector, with $2d$ entries summing to $M$, takes at most $\binom{M+2d-1}{2d-1}\le 2^{M+2d}$ values. With $M=\lceil T_b d\rceil$ the number of bits per lattice site for the entire record is bounded at fixed $b$.

Even when the residual covariance given the record is tiny, the two conditional means can be correlated through that record. The next [variance and transfer comparison](WILSON_NOISY_BANDS.md) treats that contribution separately. The bare proof here is finite and analytic. The fixed-level argument additionally depends on the stated history estimates and on having them for the same coefficients as the ordinary cubes being tested.
