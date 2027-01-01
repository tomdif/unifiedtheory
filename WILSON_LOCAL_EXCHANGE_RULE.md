# An exchange with a decision determined near each site

27 December 2026 (New York) · Conditional argument for review · [Basic splice](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md) · [Local changes](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md) · [Use on paired fields](WILSON_COUPLED_REFINEMENT.md)

## 1. What is shared

Use the hypotheses and exact representation of [the local window](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md#4-local-windows-without-a-total-side-bound), with [the tails](WILSON_WINDOW_TAILS.md) retained. In one window $h<j$ write $b=b_h$, $D_j/D_h\le b^K$. Let $d=\lceil b^D\rceil$ for a sufficiently large fixed $D=D(K,C_*)$, $D\ge110$. Require room for the stated neighborhoods, in particular side $>100 d$ and $\ge b^{300}$. Write $p_V$ for the exact normalized seed law at lower field $V$, with all frames included.

Let $I$ be a target set of lower sites, with $V,W$ agreeing on $I[6d]$. Either $I$ or its complement must lie in a cube of radius $R_0$ on the lower grid with
$$
                          \log(2+R_0)\le C_* b .
$$
Thus the transition where the swap decision can vary, enlarged by $10d$, has at most $e^{C b}$ sites. The outside case will use the fact that all mismatches of $V,W$ are confined to this bounded part of the grid or its interior.

Take arrays $x,y$ and the paired small-factor indicators of [the exchange](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/window_exchange.md#1-two-different-kinds-of-balls), using their respective parameters. We describe a family of partial swaps labelled by $r\in[d,2d]\cap\mathbb Z$ with the following properties.

1. The swap includes $I$ and is contained in $I[3d]$. For fixed $r$ the decision at any site is determined by the parents, seeds and indicators within $5d$ of it. The indicators can themselves be drawn with common uniforms at identical local data.
2. For $M\ge1$, with a loss of mass at most $4e^{-4M}$, the pair admits such choices with few cuts, as quantified below. The loss estimate assumes only that **each** parent and its own seed array have marginal sublaw bounded by $e^M$ times their actual joint law, and that indicators are freshly drawn from the paired rule. A common value of $r$ can be chosen for two different pairs at a loss of at most $8e^{-4M}$. No independence of the two pairs is needed.
3. At fixed parents, on the admitted choices the image of the augmented **product** $p_V\otimes p_W$ is bounded by $e^{b^{49}M}$ times that same augmented product. This bound holds even summing the images for all admitted $r$. It can therefore be used for selections depending on other randomness, with the input domination checked separately. Property 2 alone would not give it for an arbitrary dependent pair.

## 2. A local graph

Use the union marks of (P44), the paired presence indicators of (P46), and the actual union list $\mathcal D$ of dirty top cells with its ten-cell halo from [§1 of the window estimate](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/window_exchange.md#1-two-different-kinds-of-balls). The last set is determined by local tests. Use the following balls on the lower grid.

* Use a ball of radius $\lceil b^{10}\rceil$ for every mark and every presence, as before.
* For **every cell in $\mathcal D$** use a ball of radius $\lceil b^{78}\rceil$ about its projected representative. Include distinct labels even at coincident centers.

Join all sites of every ball. Isolated sites count as singleton components. This graph requires no decision based on the ordering or clustering of the gas. In the density argument still use the grouping of [the restoration calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/graded.md#3-restoring-the-large-groups-last). A group of size $s\le b^2$ uses a read ball of radius $\lceil b^{75}s\rceil$ at a specified member. This lies inside that member's graph ball. Groups with $s>b^2$ will be charged separately.

Use $L$ for the total number of cells in the latter groups whose read ball can meet the bounded modification region, enlarged to cover the transition zone and, in the exterior case, the whole bounded complement. Use $J$ for the number of graph balls in all components of diameter at least $d$ with a ball meeting this enlarged region. Then
$$
                     \Pr(L>5M)+\Pr(J>5M)\le4e^{-4M}.                \tag{1}
$$
For $L$ this is (S5) with [the local center count](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md#4-local-windows-without-a-total-side-bound). For $J$ the proof of (S6) becomes simpler. By (S4), prescribed distinct labels of the three kinds cost jointly at most
$$
       e^M(6b^{-5000})^{n_{\rm pres}}
          \exp[-m^{1/90}(n_{\rm marks}+n_{\rm cells})],
       \qquad m=\exp((\log\log b)^2).
$$
For any position there are at most $b^{C_K}$ possible cell labels. After summing the alternatives at that position the activity is $\le b^{-4900}$ for large $b$. Each counted component has at least $d/(4 b^{78})$ balls. Root it at a ball in the indicated region and list a plane spanning tree. Shapes cost at most $4^n$ and each next center at most $C b^{312}$ possibilities. The first costs at most $e^{C b}$. Thus the sum of counts with an extra weight $e^n$ per component is $o(1)$. In bounding $\mathbb E e^J$, apply the joint label estimate first to all components in a list with disjoint labels, paying $e^M$ once. Dropping restrictions for the remaining positive count gives the geometric sum $\le 2e^M$. Markov gives (1).

## 3. Local decisions at a given radius

Swap a component of diameter $<d$ in full exactly when it meets $I$. On the larger components swap sites of distance at most $r$ from $I$. This rule includes $I$ and moves no site outside $I[3d]$. To decide at one site, explore its component until it is exhausted or reaches distance $d$ from that site. In the first case compute the diameter, in the second the component is large. The balls are much smaller than $d$ and whether each exists is a local test within $o(d)$ of its center. Thus $5d$ suffices for all decisions. The short-factor terms used for indicator probabilities have the same property. Use the same geometrically fixed order and reference seeds when telescoping (P46) on different inputs.

A ball is cut if its sites get both decisions. Only balls counted by $J$ can be cut. Averaging the decision over the $d+1$ radii gives, on $J\le5M$,
$$
                  \operatorname{mean}_r N_{\rm cut}(r)
                         \le C_0 b^{78} M/d .
$$
Indeed the distance to $I$ is 1-Lipschitz. Admit choices with $L,J\le5M$ and $N_{\rm cut}(r)\le 2 C_0 b^{78}M/d$. For two pairs passing the first two bounds, minimize the **sum** of their two cut counts, with deterministic ties. The common radius is admitted in each. A local decision here means local given this common integer. The integer selection itself can be global.

## 4. Density of the retained image

For each admitted choice retain the paired indicators, swap the indicated seed coordinates and leave the parents fixed. The bound on the log of the input density divided by the output density against product seed reference and counting measure on indicators is
$$
                        b^{C_K} N_{\rm cut}+C b^{46} L + 1 .       \tag{2}
$$
We give the details of the modifications to [the proof of (S8)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md#3-one-protected-region-through-one-window).

* The union marks are unchanged. Parameters agree wherever the local reads are moved, with slack for every base read touching a moved site. A local exceptional interaction or a failure test that can matter on either arrangement is covered by a mark ball, by (P44)–(P46). If the ball is uncut, the paired term is unchanged. Present indicators likewise cost only on cut balls and absent weights are constants. The total log cost so far, as well as the number of cells in the symmetric difference of the top dirty lists, is bounded by $b^{C_K}N_{\rm cut}$, by (P50) and its halo count.
* Compute the gas with the **old** permitted list and order on both arrangements, using the repaired background for the actual field in each evaluation. The extra switches needed for full restoration cost $b^{C_K}N_{\rm cut}$ by (T7)–(T8). Each group's initial insertions have magnitude at most $b^{46}s$ per array. For $s\le b^2$ a change requires a cut of its designated cell ball. Different groups designate different cells, so this costs at most $4 b^{48}N_{\rm cut}$. For larger groups charge $4 b^{46}L$ in total. A long read ball missing the bounded region has a uniform decision and, if exchanged, identical parent data on the whole read. Its paired contribution cancels.
* For a bounded $I$, tails cancel on reads missing all moved sites. For a bounded $I^c$ they cancel on reads missing the bounded region containing the **unmoved** sites and all parent discrepancies. This last statement holds because the two arrays exchange there in agreeing parameters. Use the local terms before dropping constants depending on the parents, or simply cancel such constants in the ratio. In particular the compact-normalization tails have joint spatial reads in the seeds and parents by [the principal-block construction](WILSON_WINDOW_TAILS.md#3-telescoping-local-normalizers). At radius $u$ the number of relevant anchors costs at most $e^{C b}(1+u)^4$, including descendant multiplicities. The weighted tails in (3) there and the dyadic gas increments $e^{-u}$ at $u\ge b_j^{60}$ in (P22), with the old prescription, cost less than one altogether. This explains why an exchange of the entire distant exterior has no cost growing in the extra volume.

To count inverse images record $r$ and the symmetric difference of the dirty lists. All potentially changed labels belong to a fixed set of at most $e^{C b}$ candidates in the transition region and its descendants. With $u=2 C_0 b^{78}M/d$, the number of list records is at most $\exp(C b\,b^{C_K}u)$, increasing the exponent $C_K$ if necessary. If the length bound is below one the list is empty. These records recover the original graph and the swap from the output since marks and indicator decisions were retained. On each record the map is injective and preserves the reference onto its image, by splitting further according to the actual set of coordinates exchanged. The extra integer costs $\log(d+1)$ in the log count, even summing over all admitted choices.

All polynomial exponents on cut counts are chosen before fixing $D$. Increasing $D$ absorbs their contributions into $M$ and one has $\log(d+1)\le b M$ at large $b$. Together with (2) and $L\le5M$ this bounds the retained image by the stated factor $e^{b^{49}M}$. The argument is for subprobabilities throughout. No normalizing cost on the surviving set is omitted.
