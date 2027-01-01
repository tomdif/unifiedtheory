# What two sparse Wilson records can detect about three six-link loops

30 December 2026 (New York) · Proof for review · [Earlier interval](WILSON_SPARSE_SLAB_SIGNS.md) · [Source and line estimates](WILSON_PLAQUETTE_SOURCE_ENTROPY.md) · [Thermal test](WILSON_VARIATIONAL_SIGN_TEST.md#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum) · [Checks](scripts/check_wilson_six_link_labels.py) · [Record](data/wilson_six_link_labels.json) · [Lean](UnifiedTheory/Audit/WilsonSixLinkLabels.lean)

Under the additional fixed-period hypothesis, [the spatial concentration proof](WILSON_LOOP_CONCENTRATION.md) now gives the last line of (2) and a longer range with the stronger pressure input. The equivalence here applies without the fixed-period hypothesis.

## 1. The claim and its scope

Use the ordinary $SU(2)$ Wilson experiment of [the earlier interval §1](WILSON_SPARSE_SLAB_SIGNS.md#1-result-and-assumptions) with $N$ now divisible by 32. Keep $L=N^2$, $m=N/2$, $h=\lceil128\log N\rceil$, $V=(2N)^3(2h+1)$ and $b\asymp\log N$. The spatial periods are all $2N$. Use only the fixed-strength observations, with signs of mean half the selected quaternion coordinate. Denote by $p_j,r_j$ the joint laws through $j$ rounds under time periods $N,L$, and by $v_j$ the product of the two long marginals. Each joint law includes the two uniform designs on the slabs $[0,2h]$ and $[m-2h,m]$.

[Section 8](#8-the-early-loss-without-a-concentration-hypothesis) gives a quantitative formula for the initial loss as the affinity deficit of two explicit Gaussian mixtures. [Section 9](#9-consequences-for-the-proof) uses it to allow positive initial loss in the mass test.

Use the following inputs on the same sequence and coefficient.

* The spectator trace bounds of [the earlier interval](WILSON_SPARSE_SLAB_SIGNS.md#1-result-and-assumptions), including the rough earlier trace.
* The ordinary and diagonal transfer identities, high difference comparison and $H=O(1)$ in [the plaquette source estimate](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#1-the-estimate-and-its-inputs). Require $D_0=O(b)$ there. For example a curvature bound $O(b)$ on a neighborhood of radius $c/b$ on the auxiliary $N^4$ cube suffices. This neighborhood is an additional assumption in this version.
* Alternatively use [the reference-cube version](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size) with the ordinary and diagonal transfer inputs. It suffices to assume the neighborhood estimate on the comparable reference cube and the specified short pressure bound at the center. In that case take $w$ from the reference cube everywhere.

Set
$$
             j=\lfloor V^{7/8}\rfloor,\qquad
             K=V(j/V)^6\asymp V^{1/4}.                              \tag{1}
$$
For each genuine ring define a random vector $Z=(Z_1,Z_2,Z_3)$ by averaging the three loop half-traces below over roots in one ordinary four-dimensional box of side $N/16$ in ticks based at the origin. Use all roots in the box, with the underlying field extended periodically. In the table a negative letter denotes the reverse step, and $a,b',c$ denote three distinct positive lattice directions. Fix one representative and the same conventions on both rings.

| Shape | Six consecutive steps |
|---|---|
| Rectangle | $a,a,b',-a,-a,-b'$ |
| Two squares meeting along an edge, in different planes | $a,b',-a,c,-b',-c$ |
| Cycle with three pairs of opposite edges | $a,b',c,-a,-b',-c$ |

Write $Z^{(N)},Z^{(L)}$ for the respective laws of this vector, using the superscript also for a draw. These random averages are properties of the field. They are not supplied to the observer.

The proposed equivalence is
$$
 \boxed{\begin{aligned}
 &D(r_j\Vert p_j)+D(r_j\Vert v_j)\ \longrightarrow 0\\
 &\quad\Longleftrightarrow\quad
    {\rm TV}(p_j,v_j)\ \longrightarrow 0\\
 &\quad\Longleftrightarrow\quad
   \text{there are deterministic }z_N\in[-1,1]^3
     \text{ with }\sqrt K\,|Z^{(T)}-z_N|\to0
     \text{ in probability for }T=N,L .
 \end{aligned}}                                                     \tag{2}
$$
The significant scale for all three coordinates is $K^{-1/2}\asymp V^{-1/8}$. The center may vary with the mesh but must agree between the two periods. No rate of convergence to the flat value 1 is assumed at this scale.

We first approximate the entire observation experiment by one in which the field enters through just these three numbers. We then show that the genuine experiment can detect variation at the indicated scale. Neither direction assumes that the concentration on the last line holds. [Section 7](#7-a-single-spatial-slice-and-a-quantitative-restriction-on-failure) reduces the concentration question to a single cut of the short ring and bounds the probability outside the largest $J$ groups of values by $O(J^{-3})+o(1)$.

## 2. A list of all possible signals through seven trials

Condition on both designs. Form components of trial positions by incidence of their links at a common vertex, including repeats. Conditional on the field orbit they use independent vertex rotations and private coins. All the labels and good events below are gauge invariant. One may sample the underlying field first and apply fresh independent Haar rotations at all vertices before making the observations. This has the original joint law of the signs, labels and events. In a component with $k$ trials and fixed signs $s$, expand
$$
         2^{-k}\mathbb E_{\rm rotations}
                 \prod_{\ell=1}^k(1+s_\ell U_\ell/2),
$$
where $U_\ell$ is the queried real coordinate after rotation. A subset of occurrences has zero expectation unless it has even degree at each vertex. This follows by multiplying the rotation there by $-1$.

Reduce the selected multiplicities modulo two. Through seven trials the even-degree subset has at most six occurrences, since all these local graphs are bipartite and cannot wind. The remaining odd edges form either an empty set, a square, or a simple six-cycle. Indeed two edge-disjoint cycles require at least eight edges. If the odd set is empty there are at most three distinct selected links and the moment is a tree constant. A six-cycle uses exactly its six links once. The square case can use one extra pair on any link, including on a link of the square. A distinct extra link cannot join two opposite vertices of the square. There is still an edge of the square occurring once. Gauge a spanning forest to identity with this edge as chord. The rotation average is linear in its holonomy and conjugation invariant, hence a multiple of the scalar part. This proves that the moment is linear in the half-trace even when another edge is used three times. For a six-cycle the same argument applies with all edges used once.

There are just three unoriented six-cycle shapes up to signed permutations and translations. A loop in two directions is a $1$ by $2$ rectangle. In three directions each axis occurs twice with opposite signs. Each pair in the cyclic word has separation two or three since adjacent cancellation is impossible. Either all three separations are three, or one is three and the other two are two. For the latter statement color the six slots by parity. Each pair at distance three changes parity and the other pairs do not. The number of parity-changing pairs is odd. Fixing one pair across the diameter leaves only one same-parity pairing of the remaining slots. This gives the last two rows of the table. Both signs of each direction and the starting point are immaterial for classification.

It follows that the **whole sign probability** on any given component of at most seven trials is affine in the half-traces of its constituent squares and six-cycles. A component can have more than one such loop. The number and all coefficients are bounded absolutely. Each probability is at least $4^{-7}$. This statement about the full response is stronger than an assertion about a single sign moment.

## 3. Moving a local line average to a common random center

For each of the finitely many rooted orientations $F$ in the table, choose an absent axis. Use the line average $\bar F_x$ in [the source estimate (8)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop) with step eight and
$$
            R=\lfloor V^{1/4} b^{1/2}\rfloor,\qquad a=b^{1/4}.
$$
Then $R=o(N)$. The line may leave the slab. If $i(F)$ is its shape, on either genuine rectangle the event
$$
     G_0=\left\{\sum_{F,x}|\bar F_x-Z_{i(F)}|^2\le C a V/R\right\}  \tag{3}
$$
has probability tending to one. Include in the sum all roots in the two slabs, with a fixed eight-tick enlargement to allow rebasing. For the product law use separate vectors on the two independent rectangles.

Here is the localization needed because the full mean on a very long ring need not approximate the field in one half of a short period. Tile the neighborhood of the two slabs and the intervening strip by boxes of side $q=N/16$ in ticks. Take all spatial boxes and the bounded number of time boxes meeting the strip, enlarging by one box on either end if needed. Use a connected collection lifted from the cover. Every comparison of one box with a neighboring box fits in a strip of width $N/2$ in each axis for large $N$.

On the $N^4$ cube the mean of a fixed orientation on one such box differs from the full cube mean in squared expectation by $O(H/N)$. Indeed average the line estimate (8) there over the other three coordinates and the at most eight residue classes in the line direction. Each line length in grid units is comparable to $N$ and Jensen applies. Orientation changes have the same cost by (8). Thus the difference of means on neighboring boxes of the same shape exceeds $\sqrt{a/R}$ with probability $O(R/(aN))$. Also the sum of squares over the $O(V)$ designated roots in one box relative to its local representative mean exceeds $C aV/R$ with probability $O(1/a)$ by (8) and Markov. Both events involve only this box and a fixed margin plus $8R=o(N)$, or two neighboring boxes. They transfer separately by [the strip event bound (3)](WILSON_SPARSE_SLAB_SIGNS.md#2-moving-an-average-from-the-cube), first in time and then in space. A union bound over the fixed number of boxes and a bounded chain back to the origin prove (3). This argument compares the two slabs in the same ring even on the long geometry.

We may also require every coordinate of $Z$ to be within any fixed $\epsilon>0$ of one at a cost $o(1)$ in probability. A six-step loop is filled by a bounded number of elementary faces, and its chord from identity is bounded by the sum of their chords with parallel transports. The [face moment estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) gives $\mathbb E(1-W_C)^2=O(b^{-2})$ uniformly, and the same for each averaged coordinate. Write $G$ for the resulting good event.

## 4. Simulating the records with three numbers

The following ideal experiment uses the original random designs independently of the labels.

* Draw the vector $Z$ from the field prior of the ring, quantized to a grid of mesh $1/V$ in $[-1,1]^3$. Use one common draw for both lists under $p_j$ or $r_j$ and two independent long draws under $v_j$.
* Generate the responses independently by component. Keep tree laws unchanged. For a component of at most seven trials insert $w$, the chosen common plaquette mean in [the source estimate](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#1-the-estimate-and-its-inputs), for each square in §2. For each six-cycle insert the label coordinate of its shape. For larger components use the rotated identity configuration.
* If a label is outside a fixed small neighborhood of $(1,1,1)$ use the rotated identity law for that slab instead. Choose the neighborhood to contain the quantized labels on $G$. This is possible since $w\to1$ and there are finitely many patterns. At the flat point every entry is at least $4^{-7}$ for small components, so in the neighborhood every entry is at least $4^{-7}/2$. They sum to one identically by cancellation of all nonconstant sign monomials.

Each of the three ideal record laws is within $o(1)$ in TV of its true counterpart. We give the details because replacing all the loops by unconditioned averages one component at a time would not justify this.

Put $\lambda=j/V$, $K_4=V\lambda^4\asymp V^{1/2}$, $K_6=K$. For $d=4,6$ let $k_d$ count cyclic components with $d$ or $d+1$ trials. By [the connected component estimate (6)](WILSON_SPARSE_SLAB_SIGNS.md#4-averaging-over-a-randomly-placed-square),
$$
       \mathbb E k_d\le C K_d,\qquad
       \mathbb E k_d^2\le C(K_d+K_d^2).
$$
The argument uses two disjoint trees of trial labels for the second factorial moment. The same proof there of the large-component divergence, now starting at eight trials, costs $O(V\lambda^8/b^2)=O(b^{-2})$ before conditioning. Replace these large responses by rotated identity responses independently of everything else and pay $o(1)$ in TV. Condition the remaining prior on $G$, changing TV by $o(1)$. Include the quantized label as a disclosed auxiliary variable for comparison in both experiments. At the end remove this conditioning at cost $o(1)$ in the ideal law as well.

**Reveal the six- and seven-trial components first.** Then reveal the four- and five-trial components. Within a group use trial labels alone for ordering. Tree responses convey no orbit information. Given the previous responses and label let $\nu$ be the posterior obtained from the integrated orbit channels and lifted with independent Haar site rotations. Let $\mu$ be the original prior before conditioning. At a fixed design and after at most $k$ previous informative components, averaging over labels and responses,
$$
           \mathbb E D(\nu\Vert\mu)\le C(\log V+k/b^2).             \tag{4}
$$
The conditioning costs $\log(1/\mu(G))$. The labels cost $O(\log V)$ by their finite cardinality. For the responses, conditional on a label compare to the product of the flat component laws. Each conditional channel entry differs from its flat value by a bounded linear combination of loop prices, so its mean chi-squared cost is $O(b^{-2})$ by the face and loop moments, after averaging over labels. The conditioning on $G$ costs a factor at most two in these moments. This proves (4) even with strongly dependent underlying loops.

Hold fixed every placement except the translation of the component being charged, as in [the random placement proof](WILSON_SPARSE_SLAB_SIGNS.md#4-averaging-over-a-randomly-placed-square). Its bounded diameter excludes $O(V/h)$ placements near the time boundary and the other trials exclude $O(j)$ more. Thus it has at least $cV$ equally likely placements. The label, good event and earlier response probabilities do not depend on its location. Each of its loops visits each possible anchor with probability at most $C/V$. This argument is before averaging over the earlier responses, and does not condition on unobserved signs.

The component divergence to the ideal channel is bounded by a constant times the sum of squared prediction errors of its constituent loops, by §2 and the uniform lower bound on ideal probabilities. Summing just the square terms over the whole list, [the rectangular posterior estimate (7)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#4-two-rectangular-slabs), or its pointwise entropy form before averaging, bounds this charge by
$$
    \frac{C b}{V}\left[(K_4+K_6)(1+\log V)+
                \frac{K_4^2+K_6^2+K_4+K_6}{b^2}\right]=o(1).        \tag{5}
$$
This uses the **full** plaquette bound instead of the earlier transverse loss $R^2$. No label needs to be learned for the squares.

For a length-six loop $F$ the squared error of its posterior mean relative to the label at a uniformly admissible placement is bounded by
$$
       C\left[\frac{R^2}{bV}D(\nu\Vert\mu)
                                  +\frac{a}{R}+V^{-2}\right].
$$
Indeed first subtract its posterior line average using [the line estimate (10)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop). Use (3) and Jensen for the difference of that average from the true label, and the grid size for the final difference. For independent copies the sum of the marginal divergences is at most the full divergence. By the reveal order $k\le k_6$ throughout this part. Its total expected charge is bounded by
$$
    C\left[\frac{R^2}{bV}\left(K_6\log V+
                      \frac{K_6+K_6^2}{b^2}\right)
                 +\frac{a K_6}{R}+\frac{K_6}{V^2}\right]=o(1).      \tag{6}
$$
In particular the quadratic term is $O(b^{-2})$ and the local averaging term is $O(b^{-1/4})$. Using $k_4$ here would spoil this argument. The chain rule, Pinsker and projection away from the labels now prove the TV assertion.

## 5. Sufficiency of concentration

Suppose the last line of (2) holds. Then $z_N\to(1,1,1)$ by the moment bound. In each ideal experiment replace the random labels by $z_N$. The four- and five-trial responses are unchanged off the vanishing fallback event. Conditional on design and labels, the divergence of the remaining small responses to the deterministic ones is at most
$$
            C k_6\sum_{\rm labels}(|Z-z_N|^2+V^{-2}).
$$
The component count divided by $K$ is tight by its first moment. Thus this bound tends to zero in probability. Use Pinsker capped at one before averaging, so no uniform integrability of the rescaled labels is needed. This gives TV convergence of all the record laws to one common product experiment by §4. The [second and fractional likelihood moment estimates (12)–(13)](WILSON_SPARSE_SLAB_SIGNS.md#6-keeping-rare-likelihoods-under-control) hold at every prefix under our rough trace assumption. They convert the two TV comparisons to vanishing divergences. The first line of (2) implies its second by Pinsker and the triangle inequality.

## 6. Necessity from observable sign counts

Suppose $\operatorname{TV}(p_j,v_j)\to0$. Work with the ideal laws by §4. Fix one of the three shapes. In each slab count components consisting of its six edges, queried once each on the **real** coordinate and isolated from the other queries in the slab. For clarity, use a deterministic family of at least $cV$ candidate translates with disjoint incident link neighborhoods, obtained by spacing their anchors a fixed number of ticks apart and keeping the loops interior. The success probability for one candidate is
$$
       (j)_6(4M)^{-6}(1-d/M)^{j-6},\qquad
          M=(2N)^3(8h+3),
$$
where $d$ counts links incident at its vertices, and $(j)_k$ is the falling factorial. For two distinct candidates use $(j)_{12}(4M)^{-12}(1-2d/M)^{j-12}$. The ratio to the product of the two single probabilities tends uniformly to one since $j\to\infty$ and $j=o(V)$. Hence the count has mean at least $c'K$ and variance $o(K^2)$ on either slab. Use the first $n=\lfloor c_0 K\rfloor$ successful candidates in deterministic order with $0<c_0<c'$, returning a fixed output on the vanishing failure event.

For an isolated six-cycle with scalar-coordinate readings, the product sign has conditional mean
$$
                       \alpha W_C,\qquad
                       \alpha=2^{-6}4^{-5}=2^{-16}.
$$
Only the full cycle contributes to this moment. In traversal order the first five rotated links are independent Haar after fixing the initial frame. Integrating each against its real coordinate gives the scalar quaternion $1/4$. The last link closes to the holonomy in that frame. Reversing a link preserves the queried scalar. This is the six-edge version of [the square calculation](WILSON_FIRST_BINARY_LOOPS.md#2-integrating-out-the-vertex-frames). In the ideal experiment these products are independent signs conditional on the label, with mean $\alpha$ times its coordinate $Z_i$ up to quantization. Treat a fallback label as one and denote the resulting coordinate by $X$. Its distance from $Z_i$ times $\sqrt n$ tends to zero in probability.

Let $S_A,S_B$ be the two sums of $n$ product signs. Given label coordinates $X_A,X_B$, the characteristic function at fixed $t$ of $(S_A-S_B)/\sqrt n$ is
$$
 \exp\left(i t\alpha\sqrt n(X_A-X_B)
       -\frac{t^2}{2}\big[2-\alpha^2 X_A^2-\alpha^2 X_B^2\big]\right)
                    +O_t(n^{-1/2}).                               \tag{7}
$$
Indeed the single-sign factor is $\cos(t/\sqrt n)+i\alpha X\sin(t/\sqrt n)$, with a uniform third-order log remainder for $|X|\le1$. Design failures change the unconditional expectation by $o(1)$. Under the short law both labels are the same. Under the product law they are independent long labels. All coordinates tend to 1 in probability, so the real damping factor in (7) may be replaced in expectation by $e^{-t^2(1-\alpha^2)}$, which is positive.

By the assumed TV comparison the expected characteristic functions agree up to $o(1)$. Thus the characteristic functions of $\sqrt n(X_L-X_L')$ tend to one at every real frequency, for independent long labels. The same holds for $\sqrt n(X_N-X_L)$ with independent short and long labels. To see the latter, replace just the first marginal of the product law by the first marginal of the short law. Its distance to the product law is still $o(1)$ by projection. All these comparisons concern observed sums, with no label revealed to the observer.

For a real random variable $Y$ whose characteristic functions approach one along the sequence, averaging their real parts over $[-T,T]$ gives $\mathbb E[1-\sin(TY)/(TY)]\to0$ by dominated convergence, for fixed $T$. At $|Y|\ge\epsilon$ take $T=2/\epsilon$ so the integrand is at least $1/2$. This proves convergence in probability to zero for the two rescaled differences. Undo quantization, use $n\asymp K$ and apply this in each of the three coordinates.

Choose a deterministic center $z_N$ by averaging over the independent long draw of the vector. More precisely the expectation over that draw of
$$
        \sum_{T=N,L}\mathbb E\min(1,\sqrt K\,|Z^{(T)}-z_N|)
$$
tends to zero when the draw is substituted for $z_N$ and the inner samples are independent of it. Some deterministic value in the cube achieves at most twice this average, with the zero case immediate. This proves the last line of (2).

## 7. A single spatial slice and a quantitative restriction on failure

In fact the last line of (2) needs testing only on the **short ring**. For the original box event this already follows by [the strip comparison (3)](WILSON_SPARSE_SLAB_SIGNS.md#2-moving-an-average-from-the-cube) from time $L$ to $N$. We can reduce it further to a function of just one cut.

Orient the three words of the table in the three spatial axes. Let $C_t$ consist of their averages over a spatial cube of side $N/16$ on the single cut at time $t$. Use the same spatial anchors at each time. Then every condition in (2) is equivalent to
$$
      \sqrt K\,|C_0-z_N|\longrightarrow 0
          \quad\text{in probability on the short ring}             \tag{8}
$$
for some deterministic centers. With
$$
     \delta_N=(K/N)^{1/4},\qquad d_N=\delta_N/\sqrt K,
$$
on both rings we have, simultaneously at $t=0,N/4,N/2,3N/4$,
$$
                       |C_t-Z|=o_{\Pr}(d_N).                      \tag{9}
$$
Indeed the **variance** bound in [the line estimate (8)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop) works in any line direction. Only the posterior derivative estimate (10) there requires an absent axis. In the Fourier proof the maximizing axis and the sum over transverse triples are available for every choice of the line. On the cube, average along one spatial coordinate of $C_t$, separating the at most eight residue classes. Jensen over the remaining two coordinates and the orientation part of that bound give squared error $O(1/N)$ relative to the full cube mean of the chosen shape. The same holds for a four-dimensional box average. Use Chebyshev for the difference of the two local averages, since $1/(Nd_N^2)=\sqrt{K/N}\to0$. Transfer just this event and the neighboring box comparisons along a fixed chain as in §3, extending the chain through the fourth cut. This proves (9) without transporting the full cube mean.

Alternatively, for every event $E$ on just the cut, with multiplication projection $P_E$, positivity gives
$$
  \Pr_L(E)=\frac{\operatorname{Tr}(P_E Q^L)}{z(L)}
            \le \frac{z(N)}{z(L)}\Pr_N(E).                         \tag{10}
$$
Here $Q$ is the positive transfer on spatial periods $2N$ in Perron units and $z(t)=\operatorname{Tr}Q^t$. This uses $0\le Q^L\le Q^N$ and no comparisons of independently tuned coefficients. Equations (9)–(10) prove the equivalence with (8).

### How many distinct values can survive

Partition the range of $C_t$ into cubes of width $d_N$ by a shifted regular grid, clipping at the outer boundary. We can choose the same deterministic shift for all four cuts so that under the short law their cells agree with the cell of $Z$ except with probability $o(1)$. Indeed for a uniform shift the separation probability for any pair $X,Y$ is at most $\min(1,\|X-Y\|_1/d_N)$. Average using (9), then choose a shift with at most the average failure probability. Denote the multiplication projection of cell $i$ by $P_i$ and its short probability of occurring at all four cuts by $p_i^*$. With $A=Q^{N/4}$,
$$
 p_i^*=\frac{\operatorname{Tr}[(P_i A P_i)^4]}{z(N)},\qquad
 \sum_i (p_i^*)^{1/4}
     \le \frac{z(N/4)}{z(N)^{1/4}},\qquad \sum_i p_i^*=1-o(1).
                                                                    \tag{11}
$$
The inequality uses the fourth-power sum of nonnegative eigenvalues bounded by the fourth power of their sum. The traces of the individual compressions sum to $\operatorname{Tr} A$. Order the cells by decreasing $p_i^*$. For each integer $J\ge1$,
$$
 \boxed{\displaystyle
     \Pr_N(C_0\ \text{outside the first }J\text{ cells})
          \le \frac{z(N/4)^4}{z(N) J^3}+o(1).}                     \tag{12}
$$
In the tail each fourth root is at most the right side of (11)'s middle inequality divided by $J$. Cube this bound and sum the remaining fourth root. The error is at most the probability of disagreement of the cuts and is uniform in $J$. The same cells work under the long prior by (10) at cost a factor $z(N)/z(L)$. Thus for every tolerance one needs just a bounded number of cells of diameter $o(K^{-1/2})$ on both rings. This does not assert that only one such value occurs.

### A precise obstruction in the transfer operator

If (8) fails, along a subsequence there are **two cells**, each of short probability at least a constant $\epsilon>0$, at distance at least $\epsilon/\sqrt K$ from each other. Otherwise take as center a point of the first cell. Its probability is bounded below using (12) with fixed sufficiently large $J$. If the resulting center fails at a fixed threshold on a subsequence, use (12) again with the tail smaller than half this failure probability. Some cell in that fixed list carries positive probability outside the threshold. The cell diameters are $o(1/\sqrt K)$, giving the assertion after reducing $\epsilon$. Conversely such a split precludes (8).

For these same two cells there exist orthogonal unit vectors $u_i$ supported on them and numbers $\sigma_i\ge c>0$ for which
$$
                       \|Q^{N/2}u_i-\sigma_i u_i\|\to0.            \tag{13}
$$
In fact put $B=Q^{N/2}$. The squared Hilbert–Schmidt norm of $B-\sum_i P_i B P_i$ equals $z(N)$ times the probability that the two opposite cells differ. This tends to zero by (9) and the shift choice. Each chosen compression $P_i B P_i$ has squared Hilbert–Schmidt norm at least $z(N)(\epsilon-o(1))$ from the opposite-cut agreement probability and trace at most $z(N/2)$. Its top eigenvalue is at least the squared norm divided by that trace. Take its unit eigenvector and restore the omitted blocks to prove (13).

Conversely any two separated cells with unit vectors supported there satisfying (13) force both probabilities to stay positive, since $\operatorname{Tr}(P_i B^2)\ge\|Bu_i\|^2$. This pins down the failure of the concentration step to two approximate transfer eigenvectors distinguishable by the specified spatial measurements. The two eigenvalues need not agree or tend to one. This obstruction concerns the cost of the initial observations, not the existence of a mass gap.

## 8. The early loss without a concentration hypothesis

There is a quantitative replacement for the equivalence (2). It keeps a possible nonzero early loss and permits two or more groups of loop values. The required comparison involves just two noisy three-dimensional measurements.

Use the one-cut variables $C_0$ of §7. Write $X$ for such a draw on the short ring, $Y,Y'$ for independent draws on long rings, and define
$$
   (c_1,c_2,c_3)=\frac{(12,48,16)}{4^7},\qquad
   I_i=\frac{c_i}{2^{32}-1},\qquad
   \Sigma=\operatorname{diag}(1/I_1,1/I_2,1/I_3).
$$
Take independent centered normal vectors $G_A,G_B$ with covariance $\Sigma$, independent of the fields. Let $\mathsf P,\mathsf V$ be the laws
$$
 \begin{aligned}
 \mathsf P&=\mathcal L(\sqrt K\, X+G_A,\sqrt K\, X+G_B),\\
 \mathsf V&=\mathcal L(\sqrt K\, Y+G_A,\sqrt K\, Y'+G_B).
 \end{aligned}
$$
These are mesh-dependent mixtures, with no tightness requirement on their centers. With affinity $\mathcal A(P,Q)=\int\sqrt{dP\,dQ}$, the claim is
$$
     \boxed{\displaystyle
       1-\mathcal A(p_j,v_j)=1-\mathcal A(\mathsf P,\mathsf V)+o(1).}   \tag{14}
$$
Equality (14) is conditional on §1, with both experiments compared on the same refining sequence. The constants are for the specified strength $1/2$ and for $K$ in (1). The normal noise is observation noise. There is no normality assumption on the loop averages.

### Counting all the informative readings

By §4 start from the ideal experiment. We can use $C_0$ in place of its quantized label. Indeed by (9) and the mesh size, $\sqrt K$ times the displacement tends to zero in probability. Both labels approach the flat value in probability. Apply the same conditional comparison with the divergence capped via Pinsker as in §5. Instead of the fallback, clip the labels into a small closed cube $[1-\epsilon,1]^3$ on which all the affine probabilities have the lower bound of §4. This changes TV by $o(1)$ since clipping is needed with probability $o(1)$. At the end undo clipping in the normal experiment at the same cost. Use the same cube for every shape and list.

In a six-trial component the presence of a simple six-cycle requires the component to be just that cycle with each edge used once. For a cycle traversal let $a_k$ denote the queried quaternion basis unit, conjugated if the edge is traversed backward. With $\sigma=\operatorname{Re}\prod_{k=1}^6 a_k$, the sign law in the ideal experiment is
$$
                2^{-6}\left(1+\alpha \sigma X_i\prod_k s_k\right).
$$
Here $X_i$ denotes the label in use on that list. As in [the four-link calculation](WILSON_FIRST_BINARY_LOOPS.md#2-integrating-out-the-vertex-frames), integrating the first five independent links contributes $a_k/4$ for each, and averaging the holonomy over conjugation keeps its scalar part. Every nonempty proper subset gives a vanishing product moment. Exactly one of the four choices of the last coordinate gives $|\sigma|=1$ for any first five. In this case $\sigma\prod_k s_k$ is a sign with mean $\alpha X_i$. Given this product, the original signs are uniform over its 32 possible strings. The other coordinate choices carry no label information.

There are $(r_i+o(1))V$ undirected cycles of shape $i$ per slab, $r=(12,48,16)$. To count them, divide the 144, 576 and 192 rooted directed words by twelve. For the rectangles choose the long and short axis in order and a starting corner of the translated box. In three axes choose an unordered triple in four ways. At a given starting point the three axis names can be assigned to the first appearances in $3!$ ways and the signs in $2^3$ ways. There is one matching with three diameter pairs and three with a single diameter pair. This gives $192$ and $576$ respectively. The fraction lost near a time boundary is $O(1/h)$.

For a fixed interior cycle the probability of the informative isolated observation is
$$
                   \tfrac14(j)_6 M^{-6}(1-d/M)^{j-6}.
$$
Let $n_i$ be the count of such successes over cycles of the shape in one list. Consequently $n_i/K\to c_i$ in probability on each list since $M/V\to4$. For the variance, pairs with disjoint incident neighborhoods have joint probability asymptotic to the product, by the ratio in §6. Only $O(V)$ ordered pairs have overlapping neighborhoods and each costs at most the probability for one cycle, totaling $O(K)$. The same estimate allows boundary cycles with fewer incident links. This proves the count claim.

### Removing the seven-trial responses

Keep the designs and the three totals of the informative product signs on each list. Given these totals and each $n_i$, the ordering of the products within each shape is uniform, and we just described how to fill in the original signs. Every other component through six trials has a law free of the labels. Components of size at least eight already use a common identity law. There remain the seven-trial components.

Estimate each label by the corresponding product-sign sample mean divided by $\alpha$, projected onto the fixed cube. On the event $n_i\ge c_i K/2$ for every shape and list, its conditional mean squared error given designs and labels is at most $2/(\alpha^2 c_i K)$. Use this estimate to generate the seven-trial responses by the affine probabilities in §4. The expected divergence for these responses, keeping the labels for comparison, is bounded on this design event by $C\mathbb E k_7/K$, where $k_7$ counts all seven-trial components. Indeed given the labels and designs their true responses are independent of all six-trial outcomes, and the divergence per component is at most a constant times the squared estimation error. The expected count is $O(V(j/V)^7)=o(K)$. Arbitrary output on the complement costs $o(1)$ in TV. The simulation uses just the totals and the designs. Thus the same random procedure reconstructs either ideal record to TV error $o(1)$, without knowing which prior is in force.

### From totals to normal variables and back

For a shape with $n=n_i$ observations, the number of positive products is binomial with parameter $p=(1+\alpha X_i)/2$. Add independent uniform noise on $[-1/2,1/2]$ to that count, obtaining $H$. Return
$$
                     \frac{\sqrt K}{\alpha}\,(2H/n-1).
$$
Rounding after the inverse affine map recovers the count exactly almost surely. Clip to the possible count range in the reverse procedure. Zero counts of observations can be treated arbitrarily on the negligible exceptional designs.

For completeness the jittered binomial is within $o(1)$ in TV of a normal of mean $np$ and variance $np(1-p)$ uniformly for $1/4\le p\le3/4$. Let $k_0=\lfloor np\rfloor$. The ratio of masses at $k+1$ and $k$ is $(n-k)p/((k+1)(1-p))$. For fixed $A$, expand the log of this ratio at $np$ and sum from $k_0$ in either direction. On $|k-np|\le A\sqrt n$ the log mass relative to $k_0$ is
$$
               -\frac{(k-np)^2}{2np(1-p)}+O_A(n^{-1/2}).
$$
The one-step error after the term $-(k-np)/(np(1-p))$ is $O(1/n+(k-np)^2/n^2)$. The central Riemann sum and the tail bound $1/(4A^2)$ from Chebyshev determine the normalizing constant by letting $A$ grow after $n$. The normal density varies by a relative $O_A(n^{-1/2})$ across a central unit interval. Integrating over those intervals and then taking the tail limit proves the TV assertion.

The returned variable thus has normal approximation of mean $\sqrt K\,X_i$ and variance $K(1-\alpha^2 X_i^2)/(n_i\alpha^2)$. Conditional independence holds across shapes and lists. Since $X_i\to1$ and $n_i/K\to c_i$ in probability, the variance can be replaced by $1/I_i$ in mean TV. This uses continuity of the centered normal density in its strictly positive variance, with translation by the common mean harmless. The replacements make the designs independent of the resulting normal observations, so one may discard them or draw them anew in the reverse simulation.

We now have common random transformations in both directions up to $o(1)$ in TV. Affinity can only increase under a common random transformation by Cauchy–Schwarz. Changing one law by TV distance $\epsilon$ changes affinity by at most $\sqrt{2\epsilon}$ by the squared distance between square roots of densities. Applying these facts in both directions proves (14).

### Why keep a nonzero allowance

For a check on the logical scope of the concentration step take a symmetric two-state transfer, dividing by its largest eigenvalue,
$$
            \begin{pmatrix}1 & N^{-3}\\ N^{-3}&1-3/N\end{pmatrix}.
$$
This is an abstract positive example for $N$ sufficiently large. Its second normalized eigenvalue is $1-3/N+O(N^{-5})$ and the first eigenvector makes an angle $O(N^{-2})$ with the first coordinate vector, by the quadratic formula. The excited trace at time $N$ tends to $e^{-3}<0.08698$. Its earlier trace is bounded. Yet at a cut of the $N$ ring the two states have limiting probabilities $1/(1+e^{-3})$ and $e^{-3}/(1+e^{-3})$, respectively. The probability of different states at quarter cuts tends to zero because the off-diagonal entries of every positive integer power are $O(N^{-2})$. Give the two states readings $1-1/b$ and $1-1/b-K^{-1/2}$. They satisfy the elementary second moment bound around one but violate (8). To test the effect in (14), use this reading in the first coordinate of the two normal mixtures, keeping the other two coordinates equal to one. On the $N^2$ ring the second state has probability tending to zero. After subtracting the first state's scaled mean, the short first reading tends in TV to a mixture of normals of means zero and $-1$, both weights positive, whereas the long reading tends to the single normal of mean zero. Hence their limiting affinity is strictly below one. Even a trace small enough for the mass test need not enforce zero loss in this abstract normal experiment. This example makes no assertion about which transfer spectra can occur for Wilson fields.

## 9. Consequences for the proof

The entropy cost through (1) vanishes precisely under the concentration condition in (2). It is also equivalent to vanishing of the early bounded loss $1-\mathcal A(p_j,v_j)$ by the two elementary TV and affinity inequalities. With (2), [the earlier mass test](WILSON_SPARSE_SLAB_SIGNS.md#7-what-remains-in-the-mass-test) can therefore begin charging after $j=\lfloor V^{7/8}\rfloor$ rounds, of order $N^{21/8}(\log N)^{7/8}$. The two forecasts still use the entire earlier prefix. The upper endpoint is of order $N^3(\log N)^2$.

With the added [reference event comparison and pressure inputs](WILSON_LOOP_CONCENTRATION.md#1-result-and-inputs), the concentration in probability follows by testing a threshold between the median and a displaced value. [The hybrid design](WILSON_LOOP_CONCENTRATION.md#consequence-for-the-remaining-estimate) then uses $O(N^3\log N)$ further directed trials per slab. The original uniform design retains its earlier upper endpoint.

A sufficient additional input for concentration is $o(1/K)$ variance of the full $N^4$ cube translation averages for these three shapes. Indeed the box mean in §3 differs from the full mean on the cube in squared expectation $O(1/N)=o(1/K)$. Transfer the exceptional events for the box mean alone by the strip comparisons of §3, taking $z_N$ to be the cube expectations. The one-face moment bound $O(b^{-2})$ by itself is too large for this inference.

**A test allowing positive early loss.** Put $B_{\rm later}=\mathbb E_J[1-\prod_{2j<t\le 2n_*}a_t]$ as in [the fixed-strength test](WILSON_VARIATIONAL_SIGN_TEST.md#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum). Here $J$ denotes the generated history law. The loss on all trials through $n_*$ is bounded by $1-\mathcal A(p_j,v_j)+B_{\rm later}$ by the prefix product identity and $1-xy\le(1-x)+(1-y)$ for $x,y\in[0,1]$. Thus under that test's physical and reconstruction assumptions a sufficient estimate is
$$
          \limsup_{\rm mesh}\left[
              1-\mathcal A(\mathsf P,\mathsf V)+B_{\rm later}
                               \right]\le0.04082.                 \tag{15}
$$
There is no need to assume (8) for this test.

For an upper bound couple $X$ and $(Y,Y')$ in any way that keeps the latter pair independent with their stated laws. Conditioning on this coupling and then discarding it can only increase normal affinity. Completing a square in each normal density gives
$$
 \begin{aligned}
 1-\mathcal A(\mathsf P,\mathsf V)
 &\le\mathbb E\left[1-\exp\left\{-\frac K8\sum_i I_i
                   ((X_i-Y_i)^2+(X_i-Y'_i)^2)\right\}\right]\\
 &\le \frac K4\max_i I_i\,\mathbb E|X-Y|^2
                    \quad\text{for three independent draws}.
 \end{aligned}                                                     \tag{16}
$$
Only the first line is used for a general coupling. In particular (15) follows from the **open** pair of inequalities
$$
        \limsup_{\rm mesh} K\mathbb E|X-Y|^2\le10^{11},\qquad
        \limsup_{\rm mesh} B_{\rm later}\le0.02375 .                \tag{17}
$$
Here $X,Y$ are independent and the norm is Euclidean on the three coordinates. Indeed $10^{11}\max_i I_i/4<0.017054$ and $0.017054+0.02375<0.04082$. The figures in (17) are one sufficient allocation. Their validity for the Wilson sequence remains open. Under (15) and the earlier transfer, uniformity and reconstruction assumptions the [conditional implication](WILSON_PAIRED_SLAB_INFORMATION.md#6-the-conditional-mass-implication) gives selected mass at least $0.01645/P$. The new calculation does not verify (15), the inputs for the refining Wilson family, or continuum existence.

## 10. Verification

The [finite replay](scripts/check_wilson_six_link_labels.py) enumerates all 912 rooted directed simple six-cycles from a fixed vertex of the four-dimensional grid. The three rows of the table contribute 144, 576 and 192. For each of four holonomies the coefficient calculation sums over $8^6$ independent choices of signed quaternion units at the six vertices. Each vertex enters only quadratically, so the discrete moments here are the Haar moments. This verifies the product coefficient in §6 for those examples. The replay also checks 21 candidate-count examples with $M=4V$, 240 conditional characteristic functions and, for four-state transfers, 444 compression and 264 tail comparisons. For each of the three representative words exactly 1,024 of the 4,096 coordinate tuples are informative. The replay checks the resulting precisions and loss allowance, 15 binomial affinity comparisons and 12 two-state examples. These model checks do not establish the limiting estimates.

The [Lean audit](scripts/CheckWilsonSixLinkLabels.lean) contains 26 named deductions. The combined replay checks 168 across ten files, including the 18 for [the source estimate](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#7-verification). The Wilson measure comparisons, asymptotic probability arguments, transfer hypotheses and continuum limits are outside these formal checks.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_six_link_labels.py | diff -u data/wilson_six_link_labels.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_six_link_labels.py --lean
~~~
