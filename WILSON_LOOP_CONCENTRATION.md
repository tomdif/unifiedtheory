# Concentration of spatial Wilson loop averages from a fixed reference period

30 December 2026 (New York) · Proof for review · [Fixed-period events](WILSON_CUT_PARTITIONS.md#5-an-event-cannot-split-off-at-a-fixed-period) · [Six-link averages](WILSON_SIX_LINK_LABELS.md) · [One-step test](WILSON_ONE_STEP_SIGN_RECORD.md) · [Longer interval by boundary information](WILSON_BOUNDARY_RECORD_GAIN.md) · [Growing support](WILSON_LAYER_CONCENTRATION.md) · [Checks](scripts/check_wilson_loop_concentration.py) · [Record](data/wilson_loop_concentration.json) · [Lean](UnifiedTheory/Audit/WilsonLoopConcentration.lean)

## 1. Result and inputs

The concentration condition from [the six-link experiment (2)](WILSON_SIX_LINK_LABELS.md#1-the-claim-and-its-scope) follows under an additional fixed-volume input already used elsewhere in the project. This is a conditional implication. It does not verify the underlying history or pressure estimates.

Use the ordinary periodic four-dimensional $SU(2)$ Wilson integral, $32\mid N$, $b\asymp\log N$, and the very same bare $b$ on every box. Take an actual reference cube of even side $n_0$ with $N\le n_0\le C_{\rm ref} N$. The reference index is held fixed through the mesh limit. In the physical application the tested side $N$ is a fixed physical length up to rounding, with $n_0/N$ allowed to depend on the reference index. Use the following assumptions.

1. The ordinary and diagonal transfer identities and the high difference argument in [the source estimate §5](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop), with the [marked moment comparison](WILSON_MARKED_RECTANGLES.md#3-transporting-a-moment-across-a-shift).
2. At $b$ alone, the [short pressure input of §6](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size) on a cube of side comparable to $N$ and at most $N/4$. In particular $H=O(1)$ and the ordinary traces in Perron units are bounded when all four side lengths are in $[N/4,2C_{\rm ref}N+2N]$. Constants may depend on $C_{\rm ref}$.
3. On the **actual reference cube** a one-cut event whose probability stays bounded away from zero and one cannot have vanishing probability of disagreement at opposite times. Require this also along subsequences. This is precisely [the fixed-period conclusion (6)](WILSON_CUT_PARTITIONS.md#5-an-event-cannot-split-off-at-a-fixed-period) with its sampling and P53 hypotheses. Alternatively the [opposite-slab comparison S1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md#1-the-construction) under its own history and calendar inputs suffices. Indeed apply S1 to disagreement. Its independent probability is $2p(1-p)$ if the event has probability $p$. Keep the error parameter fixed while taking the mesh limit, then let it grow. A lower bound on the first excited energy on the reference cube alone does not supply this input.

Let $C_t$ be a spatial average at time $t$ of an oriented six-link loop half-trace over all roots in a spatial box of side $q=N/16$. Use any of the three spatial orientations fixed in [the one-slice test](WILSON_SIX_LINK_LABELS.md#7-a-single-spatial-slice-and-a-quantitative-restriction-on-failure). For each such choice there is a common deterministic center $c_N$, for instance its median on the reference cube, with
$$
 \boxed{\displaystyle
                C_0-c_N=O_{\Pr}\big(1/(bN)\big).}                  \tag{1}
$$
Equation (1) means tightness of $bN(C_0-c_N)$ along refinement. It holds on the reference cube, the auxiliary $N^4$ cube and both rectangles of spatial sides $2N$ and time periods $N,N^2$. There is no second moment conclusion at this scale and no assertion about tuning a new coefficient on the smaller cube.

For the stronger range of sign observations in §5 use one more input.

4. The arbitrary-source estimate [§§1–4 and 6](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size) with $D_0=O(1)$. A sufficient scalar hypothesis is bounded curvature of normalized log pressure on a fixed real neighborhood of $b$ on the reference cube, as in [the leading susceptibility calculation](WILSON_VACUUM_LEADING.md#1-result) with its stated inputs. The size of this neighborhood can depend on the reference index.

Under 1–4, the cost through **every**
$$
          j=o(V^{7/8}b^{1/4}),\qquad
          V=(2N)^3(2\lceil128\log N\rceil+1)                      \tag{2}
$$
tends to zero for the original uniform slabs. For two single steps replace $V$ by $S=(2N)^3$. Cost means either $D(r_j\Vert p_j)+D(r_j\Vert v_j)$ or $1-\mathcal A(p_j,v_j)$ as in the [two-list test](WILSON_VARIATIONAL_SIGN_TEST.md#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum). The shorter result through $\lfloor V^{7/8}\rfloor$ already follows with $D_0=O(b)$ from (1) and the earlier equivalence.

## 2. A spatial average moves little in time

Work first on the auxiliary $N^4$ cube. Put $B=8$, $n=N/B$. Let $F_x$ be the spatial loop at root $x$ and take a coset of the grid of spacing $B$. Use the Fourier normalization $n^{-2}$ in four dimensions. For nonzero grid momentum $p$,
$$
       \mathbb E|\widehat F(p)|^2
          \le\frac{C H}{b^2\max_i|\sin(p_i/2)|^2}.                 \tag{3}
$$
The [line and orientation estimate (8)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop) holds with $H/b^2$ in place of $H$ as well.

Here is why the marked bound extends to the longer loop. Subtract the flat value one from $F$ throughout the two-mark comparison. On every torus used there a short fixed loop can be filled by a bounded number of unit plaquettes. For instance adjacent swaps of distinct coordinate letters transform it to a backtracking word. The chord triangle inequality, invariance of chord under parallel transports and $|1-U|^2=2(1-\operatorname{Re} U)$ bound $1-F$ by a fixed constant times the sum of those face prices. The same bound in absolute value holds for each reflection parity of $F-1$, with the reflected filling added. The [transported face second moments (4)](WILSON_MARKED_RECTANGLES.md#3-transporting-a-moment-across-a-shift) on every relaxed torus, divided by the ordinary cube partition, are $O(H/b^2)$ since $b\asymp\log N$. Thus each squared mark costs $O(H/b^2)$. A mixed product costs this much by Cauchy–Schwarz, including a reflected mark in a diagonal clock.

In the spectral high difference proof, keep the two marks in the trace after Cauchy–Schwarz on matrix entries. The two positive traces with shifted free gaps are each integrals with a mark and its reflected copy on the relaxed torus. Use the preceding moment estimate there, as in [the marked proof §4](WILSON_MARKED_RECTANGLES.md#4-the-two-places-moments-enter). For small separations use the same moment estimate directly. The axial comparison, Fourier sums, differences of grid means and odd row bounds are homogeneous in that cost. In the row contact terms use Jensen on the average of the centered marks. This gives (3) and the claimed improvement of the line and orientation estimates. There is no estimate for the constant Fourier coefficient in (3).

For $l=N/4$, a multiple of $B$, we claim
$$
              \mathbb E_{N^4}|C_l-C_0|^2\le C/(b^2 N^2).           \tag{4}
$$
Split the spatial average over its at most $B^3$ spatial residue classes. Each contains $\asymp n^3$ roots for large $N$. In one class write $w$ for the probability weights on these spatial grid points, and $W(p')=\sum_y w(y)e^{i p'\cdot y}$. Then $\sum_{p'}|W(p')|^2=n^3\sum_y w(y)^2=O(1)$. The two cuts of this class belong to the **same four-dimensional grid coset**. The time difference cancels every zero axial frequency. By translation invariance the Fourier second moments are diagonal, so the second moment of this class difference is at most
$$
    \frac{4CH}{b^2 n^4}\sum_{p'}|W(p')|^2
                         \sum_{k=1}^{n-1}\frac1{\sin^2(\pi k/n)}
                   \le\frac{C'}{b^2 n^2}.
$$
The last sum is $O(n^2)$ by comparison with $\sum k^{-2}$ up to half the period. Jensen over the classes proves (4). This direct difference saves a power of $N$ compared with bounding each cut by a separate line estimate.

## 3. From increments to concentration

For any of the local events below, comparing two boxes at the same coefficient costs a fixed prefactor and a fixed positive power of the event probability. More precisely, for a strip of width $d$ the [two-sided length comparison (12)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size) gives
$$
        \Pr_t(E)\le
         \frac{\sqrt{z_c(s)z_c(2t-s)}}{z_c(t)}\Pr_s(E)^{1/2}
              \quad (2d\le s<2t,\ 2t-s\ge2).                       \tag{5}
$$
The spectator sides are fixed during each change. For events on the two boxes of spatial roots at times $0,l$, including the loop links, $d\le N/2$ in every direction. Move between $N^4$, the reference cube and the short rectangle one direction at a time in steps of ratio at most $3/2$, with integer intermediates. There are boundedly many steps, and $2t-s\ge N/2$ throughout. To bound the probability on the long ring, apply (5) last with $s=N,t=N^2$ in time, using decreasing $z_c$ and $z_c\ge1$. In particular (4) and Chebyshev give, for some $\kappa>0$ independent of the mesh at fixed reference index,
$$
          \Pr_{\rm ref}\{bN|C_0-C_l|>x\}\le Cx^{-2\kappa},
                              \qquad x\ge1.                         \tag{6}
$$
Neither $C$ nor $\kappa$ has to be uniform over the later volume limit.

Here is the only argument about the constant mode. On the reference cube let $A$ be a one-cut event, $P_A$ its multiplication projection, $p$ its probability, and $Q$ the transfer on this cube in Perron units. At integer lag $t$ write
$$
     d_t(A)=\Pr_{\rm ref}\{\mathbf1_A(X_0)\ne\mathbf1_A(X_t)\}
       =2\left(p-
       \frac{\operatorname{Tr}(P_A Q^t P_A Q^{n_0-t})}{z(n_0)}\right).
$$
The trace is convex in integer $t$. In an eigenbasis it is a sum of $|(P_A)_{ij}|^2\lambda_i^t\lambda_j^{n_0-t}$. Each term has nonnegative second difference, including terms supported at one endpoint when an eigenvalue vanishes. Take $Q^0=I$ on the whole space. Thus $d_t$ is concave with $d_0=0$ and
$$
              d_{n_0/2}(A)\le\frac{n_0}{2l}d_l(A)
                                \le 2C_{\rm ref}d_l(A).             \tag{7}
$$

Choose $c_N$ a median of $C_0$ on this cube. If (1) fails, on a subsequence there are $M=M_N\to\infty$ and $\eta>0$ for which, up to changing sign, $\Pr_{\rm ref}(bN(C_0-c_N)>M)\ge\eta$. For $0<u<M$ take
$$
                   A_u=\{bN(C_0-c_N)>u\}.
$$
Every such test has probability in $[\eta,1/2]$, even if the median is an atom. For each pair of cuts, the length of thresholds giving different answers is at most their scaled absolute difference capped at $M$. Integrating first in the threshold gives
$$
      M^{-1}\int_0^M d_l(A_u)\,du
        \le\mathbb E_{\rm ref}\min(1,bN|C_0-C_l|/M)
        \le M^{-1/2}+C M^{-\kappa}.                                \tag{8}
$$
Use (6) at $x=\sqrt M$. Choose one deterministic threshold at each mesh with disagreement at most the bound in (8). By (7) its opposite-cut disagreement vanishes, contradicting hypothesis 3. This proves (1) on the reference cube. Apply (5) to the **single-cut tail event** with these same deterministic centers to obtain tightness on the other boxes. This step needs no sampling theorem on a newly tuned auxiliary cube.

The proof also works if the assumed event comparison is available only for threshold tests on these spatial averages. It is essential that it apply to mesh-dependent thresholds on the actual reference sequence.

## 4. Replacing the three random centers

Write $z_N$ for the vector of the three medians, one per shape. Let $C^{(d)}$ average the three spatial representatives over roots on one spatial cut in a box of side $d$. Let $Z^{(d)}$ average the representatives of [the three shapes](WILSON_SIX_LINK_LABELS.md#1-the-claim-and-its-scope) over all roots in a four-dimensional box of side $d$, in any fixed orientations. For every deterministic choice of location and $1\le d\le q$, on each of the boxes in §1,
$$
          C^{(d)}-z_N=O_{\Pr}(1/(bd)),\qquad
          Z^{(d)}-z_N=O_{\Pr}(1/(bd)).                             \tag{9}
$$
This is tightness along arbitrary such choices, without taking a supremum over locations inside the probability. In particular at $d=q$ both rates are $O_{\Pr}(1/(bN))$.

First take $d=q$ and the spatial representatives on $N^4$. Group times in the four-dimensional box by residue modulo $B$. In each group subtract $C_t$ at the first time $t$ of that group. The estimate (4) holds for **any** lag divisible by $B$ with the same constant, since only the bound two for the Fourier multiplier difference was used. Jensen therefore gives an $L^2$ error $O(1/(bN))$ for the group average. The at most $B$ subtracted variables each satisfy (1) by translation. This proves the assertion for $Z^{(q)}$ without integrating a tail estimate for $C_t-c_N$. Symmetry of the cube gives the same law for each single shape after any signed permutation, cyclic rebasing or reversal, up to a translation of its box of roots. A finite union suffices for the vector.

Here is the extension to smaller boxes. Work on $N^4$ and compare $d$ to $q$ at a common origin with the same orientation. Rounding a side $d\ge B$ down to a multiple of $B$ changes the probability weights in $\ell^1$ by $O(1/d)$. Subtract one from each loop and use its $L^2$ norm $O(1/b)$ after subtraction. This bounds the rounding error in $L^2$ by $O(1/(bd))$. The cases $d<B$ follow directly by this moment bound and $z_N-(1,1,1)=O(1/b)$, since a median differs from one by at most twice the expected absolute difference on the reference cube.

For rounded sides the two averages assign the same total weight to each participating grid coset. In one coset set $D_*=\lfloor d/B\rfloor$ and let $W$ be the difference of the Fourier multipliers of the two uniform boxes in grid units. In dimension $k=3,4$ it vanishes at the origin, is bounded by two, and satisfies $\sum |W|^2\le 4n^k/D_*^k$ by Parseval. In dimension three the roots all have the same time, so $W$ is independent of the time frequency.

* In four dimensions use the maximum distance $j$ of frequency indices from zero modulo $n$. A shell of radius $j\ge1$ has at most $Cj^3$ points and the bound (3) is at most $Cn^2/(b^2j^2)$. In the sum normalized by $n^{-4}$ the shells through $n/D_*$ cost $O(1/(b^2D_*^2))$ by $|W|\le2$. On larger shells use the bound $CD_*^2/b^2$ and Parseval to get the same result.
* In three dimensions let $j\ge1$ be the maximum spatial radius. Summing (3) first over time frequencies costs at most $Cn^2/(b^2j)$ by $\sum_{l=0}^{n/2}\max(j,l)^{-2}\le C/j$. The spatial shell has at most $Cj^2$ points. Through $n/D_*$ the same normalized sum again costs $O(1/(b^2D_*^2))$. Above that radius use $Cn D_*/b^2$ times the spatial Parseval sum and $n^{-4}$.

Translation invariance diagonalizes the second moments in each coset. Jensen over cosets and the rounding estimate prove the desired comparison in $L^2$. Combining with the $q$ result and applying (5) to the local tail events proves (9). The cube argument also shows that the full translation mean on $N^4$ is within $O_{\Pr}(1/(bN))$ of the same center, by tiling with $16^4$ boxes. The earlier condition $\sqrt K\,|Z^{(q)}-z_N|\to0$ follows for $K\asymp V^{1/4}$.

For the larger range (2) take
$$
        R=\lfloor V^{1/4} b^{-1/4}\rfloor,\qquad a=b^{1/8}.
$$
Here and below substitute $S$ for $V$ throughout when using just a single step in each list. For each rooted orientation $F$ of a six-cycle take a line of length $R$ at spacing eight in an absent direction and denote its average by $\bar F_x$. Write $i(F)$ for the shape. With probability tending to one under each prior,
$$
      G=\left\{\sum_{F,x}|\bar F_x-z_{N,i(F)}|^2
                         \le C aV/(R b^2)\right\}                 \tag{10}
$$
holds over the $O(V)$ designated roots in the two slabs, allowing a fixed enlargement. For the product prior take the appropriate slab in each independent copy. All the lines are taken in the ambient Wilson lattice.

To verify (10), cover the designated roots by a bounded number of boxes of side $q$. For each box and orientation compare the line to the local four-dimensional box mean of that same orientation. On the cube the squared error has expectation $O((1/R+1/N)/b^2)$ by §2, averaging the improved line estimate over lines in the box for the second term. Thus in each box the sum relative to its own mean exceeds $C aV/(R b^2)$ with probability $O(1/a)$. Transfer each event by (5), which is possible since $8R=o(N)$. By (9) each local mean is within $\sqrt{a/(R b^2)}$ of its deterministic center with probability tending to one. A finite union bound and the squared triangle inequality prove (10). This argument uses the full translation mean only on the auxiliary cube.

## 5. A larger interval of vanishing cost

Compare each observation law to one common product experiment. Use the original designs and generate responses independently by connected component of the sampled graph. For acyclic graphs keep the exact orbit law. For cyclic components of size at most seven, use the [affine response formula](WILSON_SIX_LINK_LABELS.md#2-a-list-of-all-possible-signals-through-seven-trials) with the common reference plaquette mean $w$ and the three **deterministic** centers $z_N$. For larger cyclic components use the independently rotated identity law. The two list graphs are disjoint. The small-component probabilities are eventually at least $4^{-7}/2$ because $w$ and all $z_{N,i}$ tend to one. There is no additional message to reveal.

Write $\lambda=j/V$, $K_d=V\lambda^d$. By (2),
$$
     K_4=o(V^{1/2}b),\qquad K_6=o(V^{1/4}b^{3/2}),\qquad
     K_8=o(b^2).
$$
Use the [spanning-tree and placement bounds](WILSON_SPARSE_SLAB_SIGNS.md#4-averaging-over-a-randomly-placed-square) as in [the simulation proof](WILSON_SIX_LINK_LABELS.md#4-simulating-the-records-with-three-numbers). The cyclic component counts $k_d$ of sizes $d,d+1$ for $d=4,6$ have first moment $O(K_d)$ and second moment $O(K_d+K_d^2)$. The divergence charge to replace all components of size at least eight by the flat responses is $O(K_8/b^2)=o(1)$ before conditioning. Make this replacement, then condition the field on (10). These operations cost $o(1)$ in total variation. In the one-step version use [spatial placements only](WILSON_ONE_STEP_SIGN_RECORD.md#keeping-the-larger-sparse-prefix-on-a-single-step), and the same estimates with $S$ in place of $V$.

Reveal six- and seven-trial cyclic components first. Throughout, integrate the independent Haar site rotations to obtain the component response laws before updating the posterior. Lift the orbit posterior by fresh Haar rotations to a law $\nu$ on fields. Both conditioning and the loop tests are gauge invariant. At fixed design the expected posterior divergence from the original prior $\mu$, after $k$ informative components, is at most
$$
                        C(1+k/b^2).
$$
Indeed conditioning costs $\log(1/\mu(G))=o(1)$. For the remaining information compare to independent rotated identity responses. Each conditional response differs by bounded linear combinations of loop prices with second moments $O(b^{-2})$, still valid after conditioning by division by $\mu(G)$. This is the argument of [the earlier estimate (4)](WILSON_SIX_LINK_LABELS.md#4-simulating-the-records-with-three-numbers) with the random label omitted.

Given placements of other components, the next component has at least $cV$ admissible translations. A specified loop anchor therefore has probability at most $C/V$. The conditioning event, earlier responses and order within each group are independent of the current translation once the other placements, component pattern and trial labels are fixed. By the lower probability bound, divergence of the next response to its ideal law is bounded by a constant times the sum of squared loop prediction errors.

* For squares use the posterior version of [the arbitrary-source estimate (7)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#4-two-rectangular-slabs), with $D_0=O(1)$. Summing over all components and averaging over designs bounds this charge by
$$
       \frac{C}{V}\left[K_4+K_6+
                       \frac{K_4+K_4^2+K_6+K_6^2}{b^2}\right]=o(1). \tag{11}
$$
* For six-cycles subtract the line prediction first. By [the entropy estimate (10)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop), the sum over anchors of the squared prediction differences is at most $CR^2 D(\nu\Vert\mu)/b$ for posterior $\nu$. For the remaining differences use (10) above and Jensen. For the two independent copies the sum of marginal divergences is bounded by the full divergence. There are at most $k_6$ preceding informative responses in this group. Thus the total charge here is at most
$$
       C\left[\frac{R^2}{bV}\left(K_6+\frac{K_6+K_6^2}{b^2}\right)
                        +\frac{aK_6}{R b^2}\right]=o(1).           \tag{12}
$$
Indeed the term quadratic in $K_6$ is $O(b^{-1/2})$, the local averaging term is $O(b^{-1/8})$, and the linear entropy terms tend to zero by the power of $V$. The $b^{-2}$ in (10) is useful here.

The chain rule and Pinsker give convergence in TV to the same product experiment under all three priors. The [uniform likelihood moments (12)–(13)](WILSON_SPARSE_SLAB_SIGNS.md#6-keeping-rare-likelihoods-under-control) convert this to convergence of the two divergences. They apply to the one-step measurements too by ignoring the rest of the slabs. Also $1-\mathcal A(p_j,v_j)\le {\rm TV}(p_j,v_j)$. This proves (2).

### Consequence for the remaining estimate

The range in (2) is $j=o(N^{21/8}(\log N)^{9/8})$ for uniform slabs and $o(N^{21/8}(\log N)^{1/4})$ for single steps. In the [hybrid design](WILSON_ONE_STEP_SIGN_RECORD.md#the-original-uniform-slabs), for instance, take the first
$$
                 j=\left\lfloor
                 V^{7/8}b^{1/4}/\log(2+b)\right\rfloor
$$
rounds uniformly on the thick slabs. Append $n$ directed rounds from [the one-step calculation (1)](WILSON_ONE_STEP_SIGN_RECORD.md#1-the-shorter-experiment). Keep the first $j$ rounds in the prediction histories. The first $j$ rounds cost $o(1)$, and the additional **affinity deficit** of any further extension after $j+n$ is $o(1)$ by [the terminal estimate (12)](WILSON_ONE_STEP_SIGN_RECORD.md#5-what-can-be-removed-at-the-upper-endpoint). Using [the joint sector bounds](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test), an outstanding sufficient estimate for the charged interval is
$$
            \limsup_{\rm mesh}
             \mathbb E_J\left[1-\prod_{2j<t\le2(j+n)}a_t\right]
                                \le0.04540 .                       \tag{13}
$$
For clarity, in each round alternate the two lists. At trial $t$ draw the prescribed next index. For sign $\sigma$ let $p_t(\sigma)$ be the short forecast given all earlier observations and this index. Let $v_t(\sigma)$ use only this list and the same index on a long ring. Set $a_t=\sum_{\sigma=\pm1}\sqrt{p_t(\sigma)v_t(\sigma)}$ and draw the sign with probabilities $\sqrt{p_t(\sigma)v_t(\sigma)}/a_t$. This defines $J$ as in [the prefix identity](WILSON_ONE_STEP_SIGN_RECORD.md#6-the-remaining-loss-on-the-shorter-interval). The smaller quantity with the initial product retained would suffice as well. Under the common-coefficient and selection inputs there this allowance gives a selected mass of at least $.02726/P$. The slightly stricter allowance $.04532$ gives $.08376/P$. Hypotheses 1–4 allow mesh limits with a fixed reference index. They do not give (13), the required uniform physical estimates, or continuum existence.

## 6. Verification

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_loop_concentration.py | diff -u data/wilson_loop_concentration.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_loop_concentration.py --lean
```

The script checks 25 Fourier and grid examples and 22 comparisons of box averages in three and four dimensions with ball arithmetic, 504 rational kernel, period and event combinations with 4,032 lag comparisons, 4,356 threshold examples and 27 substitutions into the charge estimates. The Lean run checks 205 named finite deductions in twelve files including fifteen here. These checks cover finite identities. The transfer, pressure, fixed-period and limiting arguments require separate mathematical review.
