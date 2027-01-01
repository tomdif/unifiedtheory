# A power gain for sparse Wilson records from the information at a box boundary

30 December 2026 (New York) · Conditional proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Grouping squares](WILSON_SQUARE_OVERLAP.md) · [Two-copy bound](WILSON_SPARSE_RECORD_COMPARISON.md) · [Larger initial interval](WILSON_DYADIC_RECORDS.md) · [Checks](scripts/check_wilson_boundary_record_gain.py) · [Record](data/wilson_boundary_record_gain.json) · [Lean](UnifiedTheory/Audit/WilsonBoundaryRecordGain.lean)

## 1. Statement

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson integral, including all electric sectors. Follow [the sparse experiment §1](WILSON_SPARSE_RECORD_COMPARISON.md#1-statement-and-hypotheses) at one bare coefficient $b\asymp\log N$, with $128\mid N$. The spatial periods are $2N$ and the short and long time periods are $N,N^2$. At $j$ rounds each list contains $j$ independent uniform link-coordinate designs with replacement and their private signs, of conditional mean half the selected coordinate. The two lists use the two separated slabs of width $2\lceil128\log N\rceil$, or a [single step](WILSON_ONE_STEP_SIGN_RECORD.md#1-the-shorter-experiment) at each end. Set $V=(2N)^3(2\lceil128\log N\rceil+1)$ or $V=(2N)^3$ respectively. Use $p_j,r_j$ for their short and long joint laws and $v_j$ for the product of the long marginals, always including the designs.

At each fixed reference index assume the following.

* Use [the transfer, central pressure and one-cut hypotheses 1–3](WILSON_LOOP_CONCENTRATION.md#1-result-and-inputs) at the actual coefficient. In particular $N\le n_0\le C_{\rm ref}N$ on the even reference cube and the fixed-period event assumption applies along subsequences. Use the ordinary and diagonal strip identities for bounded insertions, with unmarked bounds as in the high difference proof. Section 4 accounts for the increasing width of a mark.
* For $G_f=W_f-w$, with the same reference mean $w$, use the signed source bound
$$
    \log\mathbb E\exp\left(\sum_f c_f G_f\right)
            \le C+C b^{-\gamma}\sum_f c_f^2,
       \qquad \max_f|c_f|\le c_0,\qquad 0\le\gamma\le2 .           \tag{1}
$$
Use (1) on the two test slabs with fixed margins and on **one local four-dimensional box** of sides $o(N)$ in either rectangle. The latter use follows from exactly the same [cube and strip comparisons](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size). Such a support fits in one of the strips of width at most $N/2$ in each axis. The source proof on the cube permits arbitrary sites. Hence the [bounded curvature assumption](WILSON_LOOP_CONCENTRATION.md#1-result-and-inputs) suffices for $\gamma=0$, and the [stronger small-source hypotheses](WILSON_SMALL_PLAQUETTE_SOURCES.md#3-arbitrary-weak-sources-on-the-two-rectangles) give $\gamma=2$.

Write $L_b=\log(2+b)$. Under these hypotheses we obtain
$$
 \boxed{\begin{gathered}
         j=o\left(V^{7/8}N^{1/144}
                      b^{\gamma/8} L_b^{-1/8}\right)
           \quad\Longrightarrow\\
      D(r_j\Vert p_j)+D(r_j\Vert v_j)=o(1),\qquad
                   1-\mathcal A(p_j,v_j)=o(1) .
 \end{gathered}}                                                    \tag{2}
$$
In particular the power of $N$ rises from $21/8=378/144$ to $379/144$ even at $\gamma=0$. Section 7 gives the same vanishing conclusion for any fixed power $j=O(N^\alpha)$ with $\alpha<179/68$ by allowing the box and stencil sizes to vary. This proof dispenses with the local force expansion used in [the smaller boxes](WILSON_SQUARE_OVERLAP.md#1-a-longer-initial-interval). It uses an **average** prediction bound over the interior of a four-dimensional box. No estimate for every prescribed point of a conditioned box is required.

## 2. A finite boundary estimate and a time shift

Let $I$ be the set of links with both ends in a rectangular box of sides comparable to $\ell$, with $1\ll\ell=o(N)$. Put $Y=U_{I^c}$ and let $\mathcal P_I$ consist of all faces wholly in $I$. There are at most $C\ell^3$ plaquettes meeting both $I$ and $I^c$. In the original finite law,
$$
    I(U_I;Y)\le C\ell^3 L_b,\qquad
    \mathbb E\sum_{f\in\mathcal P_I}
            |\mathbb E[G_f\mid Y]|^2\le C'\ell^3 L_b .              \tag{3}
$$
The first bound uses only the Wilson density. The second uses (1).

**Boundary information.** Of the exterior retain the links of crossing plaquettes and round each of their four real coordinates to a grid of mesh at most $1/b$ and at least $1/(2b)$, for $b\ge1$. Let $Z$ be that finite label. Its entropy is $O(\ell^3 L_b)$. For two exterior configurations with the same label, compare their unnormalized interior densities, omitting exterior-only factors. Each crossing plaquette changes the log density by at most an absolute constant. Indeed changing one unit quaternion in the word changes its scalar part by at most the Euclidean distance, and at most four slots change. Thus in either direction the ratio of the two densities is bounded by $\exp(C\ell^3)$, and normalization at most doubles the exponent. The bound persists for comparison to the mixture given $Z$. Consequently
$$
 I(U_I;Y)=I(U_I;Z)+I(U_I;Y\mid Z)\le H(Z)+C'\ell^3 .
$$
There is no entropy of an exactly specified continuous boundary in this estimate.

**Mean prediction.** For almost every $Y=y$ put $g_f(y)=\mathbb E[G_f\mid Y=y]$ and test (1) with $c_f=a g_f(y)$ on $\mathcal P_I$. Choose a fixed $a>0$ with $2a\le c_0$ and $Ca\le1/2$. Apply the relative entropy inequality to the conditional law of $U_I$ relative to its unconditioned marginal. The function being tested depends only on $U_I$ once $y$ is fixed. This gives
$$
  a\sum_f g_f(y)^2\le D(\mathcal L(U_I\mid y)\Vert\mathcal L(U_I))
                                   +C+\tfrac a2\sum_f g_f(y)^2 .
$$
Average over $y$ to get (3). This use of (1) needs just $\gamma=0$.

**Prediction of one face from the distant exterior.** Here is a separate consequence of (3). Let $\mathcal O_R(f)$ be generated by all links at periodic maximum distance at least $R$ from $f$, and let $1\ll R=o(N)$. Then
$$
    \mathbb E|\mathbb E[G_f\mid\mathcal O_R(f)]|^2\le C L_b/R .
$$
Indeed use (3) on a box of side $\lfloor R/4\rfloor$. For any face of the given orientation wholly inside it, its distant exterior is contained in the complement of the interior links. Conditional expectation onto this smaller sigma field decreases the squared norm. By translation invariance each of the $\asymp R^4$ faces of this orientation makes the same contribution with its own distant exterior. Divide the surface bound in (3) by that count. This is measured about the common reference mean. The placement average below avoids having to sum $1/R$ over boundary layers.

**Selecting a time placement.** Take $\ell=\lceil N^{1/18}\rceil$. Use the spatial partition of [the box comparison §2](WILSON_SQUARE_OVERLAP.md#2-an-exterior-independent-of-the-sampling-design) with this side parameter, eroding by 32. For each slab use a time interval of length $4\ell$ centered at the start of the slab and translated by the same integer $u\in\{0,\ldots,\ell-1\}$. All observation times, including the fixed margins, are eventually in the interior at every shift. The two extended spans are disjoint. Let $\mathcal E_u$ fix all links outside these cell interiors. For a face wholly inside one interior, conditioning on $\mathcal E_u$ gives exactly its prediction from the full complement of that interior. This follows from conditional independence since no plaquette touches two interiors.

In a fixed spatial cell and for one fixed root time, sum the expectations of squared projected features over the $\ell$ choices of $u$. Translate each integral in time back to the unshifted interior. The resulting faces occupy **distinct time layers** of the same box. Thus (3) bounds that sum, also summed over all spatial roots and orientations wholly inside that cell, by $C\ell^3 L_b$. The remaining fraction of faces within a fixed distance of spatial cell boundaries is $O(1/\ell)$, and $|G_f|\le2$ suffices there. Sum over the cells and the designated times in the two slabs, and divide by $\ell$. This proves
$$
   \frac1\ell \sum_{u=0}^{\ell-1}
      \mathbb E\sum_{f\in I_4} |\mathbb E[G_f\mid\mathcal E_u]|^2
                               \le C V L_b/\ell .                   \tag{4}
$$
The set $I_4$ includes the required fixed enlargements of complete spatial layers. Apply (4) to the sum for the three priors. Choose **one deterministic shift** with this bound for the sum, hence for each prior. The shift is independent of the design and of the sampled fields. In the rest of the proof fix the exterior for this choice, denoted by $\mathcal E$, and write $\widehat G=\mathbb E[G\mid\mathcal E]$ for any projected feature.

## 3. Grouping and the four-trial estimate

Write $\lambda=j/V$. Throughout the proposed range,
$$
         V\lambda^8=o(\ell b^\gamma/L_b),\qquad
                 \lambda\le N^{-53/144+o(1)} .                    \tag{5}
$$
Use the raw field with independent site rotations, group cyclic components by spatial cell and slab, and keep pairs of squares together as in [the box comparison §2](WILSON_SQUARE_OVERLAP.md#2-an-exterior-independent-of-the-sampling-design). The anchors in a cell are restricted to the **observed** times, regardless of the extended conditioning interval. The number of offsets is at most $C\ell^3 b$, including the choices of orientations and types up to a fixed factor. The exceptional designs have total probability at most
$$
     C V\lambda^9(1+\ell^3 b)+C V\lambda^{12}\ell^6 b^2=o(1).
$$
In fact the powers in the two terms with offsets are $-7/48$ and $-13/12$ up to $o(1)$. Two violating components need at least nine trials in total. Three need at least twelve. Retain all other designs, including two disjoint four-trial cycles assigned to one cell. In that case use the projection of their **joint** response.

Apply the [signed Gram comparison (5)–(6)](WILSON_SPARSE_RECORD_COMPARISON.md#2-a-comparison-of-signed-differences-of-mixtures). The eight-trial centers are given in §4. On two independent good exteriors of any one prior put
$$
                   H_d=C_d\lambda^d
                     \sum_{a\in I_d}\widehat G_a\widehat G'_a ,
                      \qquad d=4,6,8 .                            \tag{6}
$$
For $d=4,6$ there are a fixed number of types. For $d=8$ there are $T\le C\ell^3 b$ types including offsets and response coordinates, with a separate array of $O(V)$ roots per type. Constants $C_d$ are uniform since the offset is a feature index and each group still has at most eight trials.

By (4) include $\sum_{f\in I_4}\widehat G_f^2\le A V L_b/\ell$ among the good conditions, where $A\to\infty$ slowly. Freeze the second good exterior, drop the first good event at cost at most two, and apply Jensen in the first exterior followed by (1) to $c_f=C_4 t\lambda^4\widehat G'_f$. The coefficients tend uniformly to zero for $|t|\le b$. Hence
$$
           \log\mathbb E e^{t H_4}
             \le C+C t^2 A\,\frac{V\lambda^8 L_b}{b^\gamma\ell}.   \tag{7}
$$
By (5) the right side stays bounded for $A$ and $t$ going to infinity sufficiently slowly. The rest of the proof verifies the costs of the six- and eight-trial features for these enlarged boxes.

## 4. Line estimates on the larger grid

The eight-trial entries $F$ are the raw orbit response probabilities, including products of two entries at the specified offset. They are bounded by one and their support diameter is $O(\ell)$ in all the clocks. Take $B$ even with $B\asymp\ell$ and with a sufficiently large fixed factor so that each mark fits within $B/8$ of the root in every clock. Also take $B$ larger than twice the maximum possible span in one spatial direction of all interiors touching one such mark, including its offsets. Use the auxiliary cube of side $N'$ rounded up from $N$ to a multiple of $4B$. Put $n=N'/B$.

We need more detail than a polynomial loss in the grid estimate of [the box comparison §3](WILSON_SQUARE_OVERLAP.md#3-common-centers-for-the-displaced-pairs). On this cube, for each grid coset with unitary Fourier transform, we have
$$
 \begin{aligned}
    \mathbb E|\mathscr F F(p)|^2
        &\le C\left(\max_i|\sin(p_i/2)|\right)^{-2},\qquad p\ne0,\\
    \mathbb E\left|m^{-1}\sum_{i=1}^m F_{x+iBde}-M_F\right|^2
        &\le C(1/m+B^2/n),\qquad 1\le |d|m<n .
 \end{aligned}                                                     \tag{8}
$$
Here $M_F$ is the random full translation mean. The constants are independent of $B$.

**Summable differences in grid units.** Let $C_F(x)$ be the uncentered two-point function for the mark or a reflection parity part. Let $r$ be the maximum coordinate distance of $x$ to $(N'/2)\mathbb Z^4$. In the [single-clock estimate (5)](WILSON_ORIENTATION_CURVATURE.md#2-summable-differences-on-two-tori) the absolute row is bounded by the unmarked power for its full width. At height distance at least $c r$ for $r\ge C_* B$, with a sufficiently large fixed $C_*$, both free gaps are still at least a fixed multiple of $r$. The order-eight unit difference in that clock is bounded by $C r^{-8}$ uniformly in $B$. Indeed the gap shifts in that proof use a fixed fraction of $r$, and both marked widths are restored in the final unmarked trace. This argument works also on the relaxed diagonal torus with its trace ratio bounded by the central pressure input.

For $\Delta_{Be_i}^{16}$ at these distances proceed as follows.

1. If the $i$-coordinate distance is at least $r/2$, expand eight differences as a bounded number of translations, then telescope just the other eight in unit steps. The cost is at most $C B^8 r^{-8}$.
2. Otherwise let $l$ be a maximizing axis. Write $Be_i=(B/2)(e_i+e_l)+(B/2)(e_i-e_l)$. Both diagonal distances are at least $r/2$. Expand the sixteenth difference by $\Delta_{v+w}=\Delta_v+\tau_v\Delta_w$. In each term at least eight differences have the same diagonal direction. Retain eight of these, expand the rest as translations, and telescope the retained differences in single diagonal steps. The cost is again $C B^8 r^{-8}$. All translations used here are $O(B)$ and are absorbed by the choice of $C_*$.

At closer displacements use boundedness. Therefore the grid sum is $O(1)$, since in grid units the bound is $C(1+r/B)^{-8}$ and the dimension is four. Apply the [high-angle and reflection parity argument](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#the-nonconstant-modes) to obtain the first line of (8). The line Parseval calculation [in the sparse comparison (8)](WILSON_SPARSE_RECORD_COMPARISON.md#3-centers-for-fixed-local-marks-with-time-extent) gives $C(1/m+1/n)$ relative to the grid mean. The one-step translation of a grid mean costs $C/n$ in mean square, by the single-clock second difference summed on an axial line. Only a bounded number of separations in grid units are close to the padded rows. Telescope at most $4B$ such translations to get the second line of (8).

**Common centers.** Let $\mathbf C_t$ be the vector of $q^3$ spatial means at time $t$ of the $T$ entries, $q=N/16$. The first line of (8) and the [spatial Parseval estimate](WILSON_LOOP_CONCENTRATION.md#2-a-spatial-average-moves-little-in-time) give $\|C_t-C_0\|_2\le C/n$ for a single entry at lags $B,N'/4$. Spatial residue classes still have size comparable to $n^3$ and are combined by Jensen. Every signed sum thus has increment norm at most $CT/n$. The two-lag, one-cut and random-sign argument [in §3 of the box comparison](WILSON_SQUARE_OVERLAP.md#3-common-centers-for-the-displaced-pairs) applies with scale $T/n$. In particular the error of the product closing is $O(B/n_0)=o(1)$ and the larger lag is between a fixed positive multiple of $n_0$ and $n_0/2$. It gives a single deterministic vector $\mathbf z$ of normalized probabilities, each entry at least $4^{-8}$, such that
$$
                 \|\mathbf C_0-\mathbf z\|_2=O_{\Pr}(T/n).          \tag{9}
$$
Here the norm is Euclidean, and the event transfers to any fixed local spatial box on either rectangle. This is a joint tightness assertion. We will use only a bounded number of such boxes. Center the raw $F$ by the corresponding entry of $\mathbf z$.

The line estimate (8) also holds relative to one spatial mean in the same local box instead of $M_F$, with a change of constant. Average lines of length comparable to $q/B$ in that spatial mean and use Jensen. We can therefore sum local squared errors over all patterns and strides on the auxiliary cube, apply Markov there, then transport the event by the strip comparison and replace the local means using (9). This order will be used in §6.

## 5. Six-cycle terms

For these fixed shapes keep spacing 32 and $R=\lfloor N^{7/8}\rfloor$ in [the three-term calculation (9)–(12)](WILSON_SPARSE_RECORD_COMPARISON.md#4-six-cycles-in-the-two-copy-integral). For a line of $m$ consecutive such sites the residuals $G_x-\widehat G_x$ at each site can meet common interiors with at most $C\ell$ others. For all other pairs their covariance given the exterior vanishes. Thus the extra expected squared line-average cost is at most $C\ell/m$. Use the two good conditions there with $b$ in their right sides replaced by $b^3\ell$. The raw estimates and Markov on the residual terms give probability tending to one, including the condition averaged over all partial sums. As in [the projection argument](WILSON_SQUARE_OVERLAP.md#4-estimates-after-conditioning), for each linear difference freeze the other exterior and use Jensen to return to the raw transverse bound. The quadratic cost and the averaged product cost, even at strength $b$, are bounded respectively by
$$
    b^{O(1)} \lambda^{12} V\ell R,\qquad
    b^{O(1)} \lambda^6 V\ell/R .
$$
The powers are at most $3-12\cdot53/144+1/18+7/8<0$ and $-1/36$, up to $o(1)$. In particular $\mathbb E e^{b|H_6|}=O(1)$ on the joint good sets.

## 6. A stencil for all eight-trial terms

A difference of very high order is needed with small absolute coefficient sum. Choose
$$
    k=R_0=M=\lfloor N^{7/30}\rfloor,\qquad r=\lfloor N^{8/15}\rfloor.
$$
Let $\mathcal I=\{\pm1,\pm3,\ldots,\pm(2k-1)\}$. Use Lagrange interpolation at zero from these $2k$ nodes with weights $w_i=\prod_{j\in\mathcal I,\ j\ne i}(-j)/(i-j)$. For every polynomial of degree less than $2k$ its value at zero is the weighted sum of its values at the nodes. We have
$$
     |w_{2s-1}|=|w_{-(2s-1)}|
       =\frac{((2k-1)!!)^2}{(2s-1)2^{2k-1}(k-s)!(k+s-1)!}
       \le \frac{2}{2s-1},\qquad 1\le s\le k .                    \tag{10}
$$
Indeed $(k-s)!(k+s-1)!$ is minimal at $s=1$ and $|w_1|=2k(\binom{2k}k/4^k)^2$. The square in parentheses is at most $1/(k+1)$ by induction using the ratio $(2k+1)/(2k+2)$. Thus $\sum|w_i|=O(\log(2k))$.

For the first spatial axis $e$ put
$$
      A_x=\sum_{i\in\mathcal I} w_i
                      \frac1{R_0}\sum_{d=1}^{R_0}G_{x+iBd e},
                   \qquad P_x=G_x-A_x .                           \tag{11}
$$
In $P$ the constant center cancels. In $A$ every stride is nonzero. The radius is bounded by $C k B R_0=N^{47/90+o(1)}=o(r)$ and $2kR_0<n$. Use hats for the same operations on projected features. The sup norms are $O(\log N)$.

**The averaged part.** Apply the comparison following (9) and weighted Cauchy–Schwarz to (11). On the auxiliary cube the expected sum of the squared local errors is bounded by
$$
                  C(\log N)^2 T\,V(1/R_0+B^2/n).
$$
On the rectangles replacing the centers costs $O_{\Pr}(V(T/n)^2)$ since the $w_i$ sum to one. For the projection residual on any line in (11) the additional expected cost for a line average is $O(1/R_0)$. The sites are distinct at spacing at least $B$ in the spatial direction of the actual period $2N$, without a wrap within the stencil. No two can touch a common interior, by choice of $B$. The centered residuals are therefore conditionally uncorrelated. Summing over the weights costs at most the square of their absolute sum. Since $B^2/n=O(N^{-5/6})$, $T/n\le N^{-7/9+o(1)}$, Markov and the local event transfer give the additional good condition
$$
             \sum_{a\in I_8} |\widehat A_a|^2
                     \le b^5 V T/R_0                               \tag{12}
$$
with probability tending to one. If necessary include all allowed offsets in $T$ before this estimate.

Split the projected product exactly as
$$
    \langle\widehat P,\widehat G'\rangle+
    \langle\widehat A,\widehat P'\rangle+
    \langle\widehat A,\widehat A'\rangle .
$$
The last term times $b\lambda^8$ is $O(b^6 V\lambda^8 T/R_0)$, of power at most $4/18-7/30=-1/90$ up to $o(1)$. Using just one averaged factor in this bound would lose a square root.

**The difference terms.** For each of the other terms freeze the exterior opposite the difference. Drop the good conditioning of the integrated exterior and use Jensen for its projected differences. Hölder over types and the bounded number of local boxes, followed by the rectangular strip bound, leaves the raw exponential $\mathbb E\exp(\sum_x c_x P_x)$ on the auxiliary cube for one pattern. The coefficients obey
$$
      \max |c_x|\le C b(\log N)\lambda^8 T,\qquad
         V\max |c_x|\le N^{2/9+o(1)} .                              \tag{13}
$$
All multipliers fixed independently of the mesh are harmless. For each pattern there are $O(V)$ roots and at most $CV/N$ per first coordinate. The support including its enlarged stencils lies in a local strip of width below $N/2$ in each direction after grouping roots by $q$-boxes.

Here are the details of the [finite translation estimate](WILSON_SPARSE_RECORD_COMPARISON.md#a-finite-translation-estimate-with-many-marks) with these larger exponents.

* The absolute exponent is at most $N^{2/9+o(1)}$. Taylor truncation at $M$ costs $o(1)$ since $7/30-2/9=1/90$. The total width of the marked strips in every retained term is $O(M k B R_0)=o(N)$.
* If a first coordinate is isolated by more than $r$, hold the other marks fixed and move the underlying raw $F$ of this mark. Both squares in a pair move together. The two free neighboring gaps are at least $r-o(r)$, with an extra opposite cut for a singleton. For complex displacements of modulus below $r/3$, trace Hölder on all free gaps bounds the resulting correlation function by $C(C\log N)^{m-1}$ at Taylor degree $m$. The total free length remains at least $N'/2$, so this uses only the unmarked trace at that length. Expand this function at zero through degree $2k-1$. For each $d$ the interpolation error operator in $P$ kills every term of that polynomial. Cauchy's bound on the remaining power series at displacements $\le 2k B R_0$ costs at most $C(C\log N)^m(C k B R_0/r)^{2k}$. Summing the absolute Taylor contributions of all isolated tuples therefore costs at most
$$
       C\exp\!\left(N^{2/9+o(1)}\right)
                     (C k B R_0/r)^{2k}=o(1)
$$
because $k B R_0/r=O(N^{-1/90})$ and $k$ has power $7/30$.
* For tuples with no isolated first coordinate the same spanning forest count gives a sum over $m\ge2$ bounded by the geometric series with ratio $C N^{2/9+o(1)}\sqrt{(2r+1)/N}=N^{-1/90+o(1)}$. In detail, choose one neighboring index for each of the $m$ indices, with at most $m^m$ choices. Each connected group has at least two members, so at least $m/2$ child positions in a forest of the groups have at most $CV(2r+1)/N$ choices. Use $m^m/m!\le e^m$. This count includes repeated positions.

Thus each auxiliary exponential is at most $1+o(1)$ uniformly. The bounded strip prefactors are averaged geometrically over all types. Combining both signs, the three terms and (12) gives $\mathbb E e^{b|H_8|}=O(1)$ on the good sets.

## 7. Conclusion and the missing bound

Intersect all good conditions, which involve just the exterior and no trial designs. With $3\le t\le b$ tending slowly to infinity as in (7), Hölder in (6) gives
$$
      \mathbb E\exp(H_4+H_6+H_8)\le C^{1/t}=1+o(1).
$$
Thus the squared density difference from the same design-dependent product of the constant group laws tends to zero for each prior. The time placement, cell grouping, and response centers agree in all three comparisons. Removing the conditioning and restoring discarded designs costs $o(1)$ in TV. Apply [the uniform likelihood estimates (12)–(13)](WILSON_SPARSE_SLAB_SIGNS.md#6-keeping-rare-likelihoods-under-control) to the true records, which also apply by restriction to one step. This proves (2).

### Range of powers

For $0<\beta<1/17$, the same calculation allows $\ell=\lceil N^\beta\rceil$ and replaces $N^{1/144}$ in (2) by $N^{\beta/8}$. To check this, fix $\varepsilon>0$ with $17\beta+3\varepsilon<1$. Give $k,R_0,M$ the common power $s=4\beta+\varepsilon$, and $r$ the power $2s+\beta+\varepsilon$. Then $\lambda\le N^{(\beta-3)/8+o(1)}$ and $V\lambda^8 T\le N^{4\beta+o(1)}$. Here is the full power check, suppressing $N^{o(1)}$ factors.

| Quantity that must vanish | Upper power |
| --- | ---: |
| Two components with at least nine trials | $-3/8+33\beta/8$ |
| Three squares | $-3/2+15\beta/2$ |
| Six-cycle quadratic and product terms | $-5/8+5\beta/2$ and $-1/8+7\beta/4$ |
| Grid error relative to $1/R_0$ | $3\beta-1+s$ |
| Center error relative to $T/R_0$ | $5\beta-2+s$ |
| Averaged product and Taylor size relative to its cutoff | $4\beta-s$ |
| Stencil radius relative to isolation distance | $-\varepsilon$ |
| Sum of widths relative to period | $3s+\beta-1$ |
| Forest sum ratio | $(17\beta+3\varepsilon-1)/2$ |

All are strictly negative. Also $2kR_0<n$ eventually. The square term uses (7) directly with the new $\ell$. Taking $\beta$ strictly between $\max(0,8\alpha-21)$ and $1/17$ proves the assertion for $j=O(N^\alpha)$, $\alpha<21/8+1/136=179/68$, even with $\gamma=0$. No assertion is made at the endpoint.

### Two choices of remaining interval

For example with bounded reference curvature the [hybrid experiment](WILSON_LOOP_CONCENTRATION.md#consequence-for-the-remaining-estimate) can start with
$$
    j=\left\lfloor V^{7/8}N^{1/144}/L_b\right\rfloor
$$
uniform rounds on the thick slabs. At one fixed physical length $P$, keep those histories and append the $n_*$ [directed rounds](WILSON_ONE_STEP_SIGN_RECORD.md#1-the-shorter-experiment) of order $N^3\log N$. For each next index use the short sign forecast on both histories and the long sign forecast on its own list. Write $a_t$ for their affinity, and under $J$ choose the sign proportionally to the geometric mean of the probabilities. The initial affinity loss tends to zero. The sufficient remaining estimate is still
$$
             \limsup_{\rm mesh}\mathbb E_J
                 \left[1-\prod_{2j<t\le 2(j+n_*)}a_t\right]
                                      \le0.04540                   \tag{14}
$$
at every sufficiently large fixed reference index.

Alternatively use exactly $n_*$ directed rounds per list from the outset. In (2) set $V=(2N)^3$. For any fixed $0<\alpha<179/68$ take $j=\lfloor N^\alpha\rfloor$ of those rounds as the prefix. In (14) keep the same lower endpoint $2j$ and change the upper endpoint to **$2n_*$**. Indeed the deficit of a product of two numbers in $[0,1]$ is at most the sum of their deficits. The expectation of the prefix deficit under the sequential law is exactly $1-\mathcal A(p_j,v_j)=o(1)$ by the [prefix identity](WILSON_ONE_STEP_SIGN_RECORD.md#6-the-remaining-loss-on-the-shorter-interval). This version shortens the charged interval of the same experiment without any extra trials. The forecasts still use all earlier responses.

Under the [sector, common-coefficient and reconstruction assumptions](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test) that allowance would give a selected mass of at least $0.02726/P$. Equation (14) is open. In particular the proof above drops cyclic groups of nine or more trials and cannot make that deletion at positive sampling density. The argument does not establish the history hypotheses, continuum existence or a continuum mass gap.

## 8. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_boundary_record_gain.py | diff -u data/wilson_boundary_record_gain.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_boundary_record_gain.py --lean
~~~

The replay checks 1,056 interpolation weights and 1,056 polynomial moments with exact rational arithmetic, 40 common-shift examples, 36 finite channels and the listed powers. The channel examples use floating point arithmetic and a tolerance of $10^{-12}$. The Lean file contains 23 deductions, including the finite positive-distribution versions of the entropy inequality and the prediction estimate, contraction under averaging, and the simultaneous strict inequalities in the variable-power range. The combined command checks 290 deductions in eighteen files, including the earlier comparisons. This is partial verification. The transfer analysis, conditional estimates and passage to the stated limit require mathematical review.
