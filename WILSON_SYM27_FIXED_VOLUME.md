# A refinement-uniform gap bound at every fixed spatial size

23 December 2026 AST · Conditional proof for review · [Exact extended representation](WILSON_SYM27_EXACT_FLOW.md) · [Quiet locations](WILSON_SYM27_QUIET_SLICES.md) · [Switch of two circles](WILSON_SYM27_SWITCH.md)

## 1. Proposed result

Let $\gamma_B(n)$ denote the log gap per tick of the gauge-invariant Wilson $SU(2)$ transfer on a spatial cube of side $n$, including every electric sector. Use $B=b_0$ multiplying the sum of $1-\operatorname{Re} U_p$. Assume the weak-coupling analytic inputs and the representation of [the extended flow](WILSON_SYM27_EXACT_FLOW.md). Take $b_k$ in a fixed compact interval above a sufficiently large threshold, with the running and compensated parameter bounds there. There is a finite constant $C$ depending on the interval and the uniform estimates, with
$$
 \boxed{\displaystyle
       2^k\gamma_B(2^k m)\ \ge\
                   \exp[-C m^{12}(1+\log m)^5] }                      \tag{1}
$$
for integer $m\ge1$ and admissible runs, on spatial sides where the Wilson transfer is defined. Large periods are required only up to the level where the proof actually stops the blocking.

The useful feature is positivity for **each fixed $m$**, with no bound on the refinement depth $k$. The lower bound tends to zero very rapidly as $m$ grows. In particular (1) does not give a gap in infinite spatial volume or construct continuum fields. It also does not assign gauge-invariant energy levels to a transfer operator for the blocked action. The trace being bounded belongs to the original Wilson operator. The analytic assumptions include the stationary construction and the real-integral estimates of the earlier notes and are not formally verified.

## 2. A spatial gauge estimate independent of the period

We first prove a geometric fact for a three-dimensional discrete torus. Let $u>0$ be small, let $p=\lceil u^{-1/2}\rceil$, and let every period be at least $4p$. If the spatial face amplitudes are at most $u$, then there is a site gauge in which every spatial link has chord from identity at most $C\sqrt u$, with $C$ independent of the periods.

Partition each axis into integer intervals of lengths between $p$ and $2p$, giving rectangular bricks, including their lower-dimensional faces. On each closed brick and on any face separately there is a reference frame in which all its links are within $C p u$ of identity. Indeed take ordered coordinate paths from a corner. Appending one edge and sorting into coordinate order needs at most $6p$ elementary swaps, each costing at most $\sqrt2 u$ in chord, by bi-invariance. Reverse edges use the same estimate. A brick is an ordinary box even along a periodic cut.

We use the following elementary filling bound. A map from the boundary of a $d$-box of side lengths in $[p,2p]$ at its lattice sites into the unit sphere $S^3$, with nearest boundary neighbors at chord at most $K/p$, extends to its lattice sites with edge chords at most $C_K/p$, for $d=2,3$. To see this, rescale the box to unit size. Triangulate the boundary grid with bounded shape constants and interpolate affinely in four real coordinates, then normalize. The norm before normalization is at least $1/2$ for large $p$ and the resulting Lipschitz bound depends only on $K$. On the surface of the box the shortest boundary distance is at most a fixed multiple of the ambient distance. Cover the image by $C_K\epsilon^{-(d-1)}$ balls of radius $\epsilon$. Its $\epsilon$-neighborhood has spherical volume at most $C_K'\epsilon^{3-(d-1)}$. For a fixed sufficiently small $\epsilon(K)$ a point of $S^3$ lies outside. Stereographic projection from this point maps the boundary image to a bounded subset of $\mathbb R^3$ with bounded Lipschitz constant. Extend each real coordinate by the infimum of its boundary values plus its Lipschitz constant times distance. Inverse stereographic projection and restriction to the lattice give the required extension. For a one-dimensional edge interpolate by a shortest great-circle arc, including a fixed choice at antipodes. These constructions can be made measurable, for instance choosing the first acceptable pole from a fixed countable dense set with a smaller exclusion radius.

Now fix arbitrary gauge values at the brick vertices. Work in succession on the edges, the two-dimensional faces, and finally the bricks, preserving previously assigned boundary values. In the reference frame on the cell being filled, the relative boundary gauge values have neighboring chord at most the sum of the existing transformed link error and the reference link error. By induction this is at most $K/p$ since $pu\le C/p$. Apply the filling bound and transform back. Every transformed edge in the cell has chord at most $(C_K+C')/p$. A shared face was assigned only once. There are only three stages, which proves the assertion. The dimension is important in the empty-ball argument on the boundary.

## 3. Choice of a cut and of the replacement

First take large $m$ and $k\ge h$ with $h,l,M,t,L,P$ from [the quiet-location argument](WILSON_SYM27_QUIET_SLICES.md). Thus $M=2^h m$, $P=M^3 L^2$, $t=2^h T$ and $L=1+\log m$. We will choose the terminal time $T=\lceil e^{C_6 P}\rceil$, increasing $C_6$ as necessary. Both size conditions of the extended flow hold at level $k$ and all earlier levels for large $m$ by the ratio of periods and the running bounds. In particular
$$
         b_l\asymp L,\qquad x_l\ge x_k+\sigma h,\qquad
               M^3 (1+b_l)e^{-D x_l}=o(1).                           \tag{2}
$$
For the last assertion use $m^3\le 2^h$ and $M^3\le16^h$, with $D\sigma>\log16$. Here limits are as $m\to\infty$, uniformly in the allowed runs. All constants below can be chosen independently of $k$.

Choose a fixed $\epsilon_0>0$ so small that face amplitudes below $2\epsilon_0$ on a fixed neighborhood suffice for all unmarked tests there, and give the regular margins of the action extensions. This follows from (4)–(5) of the [quiet test](WILSON_SYM27_QUIET_TEST.md#3-marks-that-can-be-charged-at-their-own-sites). Choose $u$ in the quiet-location argument small enough for the bound of §2 to be less than $\epsilon_0/4$ and for $u<\epsilon_0/4$. Its minimum period condition holds at side $M$.

Use an integer $w=\lceil A_1 b_l\rceil$. The constant $A_1$ is sufficiently large to exceed all geometric margins for record matching, the caps of the low-grade smooth corrections and the action tails specified in §5. In particular it can exceed a fixed multiple of $H$ in the extended flow. For each candidate require the following exterior qualification in both copies.

* There is no retained footprint within time distance $8w$ of the candidate center.
* At the two spatial slices at distances $4w$ on either side, and on exterior guards of width $w$ farther out, every face entirely in the exterior has amplitude at most $u$.

The interior to be changed is the **open** interval between these endpoint slices, including all temporal links joining them through that interval. Its endpoint spatial links are fixed. Take the list spacings and $K_1$ of the quiet-location proof large enough for all these requirements, including the fixed offsets in testing faces. Condition on all the label identities and records and on the common exterior of the candidate interiors. Then qualifications are known. This is a sufficient use of the earlier count, because every quiet location qualifies. Conditioning on the discrete family is legitimate even if its admissibility originally depended on the links. At a qualified location none of its label kernels reads any changed link, and no optional factor depending on such a link can have contact.

A **success** is the absence of any retained footprint within $3w$ of the center and every link based within $2w$ of the center lying at chord at most $\xi=\exp(-A_2 b_l)$ from identity, in both copies. The positive constant $A_2$ will also be chosen in §5. This event, unlike qualification, will be tested by the switch.

Given the exterior at a qualified location, the conditional probability of success is at least
$$
                               e^{-C_7 P}.                            \tag{3}
$$
Indeed use §2 independently on the two endpoints. Use identity at every interior spatial link. Choose the first and last temporal layers to take the fixed endpoint slices into the respective gauges of §2 when transported into the interior. Thus the new adjoining temporal faces have small chord, and the remaining temporal links can be identity. There is no need to connect the two endpoint gauges by a spatial interpolation. Allow every changed link a Haar cap of chord radius $\xi/2$ around its prescribed value. All changed faces and the needed exterior guards now satisfy the small-amplitude margin. This preserves $I_l$ everywhere it could be affected and yields success.


## 4. Conditional cost and success on the pair

The ordinary log-action change for the replacement in §3 is at most $C M^3 b_l^2$. For bases within $O(w)$ of the interval use the bound $C(1+b_l)$ per site and the width $O(b_l)$. For farther bases use exponential tails in distance for $\mathcal B_l,D_l^{\rm ext},f_l^\#$ as in (3) of [the original switch](WILSON_SYM27_SWITCH.md#2-estimates-on-the-terminal-action). The $g^\#$ densities here have their own strictly finite caps within the extra width. Label kernels and optional factors are unchanged, including their zeros. For the extended error one can allocate over supports as in (7) of the extended flow. At a site at distance $r$ outside the interval only terms of capped diameter at least $\min(r,\lfloor t/4\rfloor)-1$ can see the change. Inside use the full allocated bound. The resulting total cost is at most $C M^3(w+H b_l+1+\lambda^{-1})e^{-D x_l}$. This is valid at fixed records even for very large labels. All physical links the records outside the interval require remain fixed.

There are $O(M^3 w)$ changed links on the pair. The Haar mass of their caps is at least $\exp[-C M^3 w(1+|\log\xi|)]$. Compare the full conditional integral using probability Haar to the restricted integral on these caps. The bounds on the action change hold for **every** allowed original filling against every new one. Together with $b_l=O(L)$ they prove (3). The argument applies even given all the other interiors.

By the quiet-location estimate there are at least $T e^{-C_2 P}$ qualified locations except with probability at most $C e^{C_2 P}/T$. Given the common exterior and the families, the probability none of these succeeds is at most
$$
                       (1-e^{-C_7 P})^{\lfloor T e^{-C_2 P}\rfloor}.
$$
This follows by conditioning on all but one of the interiors at a time, since the other success indicators are then fixed. With $C_6$ sufficiently large, the probability of a successful candidate tends to one uniformly as $m\to\infty$.

## 5. Cost of rejoining the rings

Use the first success in the fixed order, whether qualified or not. Exchange suffixes of the two time lists from the successful center to the last time, with the two lists now closing across copies. All link variables are assigned by base time, including the temporal links. Exactly the two adjacencies just before the center change. All others, including the original wraps, are preserved. Transport the labels and their full records by §4 of the extended flow. The empty bands suffice for this transport. Equivalently remove the two adjacencies first and carry each remaining oriented arc with its attached data into the new circle. A label crossing an original time origin stays on its own uninterrupted arc. The rooted cell conventions at all earlier levels use the doubled translations on that arc. All new faces near the adjacencies satisfy the unmarked test by the identity caps. The success indicators on both lists at every candidate are preserved since they use only simultaneous tests of corresponding link and footprint data. On the image we can therefore find the same first success and invert the exchange. For each possible first success the map permutes Haar variables and gives a bijection of the transported discrete data preserving their kernel measures. Its images for different first successes are disjoint.

The combined change in the error log is $o(1)$ by (7) of the extended flow and (2). For the ordinary densities at distance more than $w$ from the cuts, sum the exponential tails from the changed adjacencies, including across unchanged wraps. The total log cost is at most $C M^3(1+b_l)e^{-c w}$ after decreasing $c$. The capped $g^\#$ terms there match exactly. For bases within $w$ the fields and marks are quiet within a further distance $w-O(1)$ on both sides. The leading prices and the corrections differ from the corresponding identity values by at most
$$
                      C(1+b_l)(\xi+e^{-c' w})
$$
per base. For the action with tapers use the path and distance tails and the absence of marks. For $D_l^{\rm ext}$ use its absolutely summable derivative rows. For $f_l^\#$ first clamp within the quiet band using the consecutive-clamp estimate and then integrate the first derivatives along the short arcs to identity. For each $g^\#$ the whole selected cap is within the quiet band, so use its summed derivative bound (4) of [the small-source proof](WILSON_SYM27_SMALL_SOURCES.md#1-the-two-spatial-estimates) on the clamped field. Using a bound for the value alone for these last terms could lose a volume factor times a slow exponential. The identity values match on the cover. Choose $A_1,A_2$ so that
$$
            M^3(1+b_l)(1+w)(e^{-c' w}+e^{-c w}+\xi)=o(1),
$$
possible by $M\le C m^4 L$ and $b_l\ge c_0 L$. The choices determine the needed widths in §3. The lower coefficient $c_0$ can be fixed before the final constant in (4) of the quiet-location proof. Hence the log cost of joining is $o(1)$, uniformly on all successful pairs.

Write $s=2^l t=2^k T$, $n=2^k m$. The scalar $K_l$ for the longer ring equals the square of the one for a short ring. Apply the injection, the success estimate and the exact representation at level $l$ to obtain
$$
                    (1-o(1))\, Z_B(n,n,n,s)^2
                           \le e^{o(1)} Z_B(n,n,n,2s).              \tag{4}
$$
The reverse sample above $l$ was used only to prove a marginal probability. There is no requirement that the transported configurations admit a specific continuation of their previously sampled history.

## 6. Original transfer and the other sizes

The positive semidefinite Wilson transfer normalized by its largest eigenvalue has trace $z(s)=1+\sum_{j\ge1} e^{-s E_j}$ at time $s$, with nonnegative eigenvalues and a simple leading eigenvalue on gauge classes. Use the character expansion and positivity as in [§7 of the switch argument](WILSON_SYM27_SWITCH.md#7-transfer-back-to-the-actual-wilson-law). The trace normalization cancels in (4). Thus
$$
           1+e^{-s\gamma_B(n)}\le z(s)\le z(s)^2/z(2s)
                              =Z_B(s)^2/Z_B(2s).
$$
For all sufficiently large $m$ the last expression is smaller than $1+e^{-1}$. This proves $2^k\gamma_B(n)\ge1/T$, giving (1) since $P=O(m^{12}L^5)$.

For $k<h$ use the elementary bare estimate $\gamma_B(n)\ge e^{-C B n^3}$. Indeed the temporal Boltzmann factor, also averaged over temporal gauges, lies between $a=e^{-C B n^3}$ and one. The symmetric transfer kernel is between $a f(V)f(U)$ and $f(V)f(U)$ for the positive spatial half-weight $f$. In the Markov kernel obtained by the leading eigenfunction $v>0$ this gives a common probability minorant of mass $a$ with density proportional to $f v$. The oscillation on bounded observables contracts by $1-a$, and nonzero transfer eigenfunctions after division by $v$ are bounded on this fixed compact space. This proves the estimate using $-\log(1-a)\ge a$, with the case $a=1$ interpreted separately. Here $B\le C(1+h)$ and $n\le M$, so this bound also implies (1).

We detail the finite exceptional values of $m$ to separate the two large parameters. For any fixed one first stop the blocking $q$ levels earlier, with $q$ a fixed integer large enough that $m'=2^q m\ge C_* b_{k-q}$ for all $k\ge q$. Such a choice exists since $b_{k-q}$ is bounded above by $C+2\kappa q$ and has a uniform large lower bound by the running estimates. Use this as terminal level with bounded parameter and fixed side $m'$. Only finitely many bare depths are excluded.

At fixed $m'$ repeat the argument with an auxiliary $h$ chosen sufficiently large **independently of $k$**, in place of (4) of the quiet-location proof. The needed inequalities can be checked directly. Now $b_l\asymp h$ for $l=k-q-h$, $M=2^h m'$, $w,W=O(h)$ with fixed arbitrarily large coefficients. There are at least $c2^h T/h$ candidates against $O_{m'}(T)$ initial discards in §3 there. The constants in (5) there are fixed by the bounded terminal parameter. The variance bounds with fixed $h,m'$ are $O_{h,m'}(T)$, each conditional success probability is positive uniformly in $T,k$, and the number of steps is fixed. Consequently the probability of some success tends to one as $T\to\infty$. The error cost at the seam tends to zero as $h$ increases by $8^h(1+h)e^{-D\sigma h}\to0$. The ordinary costs can also be made arbitrarily small by choosing large fixed width and cap exponents, then large $h$. First make the total log cost less than $1/10$ by fixing $h$, then take $T$ large enough that the success probability exceeds $9/10$. Since $e^{1/10}/0.9<1+e^{-1}$, the transfer comparison gives a strictly positive lower bound in units $2^k$ also in this case. The remaining depths $k<q+h$ have uniformly bounded $B,n$ and use the bare estimate. There are only finitely many exceptional integers $m$, so increasing $C$ in (1) covers them all.

This result is a finite-spatial-volume consequence of the proposed extended flow. The clock used in (4) grows much faster than the spatial side. In particular it does not satisfy the hypothesis of [the aspect-ratio propagation argument](WILSON_ASPECT_SEED.md).

