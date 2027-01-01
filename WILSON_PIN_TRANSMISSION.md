# Exponential conditional transmission bound at one Wilson blocking step

25 December 2026 AST · Proof for review · [Two-ended observation criterion](WILSON_PIN_INFORMATION.md) · [One periodic box](WILSON_PIN_SCREEN.md) · [Conditional gap obstruction](WILSON_APE2_ORIENTATIONS.md) · [Earlier conditional exchange method](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/weak_terminal.md)

## 1. Claim

Take ordinary isotropic four-dimensional $SU(2)$ Wilson at coefficient $b$ with the unit quaternion convention. Fix $\alpha>0$. At each even base and direction generate a coarse link $V_f$, independently conditional on the fine field, by
$$
     dP(V_f\mid U)=z(\alpha b)^{-1}
           e^{-\alpha b(1-\Re (V_f^{-1}B_f(U)))}\,dV_f .             \tag{1}
$$
Here $B$ is the polar seven-path APE2 of [the local calculation](WILSON_APE2_DEFECTS.md), the straight double or the sym19 map of [the tree calculation](WILSON_SYM19_ZONE.md). The proof applies to a fixed positive weighted average of finitely many bounded-length paths homotopic by bounded square moves to the double with the same endpoints, followed by polar projection. Use any covariant value such as the double if the mean vanishes. All scales and all side lengths in the estimates below use **coarse** ticks unless specified otherwise.

On the stationary infinite-time cylinder with finite even fine spatial periods, condition on the records $C_n=V_{1:n}$ of all coarse links with base times $1,\ldots,n$. Use $A,B_n$ from [§1 of the observation criterion](WILSON_PIN_INFORMATION.md#1-one-averaged-test-per-change-of-scale), including the extra terminal records, with arbitrary fine window widths on the two outer sides. Put $M$ equal to the number of spatial coarse sites. With variation normalized to at most one, there are constants $b_*,c>0,C<\infty$ independent of $b\ge b_*$, the periods and the widths such that
$$
 \boxed{\displaystyle
     \mathbb E_{C_n}\left\|
       {\cal L}(A,B_n\mid C_n)
         -{\cal L}(A\mid C_n)\otimes{\cal L}(B_n\mid C_n)
                   \right\|_{\rm TV}\le C M e^{-c n}.}              \tag{2}
$$
Take the spatial periods larger than a fixed constant, sufficient for all local stencils. A two-sided version for a central cut in a pinned band and the exterior of that band holds on an even periodic box when the band fits with fixed margins and the number of fine sites is at least $\log b$. Its right side uses the smaller thickness of the two arms in place of $n$.

This proves the conditional part of the one-step test at sufficiently large $b$. Let $g_1$ denote the best decay rate for the actual recorded process in observed steps. For the original transfer gap $\gamma$ we get
$$
                     2\gamma\ \ge\ \min(c/2,g_1).                  \tag{3}
$$
The remaining estimate concerns **$g_1$**. There is no uniform numerical onset for $b_*$ in this proof. In particular it does not certify a proposed intermediate value such as 2.30. It uses no previously conjectured marked-flow estimates. Its use of two conditional samples, Gaussian comparison and exchange is related to the [earlier work on direct angular pins](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/full.md). Here only their difference is changed and the Jacobian of the linear change may depend arbitrarily on the fixed record.

## 2. Exponential moments for scattered local variables

We first prove an estimate on the unconditioned Wilson law with no observations. Write $E_p=1-\Re U_p$, $E=\sum E_p$, $Z(b)=\int e^{-bE}dU$ and $N$ for the number of fine sites. On even periodic boxes with $N\ge\log b$ and $b\ge1$ one has, for any set of fine squares,
$$
              \mathbb E\exp\left(\tfrac b8\sum_{p\in S}E_p\right)
                      \le C_0^{|S|}.                               \tag{4}
$$
For the stationary cylinder use arbitrarily long even periods and take the limit on the specified finite region.

Here is the normalization detail. Put $z(t)=\int e^{-t(1-\Re u)}du$ in probability Haar. It lies between constant multiples of $t^{-3/2}$ at $t\ge1/2$, by the sphere element $\sin^2\theta\,d\theta$ and quadratic chord comparison. At $b$ fix a spanning tree and restrict every remaining link to a chord cap of radius $b^{-1/2}$. Thus $Z(b)\ge e^{-C N}b^{-3(3N+1)/2}$. At $b/2$ keep just a triangular set of $3N-3$ plaquette terms in the action, giving $Z(b/2)\le z(b/2)^{3N-3}$.

To verify the latter count in dimension $d$, use the tree of the base slice and all links along the last direction except the winding steps. Keep the inductive plaquettes in that slice. Determine all spatial edges at the next slice from the time-square words with initial slice known, successively through all nonwinding steps. On the last step retain the time squares over the edges of the base tree, starting with one free winding link at its root. Each new square introduces exactly one new variable by a left-right product or inverse. These changes preserve product Haar. The base case in one dimension leaves one free winding link. In dimension $d$ this leaves $d$ winding variables among $(d-1)N+1$ nontree links, proving the count. Consequently $Z(b/2)/Z(b)\le e^{C N} b^6$.

For a unit four-cell $a$ put $F_a=\exp[(b/8)\sum_{p\subset a}E_p]$. Each square belongs to four cells, so the product over all cells has mean $Z(b/2)/Z(b)$. For a set of cells $J$ the usual reflection argument gives
$$
                 \mathbb E\prod_{a\in J}F_a
                    \le (Z(b/2)/Z(b))^{|J|/N}.                     \tag{5}
$$
For clarity, divide each $F_a$ by the displayed one-cell bound. Maximize the expectation over binary cell patterns. Across opposite site planes the open halves are conditionally independent given the two cuts, with reflected conditional laws. Cut plaquettes have a single weight and functions of them may appear in either half. Cauchy–Schwarz bounds the pattern value by the geometric mean of the two reflected repetitions. Both repetitions of a maximizing pattern must maximize. If a maximizing pattern uses a selected cell, choose a maximizing pattern with a longest full row segment of selected cells through some fixed transverse location. Reflect through the end of a segment of length up to half a period, using the half containing it. This doubles the segment. If at least half a period is already filled, reflect a filled half. Thus a full line can be obtained. Repeat with lines treated as units for the next coordinate, and so on until all cells are selected. That value and the empty value are both one. This proves (5) for all even periods. Assign each requested square to an incident cell and use $F_a\ge1$. This yields (4).

Conditional on the fine field the quantities $D_f=1-\Re(V_f^{-1}B_f)$ have independent radial laws with
$\mathbb E[e^{\alpha b D_f/2}\mid U]=z(\alpha b/2)/z(\alpha b)\le C_\alpha$.
Hence the analogue of (4) holds for any combination of the $b E_p$ and $b D_f$ with a sufficiently small common exponent. This is true for observations only on a prescribed subset. If two fields are drawn independently conditional on the same observations, each marginal together with those observations has the original joint law. Apply Cauchy–Schwarz for the combined moments of the two copies. No conditional tail bound at every record has been used.

## 3. Shared frames in the pinned region

Use the intra-cell trees in [the response proof](WILSON_APE2_RESPONSE.md#2-local-gauge-fixing-and-a-positive-comparison), setting their links to identity. All anchors of (1) are retained, so all pin likelihoods are unchanged. The remaining red links are transports along the tree to a link, across that link and back to its head anchor. The eliminated rotations are independent Haar variables given the red variables and the observations. This follows by changing along a tree from the root in order, then changing the other links by left and right multiplication. The change and its inverse are local. Keep a fixed enlargement of every endpoint list. The eliminated rotations used at separated ends, and any fresh endpoint pin noises, can be integrated by separate channels. They cannot increase the variation in (2). It suffices to bound variation for the enlarged lists of red links.

For an infinite-time cylinder do this on a finite interval containing the two readings and the pinned region, with ample extra cells, keeping stationary boundary weights at its two extremes. These are separate functions of the two end cuts, by the Perron representation. One can retain unfixed outer layers for the tree change. All such factors are entirely on the corresponding outer sides. There is no path going around the back of an open interval. On a time torus we use two pinned arms so either route has to cross a pinned region.

Let $I$ consist of all red links in the pinned interval except for a fixed boundary margin. Assign each link to its starting cell. For $i\in I$ set the reference $R_i=1$ for internal links, $R_i=V_f$ for an edge crossing to the neighboring cell of the pin $f$. For the rest use an arbitrary fixed reference such as identity. Write the two samples as
$$
          U_i^\pm=\exp(x_i^\pm/\sqrt b)\,R_i,\qquad
          z_i=(x_i^++x_i^-)/\sqrt2,\quad x_i=(x_i^+-x_i^-)/\sqrt2.    \tag{6}
$$
The logarithms take values in the ball of radius $\pi\sqrt b$. Factors of the Haar Jacobian are $\big(\sin(|x_i^\pm|/\sqrt b)/(|x_i^\pm|/\sqrt b)\big)^2$ up to constants, with the chart domain indicator. The missing antipodes are null.

The following moment bounds use only the interior. For $i\in I$ the chord to $R_i$ is bounded by a fixed sum of nearby fine plaquette chords and a pin mismatch chord if crossing. Indeed contract the cell tree paths by square moves, reducing to either identity or a straight double. Compare that double to the polar mean by $|B-S|\le2|M-S|$ and the square moves on the component paths. Also each coarse plaquette chord $|1-V_p|$ well inside is bounded by a fixed sum of fine chords and pin mismatch chords. Replace its four links by doubles using the same argument, then fill by four fine squares. All multiplicities are bounded. The principal angle is at most $\pi/2$ times the chord. Therefore for any finite subsets of the indicated positions, with $h_p=\sqrt b\,|1-V_p|$,
$$
  \mathbb E\exp\!\left(\epsilon
       \left[\sum_{i\in J}(|z_i|^2+|x_i|^2)+\sum_{p\in T}h_p^2\right]\right)
                           \le e^{C(|J|+|T|)} .                       \tag{7}
$$
Here $J\subset I$ and $T$ uses observed squares. The expectation includes the record and both copies. Use (4) with a smaller exponent depending on the finite stencils and $\alpha$. No assertion about an unobserved link outside $I$ occurs in (7).

## 4. A finite-range uniformly positive comparison matrix

We describe the matrix carefully because the true fixed-record Hessian need not be positive. The comparison depends only on the record. Index scalar-vector blocks by the red links in $I$. For a fine plaquette or observed pin term $\ell$ whose red support is contained in $I$, let $D_\ell$ be the differential at $R$ in **unscaled** angular coordinates, taking values in $\mathbb R^4$. Differentiate the fine plaquette transport or the **unnormalized** polar average, respectively. Put $a_\ell=1$ for a face and $\alpha$ for a pin. These matrices are bounded even at singular averages.

At a flat coarse reference throughout a sufficiently large local stencil there are anchor gauges making $V$ and all local $R_i$ identity, preserving the tree gauge. Every local fine face is then identity and each path equals its target. Thus the Hessian of each price including its coefficient in unscaled action units is $a_\ell D_\ell^* D_\ell$. For a pin the derivative of the average is tangent at such a point, so normalization does not change that derivative. Away from the boundaries, the linearization of the tree path estimate yields
$$
                |v_i|^2\le C\sum_{\ell\sim i}a_\ell |D_\ell v|^2      \tag{8}
$$
at a locally flat reference. Use the estimate of §3 before rescaling with $V$ fixed and take first variations of the chords. The list $\ell\sim i$ is bounded, with bounded overlap.

Declare $i$ exceptional if its required neighborhood does not fit in the interior or any required coarse face has chord above a small fixed $\delta$. Define
$$
             H=\sum_{\ell}a_\ell D_\ell^*D_\ell+
                    \sum_{i\ {\rm exceptional}} \mathrm{pr}_i .      \tag{9}
$$
The first sum uses the terms wholly inside $I$ and the second uses coordinate projections. Then
$$
                   c_0 I_{\rm id}\le H\le C_0 I_{\rm id}.
$$
For a nonexceptional index choose the local frame on the bounded stencil by ordered anchor paths, so all relevant $V$ differ from identity by $O(\delta)$ by commuting steps. The same is true of the red references. Replacing the flat rows of (8) by the actual ones costs at most $C\delta^2\sum_{j\sim i}|v_j|^2$, after doubling the first constant. The coordinate changes are block orthogonal. Sum and absorb by bounded overlap, using the projections at the other indices. The upper bound follows immediately from the bounded rows and overlap. This proof allows an entirely exceptional record.

For a true price $W_\ell$ including $a_\ell$ write
$$
   \Delta_\ell=b[W_\ell(U^+)+W_\ell(U^-)
                 -2W_\ell(\exp(z/\sqrt{2b})R)] .
$$
It is even under simultaneous change of signs of $x$ in its support. When $|x_i|,|z_i|,h_p\le A$ in a sufficiently large fixed stencil, $A\ge1$, $A/\sqrt b$ sufficiently small, we have
$$
         \left|\Delta_\ell-\tfrac12 a_\ell |D_\ell x|^2\right|
                               \le C A^3/\sqrt b .                   \tag{10}
$$
Indeed the paired Taylor expansion about the common center cancels the linear terms. The true Hessian there is within $C A/\sqrt b$ of $a_\ell D_\ell^*D_\ell$ by the same choice of local frame, smoothness and the identity at flatness. All third derivatives are bounded in this neighborhood, with polar norms uniformly separated from zero. The subtraction in $\Delta_\ell$ can always use a bounded measurable value at a singular center. It is independent of $x$. No derivative or estimate like (10) is needed at the bad stencils.

## 5. One linear change on the difference

Keep $z,V$ fixed. On $I$ put $Q=I_{\rm id}-H/C_0$, increasing $C_0$ if needed so $0\le Q\le q I_{\rm id}$ with $q<1$. For an integer $k$ to be chosen **once** put
$$
  S=C_0^{-1/2}\sum_{j=0}^k\frac{\binom{2j}{j}}{4^j} Q^j,\qquad
  x=S u,\qquad J=S H S-I_{\rm id}.                                  \tag{11}
$$
Outside $I$ let $x_i=u_i$. The change is invertible, with determinant depending only on the fixed record. Its forward range is $O(k)$ and
$$
              \|J\|\le C e^{-c_1 k},\qquad
              |S_{ij}|+|(S^{-1})_{ij}|\le C e^{-c_2 d(i,j)}.        \tag{12}
$$
Block norms use cell distance $d$. The error bound follows from the binomial series and the uniform spectral interval. For the inverse, choose $q<q'<1$. The scalar polynomials in (11) converge uniformly on $|w|\le q'$ to $C_0^{-1/2}(1-w)^{-1/2}$, bounded away from zero. For all sufficiently large $k$, the reciprocal $1/S(w)$ has Taylor coefficients bounded by $C(q')^{-j}$ there by the Cauchy estimate. Insert $Q$ and use $\|Q^j\|\le q^j$ with no contribution to a block until $j$ times the fixed range reaches the distance. This also works for $S$. The bounds are uniform in $k$ beyond the fixed minimum, including for thin spatial tori.

The transformed $u$ satisfies (7) in place of $x$, with adjusted absolute constants independent of $k$. This needs care because $S$ depends on the random observations. The deterministic envelope in (12) gives
$$
       \sum_{i\in J_0}|u_i|^2
             \le C\sum_{j\in I} w_j |x_j|^2,\quad
       0\le w_j\le1,\quad\sum_j w_j\le C|J_0|.
$$
Use Cauchy–Schwarz in each row and exponential summability. For fractional weights use independent Bernoulli selections of means $w_j$ and Jensen inside the exponential. Averaging the right side of (7) over these selections costs at most $\prod_j(1+(e^C-1)w_j)\le\exp(C'\sum w_j)$. Cauchy–Schwarz combines the bound with moments of $z,h$. In particular the inverse need not have bounded range. Only the forward map is used in the exchange below.

## 6. Positive decomposition into local factors

Here are details of the factorization at fixed $z,V$. Use a standard Gaussian reference on $u_I$ and Lebesgue reference for the remaining $u_i$. Discard constants independent of $u$. For each term wholly inside $I$ the residual factor is
$$
                \exp(-\Delta_\ell+a_\ell |D_\ell x|^2/2).
$$
Additionally include the factors
$$
     \exp\left(\tfrac12\sum_{i\ {\rm exceptional}}|x_i|^2
                            -\tfrac12 u_I^t J u_I\right)              \tag{13}
$$
and all chart indicators and paired Haar Jacobians. To check the signs, combine (13) with the Gaussian reference and (9)–(11). Their exponent is $-\frac12\sum_\ell a_\ell|D_\ell x|^2$, canceling the positive squares exactly. Terms meeting the outside of $I$ keep the full two-copy weights. Include the two separate boundary factors in the open case. Every remaining factor is nonnegative and invariant under simultaneous negation on its $u$ support. This includes (13) split into single index terms and into the row terms $u_i\cdot(Ju_I)_i$. The chart constraints are local in $x$ and invariant under this same operation. All internal supports have range at most $C_4 k$.

Group the terms by their locations in blocks of side comparable with $k$. For example partition each cyclic axis into intervals of lengths $k$ to $2k$, using a single interval if shorter. On a straight interval allow the two end blocks to be shorter. There are $O(k^4)$ terms per block. Use one enlarged neighborhood per block containing its $u$ supports and all stencils used to test (10) or exceptionality. Take all positions within $C_5 k$ of the block, with $C_5$ fixed large enough. This gives an intersection graph of bounded degree independent of $k$ and the periods.

Only blocks with the full required enlargement in the pinned interior will be estimated. Put all other blocks and outer terms in the adjacent boundary regions, always active. In the open experiment use separate left and right regions, and in the two-arm experiment separate central and exterior regions. One can enlarge these regions by $O(k)$ to include all endpoint readings, their tree variables and the $u$-coordinates that can affect them. For widths too small for distinct regions use the trivial estimate, increasing $C$ in (2). For large width the two regions are disjoint. Every route from one to the other through the neighborhoods must traverse a chain across a pinned interior. In the periodic test the exterior region includes the complementary arc.

In an interior block declare it good when all $|u_i|,|z_i|,h_p$ in its enlargement are at most $L=k^3$. This event is invariant under arbitrary sign changes of $u$. On the good set $|x_i|\le C L$ for every needed input by (12), and each required reference is nonexceptional for $b$ large. Denote the product of its factors by $F_B$. All chart indicators are one there, and
$$
    |\log F_B|\le
        a_k=C_6 k^4\big[L^3/\sqrt b+L^2/b+
                                      k^2 e^{-c_1 k} L^2\big].       \tag{14}
$$
Use (10) and the Haar Taylor bound. Each row of $J$ has at most $C k^4$ nonzero blocks, so its absolute row sum is at most $C k^2\|J\|$ by Cauchy–Schwarz, including the three color components. The constants are independent of $k$ for large $k$. For any prescribed small $p>0$ choose $k$ sufficiently large and then $b_*$ sufficiently large that $2a_k\le p$ for all $b\ge b_*$.

Use the exact nonnegative decomposition
$$
   F_B=e^{-a_k}\mathbf1_{\rm good}
                    +\left(F_B-e^{-a_k}\mathbf1_{\rm good}\right).
                                                                         \tag{15}
$$
Call the second choice active. Given $u,z,V$, sample these choices independently in the product expansion. At a good block the conditional activation probability is at most $1-e^{-2a_k}\le p$. At a bad block it is at most one. Values on density-zero configurations do not affect this rule. The inactive factor is invariant under **arbitrary** changes of individual signs. The active factor is invariant when all $u$ in its support neighborhood change sign together.

## 7. Probability of an active path

All probability estimates in this section integrate over the actual record and both conditional copies. Given $m$ specified interior blocks with disjoint enlargements, if they are all bad then the sum of the squares of the tested variables over their union exceeds $m L^2$. There are at most $C k^4 m$ variables, so (7) and §5 give
$$
            \Pr(\text{all bad})\le e^{-m(\epsilon k^6-C k^4)}
                                \le p^m                              \tag{16}
$$
by further increasing the fixed $k$ before choosing $b_*$. For a specified set of $m$ such blocks, conditionally the probability that all are active is at most $\prod_B(p+\mathbf1_{\rm bad})$. Expanding and applying (16) to every subset gives $(2p)^m$. This step does not require independence of different bad events or independence between the two copies after integrating the record.

Let $D_0$ be an upper bound on one plus the degree of the interior neighborhood graph. In any simple path of $l$ blocks there is a subcollection of size at least $l/D_0$ with disjoint enlargements, by greedy deletion. The probability of that active path is at most $(2p)^{l/D_0}$. Choose $p$ so $D_0(2p)^{1/D_0}<1/2$. A path between the two boundary regions can be taken simple, with all its internal vertices interior blocks. There are at most $C M$ possible first blocks and at most $D_0^l$ continuations. Its length is at least $c_3 n/k-C_7$ for the open experiment. For the two arms use the smaller width, counting both routes. Summing the geometric series bounds the connection probability by $C M e^{-c n}$. All choices of constants are in the stated order.

## 8. Exchange and consequences

At fixed $z,V$ and fixed active choices, on disconnection negate all $u$ coordinates in the component of the right boundary region, leaving the rest alone. Include the entire neighborhoods of active factors in a component. The choice of coordinates is determined by the graph, independent of the values being negated. This map preserves the reference and every factor in (15) and the outside weights. It exchanges the two samples on the right endpoint list and leaves the left list unchanged, by (6) and the finite range of (11). In particular there is no Jacobian from a change of the records. The map also works with two boundary regions on the circle. On connection use the identity map.

Given $V$, before this exchange the first copy on the left and the second copy on the right have the product of the two conditional marginals. After exchange they have the same distribution as before, and on success their values agree with the original first copy on both lists. Thus the conditional variation from product is at most the conditional connection probability. Averaging proves (2).

For the implication (3), the residual in [the two-ended expansion (6)](WILSON_PIN_INFORMATION.md#3-reveal-the-middle-in-opposite-orders) is bounded by twice (2). For each prediction increment $L_r$, its $L^1$ norm is at most twice the corresponding mean conditional variation with a new pin slice at distance $r$, given the first $r-1$ slices. Indeed disintegrate the joint and product with respect to that last pin slice and test the difference against the bounded left reading. Since $|L_r|\le2$, its squared $L^2$ norm is at most four times this variation. Use the same argument from the other end. This is precisely the three-bound version of that theorem with any rate below $c/2$.

The information rate $a_0$ itself in that theorem is also at least $c/2$. For fixed spatial volume, $b$ and endpoint widths the log joint-to-product ratio at fixed observed word of length $n$ is bounded by $C_{M,b,w}(1+n)$. Before conditioning, the two separated finite enlarged endpoint lists have joint-to-product density ratio bounded in both directions uniformly in $n$ by the strictly positive compact Wilson transition across the gap. Any nonzero integer power of the Markov transfer has the same upper and lower bounds as one step by averaging. Separate endpoint channels preserve such inequalities. Conditioning on the middle observations reweights by a likelihood between $e^{-2\alpha b N_p}$ and $e^{2\alpha b N_p}$ where $N_p=4 M n$. Normalizing and taking marginals changes the log bounds by at most a constant times $b N_p$. Since relative entropy is at most symmetrized relative entropy, the conditional divergence is bounded by twice the log bound times variation. Integrate and take the exponent. These prefactors may depend on the two fixed endpoint widths.

## 9. One-box consequence and scope

In [the four-arm experiment](WILSON_PIN_SCREEN.md) on time $N_t$ divisible by four, spatial sides $2N_t$ fine ticks, put one such record band of half-width $r$ **fine** ticks about each opposite cut. Include all coarse pins with paths and dependencies inside each band, dropping only fixed-width edge strips. The two-arm version of (2) gives
$$
        T(X;Z_X\mid A)+T(Y;Z_Y\mid B')
                         \le C N_t^3 e^{-c' r}.                      \tag{17}
$$
There is no changed measure here. In each term only the indicated band is observed and all other pins integrate to one. For $b\ge b_*$ and $N_t$ sufficiently large with $N_t(2N_t)^3\ge\log b$, take $r=\lceil C'\log N_t\rceil$ large enough to make (17) at most $0.005$. On this one box,
$$
 T(A;B')\le0.010\quad\Longrightarrow\quad
 \gamma_b(L)\ge0.0375/N_t\quad(L\ge 2N_t),                           \tag{18}
$$
at the same bare coefficient $b$. This uses the explicit [finite purity theorem](WILSON_FINITE_ENTROPY.md) via the four-arm proof. The constants $C',b_*$ are existential. A verification of the remaining input at physically bounded $N_t/D$ is open.

At fixed spatial size any sufficiently slow mode of the bare field must survive observation in the sense of [the transfer expansion](WILSON_PIN_INFORMATION.md#2-why-fixed-window-rates-control-growing-windows-here). Indeed $g_1\ge2\gamma$ by pullback. Whenever $2\gamma<c/2$, (3) gives $g_1=2\gamma$. This illustrates why small local pin responses alone cannot establish the gap. The method isolates the pending long-distance estimate on the observed correlations. There is no special nonabelian confinement effect in the short-distance argument.

## 10. Independent finite checks

[Script](scripts/wilson_pin_transmission.py) · [Record](data/wilson_pin_transmission.json)

The script constructs all four-dimensional words on a two-cell test torus with the **opposite** tree ordering to the [loop code](scripts/wilson_sym19_loop.py), applies independent noncommuting frames and inserts quaternion generators on both orientations. This small torus folds words onto the same edges and tests chain rules with repeated variables. It is a finite identity check only. On all three maps the largest full-product gauge error was below $1.1\,10^{-15}$ and the differential agreed with a separate symmetric difference to $4.6\,10^{-10}$. With two projections inserted into (9), a deliberately short series in (11), both Haar factors and the determinant retained, the split and direct log weights differed by less than $1.2\,10^{-13}$. Increasing $b$ from $4^{12}$ to $4^{15}$ reduced the largest local error in (10) by factors between $7.99$ and $8.01$.

The second check uses integer arithmetic on a five-spin model with four binary, pair-dependent observations and a forced active case. Among 262144 record, double-field and active-set assignments it verifies the exchange on all 27296 of positive weight, the exact marginal products and the variation inequality **for each record**. Mean variation was about $0.0001830$ against mean connection probability $0.02955$. This checks the direction and normalization of the coupling estimate without assigning an onset to (2).
