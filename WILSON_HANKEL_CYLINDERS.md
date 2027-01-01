# A mass test using Hankel matrices of Wilson cylinder partitions

1 January 2027 · Analytic proof for review · [Rectangular pressure](WILSON_RECT_PRESSURE.md) · [Common marked slab](external/yang_mills/ThreeReadings/WilsonAutomaticCut.lean) · [Five partitions](WILSON_FIVE_PARTITION_FOLLOWUP.md)

**The Wilson upper bound remains open.** A nonzero physical momentum of invariant mass $M$ forces a lower bound of order $e^{-Et}$ for every $E>M$ on a particular least-squares residual. Thus an upper bound of rate $m$ would exclude all nonzero momenta of mass below $m$. The argument permits several fitted levels, even when their positions or multiplicities change with the cutoff. It uses a fixed number of cylinder lengths for each fixed degree.

The [Lean proof for one level](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume) covers $K=1$, $t=P$ and positive integer offsets, with an exponential lower obstruction and a matching sufficient test. [Offset monotonicity](external/yang_mills/ThreeReadings/WilsonCylinderOffsets.lean) makes offset one optimal among positive integers in that case. The general argument below is on paper. It uses the finite moment window in `moment_cut` and other results specified below from the [Lean development](external/yang_mills/ThreeReadings/). The polynomial estimate, the spectral argument for separated intervals and their combination here have not been replayed in Lean.

## 1. Measurements and result

Fix an upstream `F : YM.Spec.Final C f S` with its actual extraction, unselected chamber, character and attached field system. There is no simplicity assumption for the implication from a specified nonzero support point. For nontriviality use $G.\mathrm{Simple}$ and [`physical_positive_support`](external/yang_mills/ThreeReadings/WilsonNontrivial.lean). Existence of these final records is separate from the pressure test.

At a retained period and mesh let $P$ denote the physical period, $D$ the ticks per physical unit, and $Z(s)$ the ordinary Wilson partition on the three spatial sides $PD$ and time length $sD$ in ticks. Use probability Haar on every positive link, all sectors and the **same** measured bare coefficient on every cylinder. In particular $P$ is a multiple of four. All auxiliary time lengths below have positive even tick count. The argument works with a signed spectrum of the symmetric one-step transfer.

Fix an integer $K\ge1$. Choose $0<t<2P$ with $tD$ even, and $0=d_0<d_1<\dots<d_K$ with $Dd_a$ integers. Write
$$
 G_{ab}=Z(t+2d_a+2d_b),\qquad
 \mathcal R(t,d;c)=\frac{Z(2P-t)}{Z(P)^2}\, c^\top Gc,\qquad
 \mathcal R_K(t,d)=\inf_{c_0=1}\mathcal R(t,d;c)                       \tag{1}
$$
over real coefficients. The matrix letter $G$ here is local to this calculation. Let $h=\min(1,d_1)$ in these physical units. For $d_a=a$ the matrix is Hankel and (1) uses at most $2K+3$ partitions. There is no need to extrapolate a bulk free energy. A common factor $e^{bs}$ in $Z(s)$ cancels in the minimum by rescaling $c_a$.

**Lower bound.** Let $p\ne0$ belong to the support of a diagonal momentum measure of the designated actor, and $M=\sqrt{\mathrm{Mink.m}(p)}$. For every $E>M$ there is $C_{E,K,p}>0$ such that eventually in retained periods and then eventually in the retained meshes at each such period,
$$
 \boxed{\displaystyle
      \mathcal R_K(t,d)\ \ge\ C_{E,K,p}\, h^{2K}\,e^{-Et}
      \quad\text{for all admissible }t,d .}                           \tag{2}
$$
The constant may depend on the given field data and support witness. The same reasoning applies to each attached phase separately. The threshold is uniform in the offsets, including their separations from each other. Only the distance of the smallest positive offset from zero enters the displayed factor.

**Sufficient test.** For one fixed $K$ and $m>0$, it suffices that for every $\epsilon>0$ and $T>0$, at arbitrarily late retained periods and then arbitrarily late retained meshes there, some permitted $t\ge T,d$ satisfy
$$
                h^{-2K}\mathcal R_K(t,d)\le e^{-(m-\epsilon)t}.        \tag{3}
$$
Indeed if $M<m$, choose $M<E<m-\epsilon$ and then $T$ large enough to contradict (2). The forward cone, the zero-energy vacuum statement of the upstream attachment and the support argument of [`gapped_field`](external/yang_mills/ThreeReadings/WilsonReselect.lean) now give `Gapped F.action m`. Specifically the two open forbidden sets have zero diagonal measure for each vector, since $0<p_0<m$ also implies $\mathrm{Mink.m}(p)<m^2$. Use `EveryPhase.boundary_zero_energy` with the almanac identification of the designated actor for the vacuum assertion. For simple $G$, `excited_of_gapped` then gives `Excited F.action m`. At $t\sim\alpha\log P$ a bound in (3) of size $P^{-\gamma+o(1)}$ gives $m=\gamma/\alpha$.

## 2. What the matrix measures

With fixed spatial geometry let $T$ denote the one-tick integral operator formed by integrating the temporal links and splitting the spatial action equally between the endpoints. Its kernel on the two spatial cuts with product Haar is continuous, positive pointwise and symmetric by the same inversion and conjugation as in [WilsonTick](external/yang_mills/ThreeReadings/WilsonTick.lean). On the compact link space it is Hilbert–Schmidt. For $sD$ positive even, cyclic integration gives $Z(s)=\|T^{sD/2}\|_{\mathrm{HS}}^2$. The joint density $q_s$ of the two opposite complete spatial cuts is the square of that half-ring kernel divided by $Z(s)$. Consequently, for admissible rings,
$$
 A(s,u)=\int\sqrt{q_s q_u}
       =\frac{Z((s+u)/2)}{\sqrt{Z(s)Z(u)}} .
$$
The numerator uses the ordinary integral even when its tick count is odd. All uses in (1) have even count. The matrix $G$ is the Gram matrix of the kernels at half lengths of $t+4d_a$. Hence
$$
 \mathcal R_K(t,d)=
 \frac{\mathrm{dist}_{L^2}^2\big(\sqrt{q_t},
       \mathrm{span}\{\sqrt{q_{t+4d_a}}:1\le a\le K\}\big)}
      {A(t,2P-t)^2}.                                                \tag{4}
$$
This also proves attainment, nonnegativity and invariance under adding redundant comparison vectors. Marginalizing the cut does not automatically give the upper bound needed on a distance to a signed linear span.

For $G_+=(G_{ab})_{1\le a,b\le K}$ invertible, completing the square gives
$$
            \mathcal R_K=\frac{Z(2P-t)}{Z(P)^2}
                       \frac{\det G}{\det G_+}.                     \tag{5}
$$
In general use the distance in (4) or the Schur complement with the inverse on the range of $G_+$. Positivity puts the off-diagonal column in that range. In fact if $G_+$ is singular the residual is zero here. A nonzero combination of its $K$ powers vanishes on every nonzero absolute transfer level. Such a combination of $K$ distinct real exponentials of the logarithm has at most $K-1$ distinct real zeros, by dividing through by the lowest exponential and inducting with Rolle's theorem. On $r\le K-1$ distinct levels the first $r$ positive powers interpolate the constant one by that same zero count. The claim applies with multiplicities since equality on a level is enough. Zero modes carry zero clock weight for $t>0$. Thus (2) in particular precludes singularity on the indicated tails.

With $d_a=a d_1$, (1) is a Christoffel minimum at zero for the measure with atoms at the $2d_1$ powers of the absolute one-unit transfer eigenvalues, weighted by their $t$ powers and the prefactor in (1). A trial polynomial with constant term one always suffices for an upper estimate. Smallness of a determinant without the denominator in (5) would not provide that estimate.

## 3. A finite estimate with one repeated pattern

Use the common finite symmetric link quadrature on the measurement cube and its cylinders. In this section $Z$ denotes the corresponding quadrature value. In a real spectral basis let $x_i$ be the signed unnormalized eigenvalues of the $D$-tick transfer and $\lambda_i=|x_i|$. Thus
$$
                          Z(s)=\sum_i \lambda_i^s .                  \tag{6}
$$
Indeed $T^D$ and $T$ admit a joint basis, and if $\xi$ is a tick eigenvalue then $|\xi^D|^s=\xi^{Ds}$ for even $Ds$. One may use any basis of the eigenspaces of $T^D$ since the absolute levels agree. See [`grid_trace`](external/yang_mills/ThreeReadings/WilsonTorus.lean). No integrality of $s$ in physical units is necessary in (6).

Write $A$ for the matrix of the marked slab of integer physical width $W$, in the same basis and without dividing out the top eigenvalue. Assume $P>4W$ and $2W+n<P$ for every delay used. At $\lambda_j>0$ put
$$
 p_j=\lambda_j^P/Z(P),\quad
 b_j=\sqrt{p_j}/\lambda_j^{2W},\quad
 L_{ij}=b_j|A_{ij}|^2,\quad
 w_{ij}=\sqrt{p_j}\, L_{ij},\quad r_{ij}=\lambda_i/\lambda_j.
$$
At $\lambda_j=0$ the entire source column is zero by the unused positive length, and set $b_j=r_{ij}=0$ there. A zero target at delay zero is retained with $0^0=1$. No positivity is assumed of the signed ratios at odd delays.

For even $n$, the pair reading equals $\sum_{ij}w_{ij}r_{ij}^n$. The four-copy reading is
$$
 B^2=Z(P)^{-1}\operatorname{Tr}((A^* A)^2 (T^D)^{P-4W})
     =\|\mathrm{diag}(b)A^* A\|_{\mathrm{HS}}^2 .
$$
The equalities follow by expansion in this basis. These are the unscaled versions of [`two_formula` and `four_formula`](external/yang_mills/ThreeReadings/WilsonTraceCells.lean). A common rescaling of the transfer by a nonzero real $a$ and of $A$ by $a^W$ leaves $w,L,B$ unchanged. The diagonal of $\mathrm{diag}(b)A^* A$ gives the column sums of $L$. The diagonal of $A\,\mathrm{diag}(b)A^*$ gives the row sums. Its squared Hilbert–Schmidt norm is $\operatorname{Tr}((\mathrm{diag}(b)A^* A)^2)\le B^2$ by cyclicity and Cauchy–Schwarz. Thus [WilsonFourth](external/yang_mills/ThreeReadings/WilsonFourth.lean) gives
$$
             \sum_i\Big(\sum_j L_{ij}\Big)^2\le B^2,\qquad
             \sum_j\Big(\sum_i L_{ij}\Big)^2\le B^2.               \tag{7}
$$

For $c_0=1$ define $g(\lambda)=1+\sum_{a=1}^K c_a\lambda^{2d_a}$. By (6),
$$
 \mathcal R(t,d;c)=\frac{Z(2P-t)}{Z(P)^2}
                              \sum_i\lambda_i^t |g(\lambda_i)|^2 .
$$
We have the two estimates
$$
 \begin{aligned}
 \sum_{ij}w_{ij}r_{ij}^{t/4}\sqrt{|g(\lambda_i)|}
       &\le B\mathcal R(t,d;c)^{1/4},\\
 \sum_{ij}w_{ij}\sqrt{|g(\lambda_j)|}
       &\le B\mathcal R(t,d;c)^{1/4}.
 \end{aligned}                                                     \tag{8}
$$
For the first line put $u_i=\lambda_i^{t/4}\sqrt{|g(\lambda_i)|}$ and $v_j=\lambda_j^{(2P-t)/4}$. The left side is $Z(P)^{-1/2}\sum L_{ij}u_i v_j$. Weighted Cauchy–Schwarz bounds the square of the sum by
$$
 \Big(\sum_i u_i^2\sum_j L_{ij}\Big)
 \Big(\sum_j v_j^2\sum_i L_{ij}\Big)
 \ \le\ B^2\Big(\sum_i u_i^4\sum_j v_j^4\Big)^{1/2},
$$
using (7). For the second line put both factors on $j$ and use the column bound twice. This is why the repeated pattern of four suffices. No growing moment bound on a probe is required.

## 4. Separating the fitted levels

Here is a real-variable bound covering the unequally spaced clocks. For any $\eta>0$, let
$$
        \epsilon_K=\frac{\min(1,2d_1\eta)^K}{3^K K!}.
$$
Then
$$
     \{x\in\mathbb R: |g(e^x)|<\epsilon_K\}
      \quad\text{is covered by at most $K$ intervals of radius $\eta$.}       \tag{9}
$$

To prove it take $x_0<\dots<x_k$ with consecutive spacings at least $\eta$. Suppose a nonzero real sum $H(u)=\sum_{i=0}^k a_i e^{x_i u}$ has $k$ distinct zeros in $[b,\infty)$ with $b>0$. We claim
$$
      |H(0)|\ \ge\ \frac{\min(1,b\eta)^k}{3^k k!}\sum_i|a_i|.        \tag{10}
$$
For $k=0$ this is equality. Subtract $x_0$ from all exponents by multiplication by $e^{-x_0 u}$. Now $x_0=0$. The derivative has at least $k-1$ zeros between the stated ones and at most $k-1$ by the exponential zero count. It is nonzero as a function because $H$ has a zero. In particular $H'$ has constant sign up to the first zero of $H$. For $0\le v<b$, induction on $H'(v+u)$ with threshold $b-v$ gives
$$
 |H'(v)|\ge
  \frac{\min(1,\eta(b-v))^{k-1}}{3^{k-1}(k-1)!}
                        \sum_{i>0} x_i |a_i|e^{x_i v}.
$$
Integrate up to $b$, using $x_i e^{x_i v}\ge\eta$ and just the last $\min(b,1/\eta)$ of the integral. This gives $|H(0)|\ge A\sum_{i>0}|a_i|$ with $A=\min(1,b\eta)^k/(3^{k-1}k!)$. Since $\sum|a_i|\le |H(0)|+2\sum_{i>0}|a_i|$ and $A\le1$, (10) follows.

If $K+1$ points of the set in (9) have these spacings, choose a nonzero coefficient vector $a$ annihilating the $K$ columns $e^{2d_j x_i}$ for $1\le j\le K$. Then $H$ has the required zeros at $2d_j$ and $H(0)=\sum_i a_i g(e^{x_i})$, contradicting (10). Taking points successively outside the previously chosen radius-$\eta$ intervals proves (9). This estimate requires no spacing between positive offsets.

## 5. A finite collection of spectral intervals

We explain why a physical support point gives the finite marked lower bounds used below. This step is important when several groups of nearly equal transfer levels could account for an individual observed energy.

**Boosts.** Choose
$$
                          J=1+K(K-1)/2
$$
open intervals $I_l$ with disjoint closures strictly inside $(M,E)$. Every one carries positive energy measure of some vector of the physical actor. Indeed the point lies in the forward cone. Under a boost parallel to its spatial part the transformed time component is $p_0\cosh s+\|\mathbf p\|\sinh s$. For a nonzero timelike point this ranges over $[M,\infty)$, using any spatial ray at rest. For a nonzero null point it ranges over $(0,\infty)$. An inverse image of each open interval is a neighborhood of the given support point for an appropriate boost. The transformation of the diagonal measure under the boosted vector is the pushforward, precisely the use of `placed` in [WilsonMassExclusion](external/yang_mills/ThreeReadings/WilsonMassExclusion.lean). The identities `field_measure` and `carried_measure` send the signal to the chamber attached to that actor.

**From a selected chamber to an unselected word.** In a chamber write $T_0$ for the heat operator at time $1/2$ and $H_0=T_0^4$ for the operator at time two. Its scalar spectral measures on $[0,1]$ use $z=e^{-2p_0}$, by [`laplace`](external/yang_mills/ThreeReadings/WilsonPhaseSpectrum.lean) at the integer multiples of two and uniqueness of moments on $[0,1]$. Write $J_l=(a_l,b_l)$ for the image of $I_l$ in this coordinate. In the selected chamber the projection on $J_l$ is nonzero. Since the planted words have dense linear span, some selected planted word vector $v$ has positive scalar measure there.

We use an elementary polynomial fact twice. Given a finite positive measure $\nu$ on $[0,1]$ with $\nu((a,b))>0$ and $0<a<b<1$, there is a real polynomial $Q$ satisfying
$$
 Q(z)\le \mathbf1_{(a,b)}(z)\quad (z\ge0),\qquad \int Q\,d\nu>0.       \tag{11}
$$
Choose a continuous function supported inside $(a,b)$ positive on a compact subinterval of positive measure. Uniformly approximate it by a real polynomial $v_0$ on $[0,1]$. For a sufficiently close approximation $(z-a)(b-z)v_0(z)^2$ still has positive integral. It is nonpositive on the entire complement, including $z>1$. Divide by a positive constant so its maximum on $[a,b]$ is at most one.

Apply (11) to the selected word. For the same word choose a containing slab and denote its placement on unselected ground vectors by $U$. Write $H_{\rm u},H_{\rm s}$ for $H_0$ in the unselected and selected chambers. For each $n\ge0$ the compression algebra contains an element $B_n$ such that
$$
 \operatorname{Re}\langle x,B_n x\rangle
   =\|T_{0,\rm u}^{2n}Ux\|^2=\langle Ux,H_{\rm u}^{n}Ux\rangle,\qquad
 \operatorname{Re}\chi(B_n)=\langle v,H_{\rm s}^{n}v\rangle .         \tag{12}
$$
Use `square` for the word advanced by $2n$ half units, enlarging the slab at each step. This is iteration of `later` and `move_once` followed by `square_value`, `square_character` and the heat identity at a planted word in [WilsonPhaseTransfer](external/yang_mills/ThreeReadings/WilsonPhaseTransfer.lean). The placement $U$ on the right is the original one for every $n$.

If the unselected projection on $J_l$ were zero, then $-Q(H_{\rm u})\ge0$. By (12), the negative of the real coefficient combination of the $B_n$ would have nonnegative real quadratic form on every ground vector. [`character_pos`](external/yang_mills/ThreeReadings/CharacterTransfer.lean) would give $\langle v,Q(H_{\rm s})v\rangle\le0$, a contradiction. Hence the unselected projection is nonzero. Density now supplies an unselected word $w_l$ whose own scalar spectral measure $\mu_l$ gives $J_l$ positive mass. It may differ from the selected word. Apply (11) again to get $Q_l(z)=\sum_n u_{ln} z^n$ with $\int Q_l\,d\mu_l>0$. No common representing vector for the character is needed.

**Finite marked lower bounds.** For this last word the $n$th moment in $z$ is its raw reading at delay $2n$. Take only the finitely many delays through twice the largest degree of the $Q_l$. The required approximation is [`moment_window`](external/yang_mills/ThreeReadings/WilsonMomentWindow.lean), using [`moment_cut`](external/yang_mills/ThreeReadings/WilsonAutomaticCut.lean). For each word the same matrix works at all its delays and its four-copy norm is bounded. To see the order of operations, the translated pair tests use the same one-plant bump, the fixed repeat uses two copies of the reflected square, and the translation by half the delay takes place before lattice sampling. The cut gives exact finite identities for every fixed finite collection of delays. The [window limit](external/yang_mills/ThreeReadings/WilsonBoxWindows.lean), [raw reading limit](external/yang_mills/ThreeReadings/WilsonLatticeSpectrum.lean) and [fixed-regulator quadrature limit](external/yang_mills/ThreeReadings/WilsonAtomicGlue.lean) give the simultaneous approximation. The width can be taken fixed per word so that the unused lengths in §3 are strictly positive on the tail. Alternatively the algebra of (7)–(8) and the ratio sum applies directly to `read` and `repeatNorm` with the prescribed zero-column convention.

Take the reading accuracy so small that its product with $\sum_n|u_{ln}|$ is below half the positive integral for each $l$. Thus for some $b_*>0$ and $B_*<\infty$, with $B_*>0$, simultaneously for all $l$,
$$
 \sum_{r_{ij}^2\in J_l} w_{ij}^{(l)}
   \ \ge\ \sum_{ij} w_{ij}^{(l)} Q_l(r_{ij}^2)
   \ \ge\ b_*,\qquad B^{(l)}\le B_* .                              \tag{13}
$$
The superscript distinguishes the marked matrices. The absolute spectrum with multiplicities is shared. Multiple eigenvalues cause no difficulty since the test of a pair in (13) depends only on the two absolute levels. For signed spectra only the even readings were used. The global sign in (11) ensures that ratios larger than one do not invalidate the lower bound.

The quantifiers of (13) are eventually in the localization index, then eventually in retained periods, then eventually in retained meshes, then eventually in the quadrature index. Intersect these finitely many tails and fix one sufficiently large localization index. At this point all periods and meshes on the resulting tails have (13) on their quadrature tails. None of these choices involves the test clocks $t,d$ or their coefficients. In particular the moving time $t$ is never used as a delay in an ordered field limit.

## 6. Proof of the bound and a growing-degree extension

Choose $0<\eta\le1/2$ with $2\eta$ smaller than the lowest endpoint of the $I_l$ and $4\eta$ smaller than any gap between their closures. With only one interval omit the latter condition. If $r_{ij}^2\in J_l$ for a positive source, both levels are positive and
$$
                  -\log r_{ij}=\log\lambda_j-\log\lambda_i\in I_l .
$$
If both $|g(\lambda_j)|$ and $|g(\lambda_i)|$ are below $\epsilon_K$, (9) puts these two log levels within $\eta$ of two centers. Their ordered difference must be within $2\eta$ of a **positive** difference of centers. There are at most $K(K-1)/2$ such differences, each able to meet at most one of the $I_l$ within that tolerance. At least one interval is missed. Its index may depend on the fitted coefficients and the spectrum, which is why simultaneous bounds in (13) are necessary.

On the missed interval $r_{ij}>e^{-E}$ and at least one endpoint has modulus of $g$ at least $\epsilon_K$. Sum the two estimates in (8) for that word to get
$$
 b_* e^{-Et/4}\sqrt{\epsilon_K}
                  \le 2B_*\,\mathcal R(t,d;c)^{1/4}.
$$
Taking fourth powers proves (2) for the finite quadratures with
$$
 C_{E,K,p}=\left(\frac{b_*}{2B_*}\right)^4
                   \frac{(2\eta)^{2K}}{(3^K K!)^2},
$$
since $\min(1,2d_1\eta)\ge2\eta h$. At each fixed retained pair on the specified tails, fix any admissible $t,d,c$. Each partition converges to its positive Haar value by [`rectZ_limit` and `haarRect_pos`](external/yang_mills/ThreeReadings/WilsonHaarRect.lean). The same bound holds for (1) at those coefficients. Only now take the infimum. This passes neither a minimizing vector nor a determinant quotient through a singular limit. All constants in the lower bound are independent of the fixed choice, so the conclusion is simultaneous for every admissible clock. This proves (2).

**Repeated or clustered roots.** For equally spaced clocks $d_a=a d_1$, a useful variation allows degree $L$ to grow. Take a real polynomial $f(0)=1$ of degree $L$ and use $g(\lambda)=f(\lambda^{2d_1})$ in (8), with (1) evaluated at the coefficients of $f$. Assume the numbers
$$
                  \frac{\log|\zeta|}{2d_1},\qquad f(\zeta)=0,
$$
lie in at most $K$ intervals of radius $\eta/2$. Their centers can vary arbitrarily. If $\log\lambda$ is outside the corresponding radius-$\eta$ intervals, every factor satisfies
$$
        |1-\lambda^{2d_1}/\zeta|\ge 1-e^{-d_1\eta}.
$$
This uses the reverse triangle inequality and works for complex roots. Thus in §6 one can replace $\epsilon_K$ by $(1-e^{-d_1\eta})^L$ and obtain
$$
 \mathcal R(t,d;c)\ge
 \left(\frac{b_*}{2B_*}\right)^4
                 (1-e^{-d_1\eta})^{2L} e^{-Et}.                    \tag{14}
$$
The case of at most $K$ distinct root moduli needs no cluster-width assumption. More generally the radii may tend to zero on the witnesses. For a rate test take $L=o(t)$ and normalize the residual by $h^{2L}$, since $1-e^{-d_1\eta}\ge h(1-e^{-\eta})$. Then an upper rate $m$ again suffices. This version applies to a proposed polynomial or a constrained infimum. The unrestricted degree-$L$ minimizer need not have the required clustering. There is no assertion here for arbitrary growing numbers of distinct clusters.

## 7. Relation to other tests and limitations

* At $K=1$ formula (4) is exactly $(1-A(t,t+4d_1)^2)/A(t,2P-t)^2$. The numerator is between one and two times $1-A(t,t+4d_1)$. This is the midpoint construction in [Five partitions, §3](WILSON_FIVE_PARTITION_FOLLOWUP.md#3-adjusting-the-short-difference-removes-the-drift-cost) with a clock step chosen to use even traces. The [earlier polynomial argument](WILSON_THREE_TRANSFER_REVIEW.md#4-several-groups-of-energies) separates candidate energies in advance. Here the fitted levels require no mutual separation. Multiple test intervals supplied by boosts prevent a finite list of differences from accounting for all the observed energies. The fourth-moment bound (8) also replaces a growing Schatten norm in the short-ring estimate.
* [Hankel capacity](WILSON_HANKEL_CAPACITY.md) concerns increasing-rank eigenvalue asymptotics of **differences of local moments**. [Local Hankel checks](WILSON_LOCAL_HANKEL.md) test Jacobi coefficients and show how finite order can miss a small gapless component. The [invariant-mass calculation](wilson_swarm/results/continuum-20261231T182938867743Z.md) uses monic norms for a single channel. The [posterior return test](WILSON_ONE_SIDED_RETURN.md) uses a Christoffel minimum at one for a different operator. Formula (1) uses the constant coefficient at zero, ordinary **unmarked partitions** and a time-dependent weight. The large parameter for (2)–(3) is the cylinder time, even with degree held fixed. The [signed vacuum determinant](WILSON_SIGNED_VACUUM_DETERMINANT.md) concerns cancellations in folded signed traces, while (1) is a positive Gram form.
* A finite collection of nearly coincident levels can make the Gram matrix ill-conditioned. The geometric interpretation (4) and the trial-polynomial upper bound avoid an unstable division, but they provide no automatic error control. For example, if approximations to the square roots in (4) have $L^2$ errors at most $\epsilon_a$, an upper bound for the numerator's square root obtained with trial span coefficients $\gamma_a$ must allow an additional $\epsilon_0+\sum_{a=1}^K|\gamma_a|\epsilon_a$. The denominator needs a lower bound. A small determinant seen numerically at one volume is insufficient.
* The hypothesis in (3) is an alternative to the [small rectangular pressure loss](WILSON_RECT_PRESSURE.md). No implication from arbitrary bounded rectangular pressure, one finite matrix, or pointwise positivity to (3) is claimed. The unresolved task is an analytic upper bound for these Wilson integrals on the refining family, or another estimate that excludes the same low invariant masses.
