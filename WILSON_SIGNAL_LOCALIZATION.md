# Excluding rare Wilson signals on boxes up to the tenth-root scale

[Patch information](WILSON_PATCH_INFORMATION.md) · [Refined chart](WILSON_REFINED_CHART.md) · [All-value collar comparison](WILSON_DENSE_BOXES.md) · [Signed energies](WILSON_SLAB_PERIODS.md) · [Root windings](WILSON_LARGE_VOLUME_THERMAL.md)

The [color cancellation refinement](WILSON_COLOR_CANCELLATION.md) removes the period condition for a single cell of an even rectangle and improves the squared error in the estimates here.

## 1. Result and assumptions

A small mean information need not exclude the normalized indicator of an extremely rare event. We give a variance-relative estimate on the ordinary four-dimensional isotropic periodic $SU(2)$ Wilson cube of side $n\ge 2b$ in ticks, action $b\sum_f (1-\operatorname{Re}U_f)$ in unit quaternions and probability Haar on positive links. The proof uses the [uniform inward and outward collar bounds](WILSON_VARIABLE_COLLAR.md) as in the earlier box comparisons. The new estimate is an exponential moment for the **central** harmonic field and the size of its tree primitive. We obtain it by repeating a gauge-invariant mark under reflection and retaining order $\log b$ cells when shortening the periods.

Use a closed box $Q=[0,L]^4$ translated anywhere, with $L$ divisible by 16. Let $X$ be every link in its central core $[-a,a]^4$ in coordinates relative to the center, $a\ge1$ integral. Let $\mathcal E$ be all links outside the interior of $Q$, including its boundary. All results for smaller records follow by projection. Put
$$
       \lambda=L^5/\sqrt b,\qquad \delta=(a+1)^4/L^4 .
$$
Take $L$ sufficiently large, $b\le L^{20}$ and $\lambda,\delta$ sufficiently small. Assume either of the following.

* $n/L$ is an even integer.
* The ordinary log partition with the infinite-volume bulk removed is bounded above on rectangles with every side in $[n/2,2n]$, uniformly along refinement at the common coefficient. This is the comparable-size consequence of the [one-reference input A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) when available at a side below $n/2$.

Then, writing $\mu$ for the law of $X$, the estimate is
$$
  \boxed{\displaystyle
      \mathbb E\chi^2(\mathcal L(X\mid\mathcal E)\Vert\mu)
                          \le C(\lambda^2+\delta^2).}                \tag{1}
$$
Here $\chi^2(P\Vert Q)=\int(dP/dQ-1)^2dQ$. In the second case constants may depend on the compact pressure bound. For every centered square-integrable $F(X)$ the fraction of its variance predictable by $\mathcal E$ is therefore at most the right side of (1).

Suppose the links used by $F$ lie in a time slab of width $w$, with $n-2w\ge16L$. For the positive touching reflected measure on signed tick energies $E=E_i-E_j$, and $\theta\ge0$,
$$
  \boxed{\displaystyle
   \nu_F(E\le\theta)\le C e^{8L\theta}
                 (\lambda^2+\delta^2)\operatorname{Var} F .}        \tag{2}
$$
There is no bound on either absolute energy of the pair and no sup norm assumption on $F$. In particular with $n\theta=O(1)$ and
$$
          L\asymp ((a+1)^8 b)^{1/18},
$$
the bound on the fraction is $O(((a+1)^{10}/b)^{4/9})$ for $a=o(b^{1/10})$. Rounding to a multiple of 16 suffices under the second assumption. The first needs a divisor at the indicated scale, for example dyadic sides and cell lengths. Even at the smaller scales this is a different use of the Wilson dynamics from the [stationary exclusion](WILSON_RARE_BAND.md), which controls rare readings in absolute low states by weighting with those states.

[Section 7](#7-arbitrary-joint-readings-on-many-separated-cores) gives the joint version for arbitrarily located separated cores. At bounded radii this excludes every joint reading on $o(b^{4/9})$ cores spaced by at least $6L$ for $L\asymp b^{1/18}$, with either $n/(4L)$ even or the compact pressure assumption. No estimate on the full infrared spectrum follows.

## 2. A local mark and the required moment

Write $H_Q=\sum_{f\subset Q}(1-\operatorname{Re}U_f)$ and let $W$ denote the boundary links. Use the boundary tree joined to the interior forest from [the tree construction](WILSON_HARMONIC_TAIL.md#2-a-tree-estimate-with-a-square-root-loss), including a coordinate tree of the central core. Root paths are monotone. A link of $Q$ is interior when its three transverse coordinates are strictly interior. The scaled principal link logs $x$ in this tree gauge have the additive decomposition
$$
 dx=r+z,\qquad r=(1-\Pi)dx,\qquad
 x=x_*+Yz,\qquad x_*=\mathcal T r .
$$
Here $d$ is curl, $\Pi$ projects onto the Dirichlet curl space $\mathcal D$ of zero-boundary edge fields, $\mathcal T$ takes any exact curl in the box to its unique tree-zero primitive and $Y=\mathcal T|_{\mathcal D}$. All three colors use the same maps. Each scalar row of $\mathcal T$ has Euclidean norm at most $C\sqrt L$ on the exact curls by the tree estimate. This uses no restriction $a\le L^{1/4}$ and we will not use an operator bound for $Y$ in the counting two-norm. The boundary logs are fixed by $W$ alone and changing the interior logs adds a Dirichlet curl. Thus $r,x_*$ depend only on $W$.

Let $M$ keep faces based in $[L/4,3L/4)^4$, and define
$$
 U(x)=L^{-3/2}\|x\|_{\ell^4},\qquad
 A(W)=\|Mr\|_2^2+U(x_*)^2 .
$$
The norms are invariant under the residual common color rotation. At a cut locus of the principal log define the log of $-1$ as zero for the mark, in order to have exact equivariance everywhere. No cut locus occurs on the small-action charts. For a sufficiently large fixed constant $K_0$, call a boundary admissible if
$$
         b B(W)\le K_0 L^4,\qquad B(W)=\min_{U|_{\partial Q}=W}H_Q .
$$
We will show
$$
       \boxed{\displaystyle
       \mathbb E\,[\mathbf1_{\rm adm}\exp(c A(W))]\le C .}          \tag{3}
$$
This is stronger than an expectation bound on the central energy. The exponent is independent of the mesh, even at the largest permitted $\lambda$.

The [marked moment (5)](WILSON_BOX_SIGNALS.md#3-upper-density) gives $\Pr(\mathrm{adm}^c)\le e^{-cL^4}$ by taking $K_0$ large, since $B\le H_Q$. On an admissible boundary the [Dirichlet integral bounds (7)](WILSON_DENSE_BOXES.md#4-conditional-densities) give
$$
       \Pr(bH_Q>K_1 L^4\mid W)\le e^{-cL^4}
$$
for a larger fixed $K_1$. Indeed the upper tail is bounded by $e^{-K_1 L^4/2}Z_W(b/2)/Z_W(b)$ and the ratio is at most $\exp(C_{K_0}L^4)$. Consequently it suffices to bound the mean of the following nonnegative gauge-invariant mark in a single closed cell,
$$
                 B_0=\mathbf1_{\{bH_Q\le K_1 L^4\}}e^{cA(W)} .     \tag{4}
$$

## 3. Reflection and pinning with the mark present

Normalize the kinetic integral out as in [the periodic comparison](WILSON_LARGE_VOLUME_THERMAL.md). For a rectangle use $\mathcal Z$ for this partition with the infinite-volume log pressure per site $f_b$ also subtracted. Thus $\mathcal Z\ge1$ by monotonicity in the side lengths. We use the lower bound
$$
                   f_b\ge -3 I-\widetilde O(1/b) ,
$$
where $I$ is the integral of the log four-dimensional scalar Laplacian symbol and a tilde allows fixed log powers. This is the lower-integral direction of [§§4–6 there](WILSON_LARGE_VOLUME_THERMAL.md#4-lower-bound-on-the-actual-torus), also used in [the patch argument](WILSON_PATCH_INFORMATION.md#2-mean-energy-in-the-actual-torus). It needs no short-period upper hypothesis.

Let $k$ be the smallest even integer at least $(\log b)^{1/4}$, $t=kL$, and $\mathcal Z_t^\#$ the partition on the side-$t$ four-torus with (4) repeated in every cell by alternating reflections on each axis. Then
$$
                  \mathbb E B_0\le C(\mathcal Z_t^\#)^{1/k^4}.      \tag{5}
$$
Here are details of the geometry. If $m=n/L$ is even, use the usual row Hölder inequality separately in each direction, with one marked row and $m-1$ unmarked rows. All previously generated copies are in a single row in an unprocessed direction. This gives the $m^{-4}$ power of the normalized repeated partition. Drop its denominator in bulk units. Shorten each repeated axis from $m$ cells to $k\le m$ cells by
$$
          \operatorname{Tr}(JJ^*)^{m/2}
            \le [\operatorname{Tr}(JJ^*)^{k/2}]^{m/k}
$$
where the trace on each side is of the indicated power. The row transfer $J$ includes every repeated insertion in its row. This proves (5). Marks may use the two closed end cuts of a row. Wilson weights are split in halves at those cuts and marked operators are multiplied by integration over the common endpoints. In particular an indicator on a boundary need not be smeared or shifted.

In the second case instead take $m=2\lfloor n/(2L)\rfloor$. The one-row formula [D35](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md#2-reflect-entire-occupied-rows-before-shortening-periods) uses the unmarked trace at time $(n-L)/(1-1/m)$ and repeats the marked row on the axis of length $mL$. All unmarked normalizers, including the repeated one before the next axis is processed, have bounded log by assumption and convexity at noninteger time. The original denominator is at least one. Hence a bounded factor per axis suffices, followed by the same shortening. The constants in (5) do not depend on the magnitude of the bounded mark.

**Four pinned root windings.** On this smaller torus the product mark has reflection symmetry in each seam through the root $o=0$. The integral with the mark is bounded by $C b^6$ times its restriction to the four simultaneous events that the straight root holonomies have angles at most $b^{-1/2}$. To verify this extension of [the root-loop comparison (2)](WILSON_LARGE_VOLUME_THERMAL.md#2-four-root-loops), use any one direction as time and take temporal gauge up to the closing links. The product in the first $k/2$ rows is reflected exactly into the second half, so before integrating the closing rotations the full unprojected transfer is $D D^*$ for the marked half-transfer $D$. Gauge invariance of each cell implies that $D$ commutes with simultaneous site rotations of its end cuts, since these extend constantly through time. Closing rotations at all sites but $o$ integrate to a commuting projection $\Pi'$. Earlier winding restrictions in the other axes give a nonnegative multiplication $J_0$ on the time-zero cut, invariant under all these site rotations. The Haar density of the remaining rotation $g$ is proportional to
$$
   \operatorname{Tr}(J_0 DD^* \Pi' R_g)
           =\operatorname{Tr}(\Pi' D^* J_0 D\Pi' R_g).
$$
This is a positive-type function of $g$ by positivity of the trace-class factor, and is nonnegative by its integral representation. Convolve the indicator of the half-radius ball with its inverse, dividing by its volume. This minorizes the desired indicator and has constant coefficient at least $c b^{-3/2}$ and positive Fourier matrices. Its integral against the density is at least that constant times the total integral, by decomposing the unitary representation or by averaging the product of two translates. Iterate for the four directions. This argument uses reflection of the entire array of marks. An isolated arbitrary mark would not give $DD^*$.

## 4. Bounding the repeated integral

On the support of the repeated product every cell has $bH_Q\le K_1 L^4$, so the full scaled action is at most $K_1 t^4$, since each face occurs at least once. With the four root restrictions the field has a periodic gauge with all scaled edge logs bounded by $C t^{5/2}$. Indeed use paths from the root in coordinate order on representatives $[0,t-1]^4$. A nonwrapping chord closes by two such paths. For a wrapping edge, lift to $[0,t]^4$ and compare the path through that edge with the full straight root winding followed by the translated path to the head. They have identical lifted endpoints. The resulting closed word in the lifted box is made of a bounded number of monotone segments. The [loop contraction estimate (2)](WILSON_HARMONIC_TAIL.md#2-a-tree-estimate-with-a-square-root-loss) bounds its chord by $C\sqrt t$ times the two-norm of face chords, which in scaled units is $O(t^2)$ including the bounded multiplicities of boundary lifts. Add back the root winding chord at cost at most one in scaled units. This proves the stated bound.

Use the periodic co-closed chart of [the small-torus comparison, §3](WILSON_LARGE_VOLUME_THERMAL.md#3-upper-bound-on-a-small-periodic-torus). For clarity, its smallness parameters and action estimate here differ from the polylogarithmic tube used there. Write $\nabla$ for the periodic gradient, $d$ for curl and $\Delta$ for the scalar Laplacian. The initial unscaled log radius $r_0=Ct^{5/2}/\sqrt b$ satisfies $t r_0\log(2t)=o(1)$. The inverse gradient $\Delta^+\nabla^*$ has sup norm $O(t)$ and its gradient $O(\log(2t))$ as in that chart. Solve for a mean-zero site log $h$ by subtracting this inverse gradient applied to the initial log plus the nonlinear gauge error. In the norm $\max(\|h\|_\infty/t,\|\nabla h\|_\infty/\log(2t))$ on a fixed multiple of the radius $r_0$, the map has Lipschitz constant $O(t r_0\log(2t))$. Indeed the error in the transformed log after subtracting its linear part has differential along a common site increment bounded by a constant times the sum of the input-link size and the site difference, and along a site difference by a constant times the total input size. This follows by Taylor expansion and exact cancellation of equal endpoint rotations on an identity link. Thus the chart covers the required configurations, with co-closed scaled logs
$$
       y=l+Y',\qquad \nabla^*Y'=0,\quad \sum_xY'(x)=0,\qquad
       M_0=1+\|y\|_\infty\le C t^{5/2}\log(2t).
$$
Here $l$ is constant in each direction. One site rotation can be fixed by conjugating the slice. The winding restriction implies
$$
                       M_0\le C(1+\|Y'\|_\infty).
$$
Replace the $t$ logs along a straight root loop by their common constant part. Telescoping the products costs $Ct\|Y'\|_\infty/\sqrt b$ in chord distance and $t|l_i|/\sqrt b=o(1)$, proving the claim.

The chart area formula upper bound has the same zero-field factor as (5) of that comparison. The determinant and Haar corrections cost at most $C t^4 M_0^2/b$ in log. Indeed the projected infinitesimal gauge map annihilates constants exactly by conjugation invariance of the slice. In mean-zero columns normalized by $\Delta^{-1/2}$ its perturbation has operator norm $O(tM_0/\sqrt b)=o(1)$ and squared Hilbert–Schmidt norm $O(t^4 M_0^2/b)$ by the bounded diagonal of $\Delta^+$. The first-order trace vanishes since its color matrices are skew. The quadratic remainder in the trace costs $O(t^4 M_0^2/b)$ by the same row estimate and Cauchy–Schwarz. This justifies using that determinant bound on the larger tube. The scaled actual face chords in this gauge, as quaternion vectors, differ from $dy$ by at most $C t^2 M_0^2/\sqrt b$ in two-norm. The actual norm is $O(t^2)$, so the action differs from $\|dy\|^2/2$ by at most
$$
              C(t^4/\sqrt b+t^4 M_0^2/b) M_0^2=o(1) M_0^2 .
$$
Here $t=kL$, $b\ge L^{10}$ and $k=O((\log L)^{1/4})$.

It remains to bound the marks in this integral. Under the free Gaussian for $Y'$ with density proportional to $\exp(-\|dY'\|^2/2)$ on the indicated slice, $Z=dY'$ is standard on the periodic curl range. For one cell, use coordinates pulled back under its assigned reflection, and write $Z_Q$ for the restricted additive curl. Put
$$
         x^{\rm lin}=\mathcal T Z_Q,\qquad
         A_Q^{\rm lin}=\|M(1-\Pi) Z_Q\|^2+
                    U(\mathcal T(1-\Pi) Z_Q)^2+U(x^{\rm lin})^2 .
$$
We have
$$
  \mathbb E_{\rm free}\exp\!\left(c_1\sum_Q A_Q^{\rm lin}\right)
                  \le \exp(Ck^4) .                                \tag{6}
$$
Indeed the projection of the periodic Gaussian onto the Dirichlet subspace is standard on it, by zero extension of the primitives. Each face has periodic projection diagonal $(1-t^{-4})/2$ per color by symmetry and Fourier rank. By [the central trace estimate (6)](WILSON_PATCH_INFORMATION.md#3-the-dirichlet-curl-supplies-all-but-bounded-interior-energy), subtracting the Dirichlet diagonal on the central half leaves total trace $O(1)$. Thus the first term has bounded expectation. For either primitive the row bound $C\sqrt L$ gives fourth moments $O(L^2)$ on $O(L^4)$ edges, hence bounded expectation of $U^2$. Also $U\circ\mathcal T$ is Lipschitz with absolute constant on exact curls by the same row bound. The square root of $\sum_Q A_Q^{\rm lin}$ has bounded Lipschitz constant in the global Gaussian curl since cell multiplicity is bounded. Its mean is at most $C k^2$. Gaussian concentration, for instance [the rotation proof (5)](WILSON_POLYNOMIAL_BOXES.md#2-conditional-coordinates-and-gaussian-estimates), proves (6). No independence between the cells was assumed.

**Comparison on the actual group.** The local tree log on an edge is the log of a loop with at most $CL$ terms. Its first-order term in $y$ is $x^{\rm lin}$, since the constant part has zero circulation on a contractible loop. Taylor expansion of the product and principal log, with $LM_0/\sqrt b=o(1)$, gives
$$
        U(x)\le U(x^{\rm lin})+ C L^{3/2}M_0^2/\sqrt b .            \tag{7}
$$
For the curl comparison use the actual plaquettes to avoid taking a derivative of the edge error in (7). Their rotations to the local tree frame differ from a common rotation by $O(LM_0/\sqrt b)$ in operator norm. Indeed the transport paths have length $O(L)$, and one can align the frames at the root. When pulling back a reflected cell, choose the plaquette words starting at the corresponding local base points, reversing the oriented edges as required. Their additive terms are exactly the pulled-back signed curls, and their chord norms are unchanged. With the common rotation removed, the scaled chord vector on this cell has norm at most $C L^2$. Expanding in both frames gives
$$
       \|dx-Z_Q\|_2
             \le C b^{-1/2}
                    [L^3 U(x)^2+L^3 M_0+L^2 M_0^2] .
$$
The first term is the two-norm of the facewise quadratic errors in the tree frame, by bounded face incidence. On the support of the mark $U(x)\le C L^2$ by the tree bound for group chords. Squaring, the first term costs at most $C\lambda^2 U(x)^2$. The map from the curl to the two norms in $A(W)$ is Lipschitz as in (6), so (7) yields
$$
       \sum_Q A(W_Q)\le C\sum_Q A_Q^{\rm lin}+o(1)M_0^2 .
$$
Indeed the coefficient of $M_0^2$ in the error is bounded by $Ck^4[L^6+(L^3+L^4) M_0^2]/b=o(1)$ on the tube. This is where the action restriction in each closed cell is useful.

Now take $c$ in (4) small enough for Cauchy–Schwarz and (6). The exponential of the remaining $o(1)M_0^2$ error has Gaussian expectation at most polynomial in $t$ by the winding bound and the bounded one-edge Gaussian variance of $Y'$ (bound the exponential of the maximum by the sum over edges). This uses the winding bound before discarding the tube restriction. The 12 constant-mode coordinates have polynomial volume. In the nonconstant directions the free Gaussian integral and the zero-field determinant, including kinetic normalization, give $\exp[-3\log\det'\Delta+O(\log b)]$ by the factor calculation of [§3 of the periodic comparison](WILSON_LARGE_VOLUME_THERMAL.md#3-upper-bound-on-a-small-periodic-torus). In detail the Gaussian contributes $(2\pi)^{9(t^4-1)/2}(\det'\Delta)^{-9/2}$ in scaled coordinates, the rooted gradient volume is $(\det'\Delta/t^4)^{3/2}$ and the remaining powers of $b$, the group volume and $2\pi$ cancel up to polynomial factors and $\exp(O(t^4/b))$. Also $\log\det'\Delta=t^4 I+O(\log t)$ by its [periodic sum formulas (7)–(8)](WILSON_LARGE_VOLUME_THERMAL.md#5-periodic-sums), using $t$ in all four directions. With the bulk lower bound and the root pinning cost this proves
$$
                \log \mathcal Z_t^\#\le C(k^4+\log b) .
$$
In particular $t^4\widetilde O(1/b)=o(1)$ here. Since $\log b\le k^4$, (5) and the conditional lower bound for the indicator in (4) prove (3).

## 5. Comparing all conditional outputs on a common ball

On admissible boundaries $\|r\|\le C L^2$ by applying the tree bound and Taylor expansion to a minimizer with the given boundary. In detail, $bH_Q\le K_0 L^4$ implies $\|x\|_\infty\le C L^{5/2}$ in that frame and $\|dx\|\le C L^2+C L^7/\sqrt b\le C' L^2$. The same estimate, with a different constant, holds at the cutoff $K_1$ in (4). The boundary frame can be fixed using boundary links alone. Undoing the interior forest gauge then restores independent Haar rotations at all strictly interior vertices, independently of the gauge-fixed field, by the triangular change of variables in [the chart construction](WILSON_HARMONIC_TAIL.md#3-the-uniform-chart-and-the-conditional-integral).

By the [localized translation (16)](WILSON_HARMONIC_TAIL.md#6-harmonicity-and-a-localized-gaussian-translation) with the harmonic interior estimate applied on the central half, there is $v=v_W\in\mathcal D$ with
$$
               (Yv)|_X=x_*|_X,\qquad
               \|v\|^2\le C\delta\,\|Mr\|^2 .                     \tag{8}
$$
Indeed $r$ is closed and co-closed away from the boundary. On a neighborhood twice the core size its sup norm is at most $CL^{-2}\|Mr\|$ by the nested interior estimate. Cutting off a coordinate primitive of $r$ there costs at most $C(a+1)^4 L^{-4}\|Mr\|^2$ in squared curl. The two resulting tree primitives agree on the entire core by its tree and equality of the curls. This construction works for $\delta$ sufficiently small.

Use $h=z+v$. For all admissible boundaries there is now one common ball $\mathcal C=\{\|h\|\le K L^2\}$ such that the conditional mass outside this chart is at most $e^{-cL^4}$. Indeed choose $K$ so the chart includes the entire event $bH_Q\le K_1L^4$, by the estimates above. Conversely the affine logs $x=x_*+Y(h-v)$ on this whole ball have sup norm at most $C_K L^{5/2}$ by the tree bound, so the chart is injective in the free links for large $L$. The ball is invariant under common color rotations. The reading on the chart is obtained from $Yh$ on the core by linkwise exponentiation with scale $1/\sqrt b$ and the common kernel of independent Haar vertex rotations. In particular that kernel uses no boundary parameter.

Write $\gamma$ for standard Gaussian on $\mathcal D$. By the affine Jacobian and log Haar formula [in the refined chart](WILSON_REFINED_CHART.md#3-relative-chart-error-and-the-boundary-energy-tail), the normalized law on the ball has density proportional to
$$
  \mathbf1_{\mathcal C}\exp(\langle h,v\rangle+G_W(h-v)),\qquad
  G_W(z)=-\langle r+z,R(x)\rangle-\tfrac12\|R(x)\|^2+J(x)
$$
relative to $\gamma$. Here $R(x)=\sqrt b(U_f(x)-1)_f-dx$ and $J$ is the log Haar correction on free links, with constants independent of $h$ omitted. Put $U_0(h)=U(Yh)$, so $\int e^{c_2 U_0^2}d\gamma\le C$ by the row argument in (6). The uniform estimate needed here is
$$
          |G_W(h-v)|\le C_K\lambda\,[A(W)+U_0(h)^2]
                        \qquad(h\in\mathcal C).                   \tag{9}
$$
Indeed $\|R(x)\|\le CL^3 U(x)^2/\sqrt b$, $|J(x)|\le CL^5 U(x)^2/b$ and $U(x)\le C_KL^2$. For the cross term use $\|r+z\|\le C_K L^2$. Finally $U(x)\le U(x_*)+U_0(h)+C\|v\|$ by the row bound, so (8) gives (9). We use an absolute log bound on the common ball, with its **boundary-dependent** size retained for averaging.

**Eliminating the term linear in $v$.** Set $g_W=\mathbf1_{\mathcal C}\exp(\langle h,v\rangle+G_W(h-v))$, $N_W=\int g_W d\gamma$ and $\rho_W=g_W/N_W$. Replace $\rho_W$ by its average $\bar\rho_W$ over conjugating $h$ by $1,\mathbf i,\mathbf j,\mathbf k$. This does not alter the core law after restoring vertex rotations, since $Y$ acts identically on each color. The sum of the four rotations on imaginary quaternions is zero. Put $\sigma=\lambda+\delta$, $A=A(W)$. We claim
$$
 \begin{aligned}
 \|\bar\rho_W-\mathbf1_{\mathcal C}\|_{L^4(\gamma)}
    &\le C e^{C\sigma A}
            [\sigma(1+A)+e^{-cL^4}],\\
 \|1/\bar\rho_W\|_{L^2(\mathcal C,\gamma)}
    &\le C e^{C\sigma A}.                                        \tag{10}
 \end{aligned}
$$
In the second norm the reciprocal is used only on the ball.

Here are the normalization details. For $V=\langle h,v\rangle$ the Gaussian exponential formula and (8) give $\|e^{\pm V}\|_p\le e^{C_p\delta A}$ and $\|V\|_p\le C_p\sqrt{\delta A}$ at fixed orders. From (9) and the bound on $U_0$, the $L^p$ norms of $e^{\pm G_W}$ on the ball are at most $C_p e^{C_p\lambda A}$ for any fixed list of needed orders, taking $\lambda$ sufficiently small. There $\|G_W\|_p\le C_p\lambda(1+A)$. Consequently $N_W$ and $1/N_W$ are at most $C e^{C\sigma A}$ by Hölder and Cauchy–Schwarz on the ball, whose Gaussian mass is at least half. On the ball,
$$
   |e^{V+G_W}-1-V|
        \le e^V |G_W|(1+e^{G_W})+C V^2(1+e^V).
$$
Its fourth norm is at most $C e^{C\sigma A}\sigma(1+A)$ by the same estimates. Averaging the four rotations kills $V$ pointwise. Integrating also gives $|N_W-1|\le C e^{C\sigma A}\sigma(1+A)+e^{-cL^4}$ by the Gaussian tail. Division proves the first line of (10). The reciprocal follows from convexity of the reciprocal under averaging and the negative exponential bounds.

For any two admissible boundaries $W,W'$ one can thus compare their normalized core laws on the chart. Indeed, with $A'=A(W')$, their likelihood second moment is bounded above by
$$
 \begin{aligned}
 \int_{\mathcal C}\frac{\bar\rho_W^2}{\bar\rho_{W'}}\,d\gamma
 &=1+\int_{\mathcal C}
               \frac{(\bar\rho_W-\bar\rho_{W'})^2}{\bar\rho_{W'}}\,d\gamma\\
 &\le 1+C e^{C\sigma(A+A')}
               [\sigma^2(1+A+A')^2+e^{-cL^4}].                    \tag{11}
 \end{aligned}
$$
The first comparison is conditional Jensen through the common output kernel. The estimate uses Hölder and (10). This argument permits large exceptional values of $A$ up to the admissible cutoff.

## 6. Removing all cutoffs and passing to the signed band

Let $P_W$ be the whole conditional core law. Split it into the subprobability $P_W^0$ on the common chart for admissible $W$ (zero otherwise) and $P_W^1=P_W-P_W^0$. Thus $\mathbb E P_W^1(1)\le e^{-cL^4}$. Write $f_j=dP_W^j/d\mu$ and $f=f_0+f_1$. These densities exist by positivity of the original finite-lattice Wilson density.

For the denominator $\mu$ retain only its mixture of normalized chart laws over admissible $W'$, with prefactor at least $(1-e^{-cL^4})\Pr(\mathrm{adm})$. Apply convexity of the reciprocal in the denominator of (11), and average over independent $W,W'$. The subprobability multiplier of the numerator is at most one. By (3), choosing $\sigma$ sufficiently small,
$$
                 \mathbb E\int f_0^2d\mu
                       \le 1+C\sigma^2+C e^{-cL^4} .
$$
For the discarded part use the all-value bound
$$
                    \mathbb E\int f^3d\mu\le \exp(C(a+8)^4).       \tag{12}
$$
Specifically use [the conditional density argument (6)](WILSON_DENSE_BOXES.md#4-conditional-densities) with $\tau=1/20$ and the single enlarged core of radius $K_\tau(a+8)$ strictly inside $Q$. This holds for $\delta$ sufficiently small. That argument up through (6) only needs room for the fixed enlargement, the collar estimates, the elementary Dirichlet integral and the marked-face moment. The distance restriction involving $b^{1/29}$ in that note is used for its subsequent Hellinger estimate, which we do not invoke. To spell out (12), the tree factors cancel, and the ratio of the cubed conditional tuple density to the squared marginal density against scaled chord Haar is at most
$$
     \exp(C(a+8)^4)\,Y_{\mathcal E}^3
                     \exp(-(1-5\tau)\mathcal A).
$$
Here $\mathcal A$ is the scaled minimum cost for the core tuple in that enlargement. The boundary factor $Y_{\mathcal E}$ has third moment at most $\exp(C(a+8)^4)$ since $3\tau<1$. The [open-core integral (5)](WILSON_DENSE_BOXES.md#3-an-open-box-integral-with-one-factor-per-chord) bounds the remaining integral by the same order.

Since $0\le f_1\le f$, Cauchy–Schwarz gives
$$
 \mathbb E\int f_1^2d\mu
       \le\big(\mathbb E P_W^1(1)\big)^{1/2}
                   \big(\mathbb E\int f^3d\mu\big)^{1/2}
       \le e^{-c'L^4}
$$
by reducing the allowed $\delta$ once more. The triangle inequality and $\mathbb E\int f\,d\mu=1$ give (1), since $\sigma^2\le2(\lambda^2+\delta^2)$ and $\delta^2\ge L^{-8}$.

Finally reflect the reading with $8L$ free ticks, leaving at least $8L$ on the other side. For a nonconstant reading the translated and reflected containing boxes are disjoint with room between them, since each core has a used vertex in the slab and the box side is $L$. Freeze the exterior of both interiors. The two cores are then conditionally independent by the local Wilson action. Each conditional expectation has squared norm at most $C(\lambda^2+\delta^2)\operatorname{Var} F$ by (1) and conditional Jensen. Apply Cauchy–Schwarz to their product and use the [positive reflected pairing](WILSON_DENSE_BOXES.md#6-separated-copies-and-the-signed-band) $\int e^{-8L E}d\nu_F$. This proves (2), first for bounded readings and then by truncation.

Thus even a singular dependence on an entire core, with no bound on the number or order of local functions, cannot retain a fixed fraction of variance in this band at the indicated scale. A delocalized mode can still have small overlaps with each such record individually.

## 7. Arbitrary joint readings on many separated cores

The exponential moment also permits a sum of squared errors for separated records. Use a common cell side $L$ and the same assumptions as §1, requiring $n/(4L)$ even if using the exact tiling option. Take $N$ core centers separated by at least $6L$ in periodic sup distance, with radii $a_i\ge1$, $\delta_i=(a_i+1)^4/L^4$ uniformly sufficiently small. No alignment of the centers is required. Use the joint record of all positive links in all cores, with marginal $\mu$, and for $\mathcal E$ use the joint exterior of the corresponding side-$L$ boxes, including all their boundary links. Then
$$
 \boxed{\displaystyle
 \mathbb E\chi^2(\mathcal L(X\mid\mathcal E)\Vert\mu)
             \le \exp\!\left(C\sum_{i=1}^N(\lambda^2+\delta_i^2)\right)-1 .}   \tag{13}
$$
For every centered square-integrable joint reading using a slab as in (2), the signed-band fraction is bounded by $e^{8L\theta}$ times this right side. For bounded radii, $L\asymp b^{1/18}$ and $n\theta=O(1)$ this excludes all such readings on $o(b^{4/9})$ separated cores. The function can change with the cutoff, with no restriction on how the cores interact in it.

### Simultaneous moments

Write $A_i=A(W_i)$ and $D_i$ for the admissibility event of its boundary. For every subset $S$ of indices and a sufficiently small absolute $\eta>0$ we have
$$
            \mathbb E\prod_{i\in S}\mathbf1_{D_i} e^{\eta A_i}
                            \le C^{|S|}.                           \tag{14}
$$
For this purpose use the mark (4) at each selected center, with a smaller exponent if necessary. Given the joint exterior the interiors are independent. On admissible boundaries the conditional probability of the indicator in (4) is at least $1/2$, so it suffices to bound the product moment of the marks.

Use cells of side $4L$ for the reflection argument. In each coordinate take $m=2\lfloor n/(8L)\rfloor$ such intervals and leave the remaining gap of length less than $8L$. A finite list of grids suffices to fit each side-$L$ box inside one cell of some grid. In one coordinate try the four origins $0,2L,\lfloor n/2\rfloor,\lfloor n/2\rfloor+2L$. One of the first and third origins is at cyclic distance at least $n/8$ from the center coordinate. Its pair of origins, differing by $2L$, avoids the residual gap, and one puts that coordinate at least $L$ from all cell boundaries. Use all $4^4$ product choices, assigning each box to one of the grids. Each cell has at most one center by the separation. Hölder across the bounded number of groups costs only a fixed factor in the required moment exponent.

Within one grid use row Hölder in all four axes, allowing any number $j$ of occupied rows. For exact tilings the normalized bound has no prefactor. Otherwise for $0<j<m$ the unmarked trace length is
$$
                       (n-4Lj)/(1-j/m)\in[n,3n] .
$$
The compact bound extends to $3n$ for this time by monotonicity of the power-sum norm, keeping the other sides between $n/2$ and $n$. When $j=m$, use the operator norm for the residual gap power, bounded by the $n$-tick trace to the power $(n-4Lm)/n$. Thus each nonempty row comparison costs at most a constant. Each child partition is raised to $1/m$, and contains just the array in that row replicated by alternating reflections. In an unprocessed coordinate the positions remain unchanged. After four steps there is one leaf per originally occupied cell, with just its individual mark repeated by reflection to the entire grid and exponent $1/m^4$. There are at most four nonempty ancestor comparisons per leaf. This proves a prefactor at most $C^{|S|}$. Drop the bulk-normalized denominators at the leaves. Shorten each leaf to $k$ cells per side as in (5).

The leaf now has side $t=4kL$, with one side-$L$ mark in each cell, at any allowed offset. The proof of §4 still gives $\mathcal Z_t^\#\le \exp(C k^4)$, with one correction for the space left uncovered. The support of the product only bounds the action in the marked subboxes. On that support $A_i\le C L^4$ by the group tree estimate, Taylor expansion to bound $\|dx\|\le CL^2$, and the row bound for $\mathcal T$. Discard configurations with total scaled action above $C_* t^4\log b$ at an additive cost at most one in the bulk-normalized partition, choosing $C_*$ large. Indeed the product mark is bounded by $\exp(Ct^4)$, the two scalar normalizations together are at most $\exp(Ct^4\log b)$ by the kinetic integral and bulk lower bound, and the original Haar measure is a probability. Apply this cutoff **after** pinning the four loops. On the remainder the scaled periodic tree bound acquires a factor $\sqrt{\log b}$ and $M_0\le Ct^{5/2}\log^2(2t)$. All contraction and determinant estimates still hold. In the action error the term $t^4/\sqrt b$ acquires a factor $\sqrt{\log b}$ and the coefficient of $M_0^2$ still tends to zero. The estimates on each marked box use the original $bH_Q\le K_1 L^4$ there. The restriction maps to the marked boxes have bounded multiplicity and the same periodic diagonal estimate holds, so (6) and (7) apply without any offset cost. The pinning factor is polynomial in $b$ and $k^4\ge\log b$ as before. This proves the leaf bound and (14).

### Paying for exceptional data on the affected subset only

For two independent copies of the entire boundary list, write $P_i,P_i'$ for the two conditional core laws at coordinate $i$. Dependence across coordinates within either boundary list is allowed. For the second moment of their likelihoods put
$$
          J_i=\int (dP_i/dP_i')^2\,dP_i',\qquad
          \sigma_i=\lambda+\delta_i .
$$
We will use a nonnegative bound
$$
 J_i\le 1+C\sigma_i^2 B_i+R_i,\qquad
 B_i=\mathbf1_{D_i\cap D_i'} e^{\eta(A_i+A_i')/4},\qquad
 \mathbb E\prod_{i\in S} R_i^2\le e^{-cL^4|S|}                     \tag{15}
$$
for all $S$, with $\eta$ as in (14).

To prove it first observe the pointwise estimate
$$
       \int(dP_i/dP_i')^3 dP_i'
            \le e^{C(a_i+8)^4}\,Y_i^3 (Y_i')^2=:T_i .
$$
It follows just as in (12), using the conditional lower bound also for the denominator. Here $Y_i=\mathbb E[e^{\tau b B_i^{\rm min}}\mid\mathcal E]$ uses the minimum price on the **smaller fixed enlargement** of radius $K_\tau(a_i+8)$ with its boundary fixed. Choose $\tau=1/100$ throughout this section. For every $S$,
$$
               \mathbb E\prod_{i\in S} T_i^2
                   \le \exp(C\sum_{i\in S}(a_i+8)^4).
$$
Indeed given $\mathcal E$ the side-$L$ interiors are independent. Thus the product of the $Y_i$ is the conditional expectation of the product and powers up to six are bounded by Jensen and the joint marked-face moment since $6\tau<1$. Use independence of the two boundary lists. Likewise, for every $S$ the probability that each $i\in S$ has at least one inadmissible boundary is at most $\exp(-c L^4|S|)$, by choosing which copy fails at each index, applying the joint marked-face moment to disjoint boxes and taking $K_0$ large.

Write $J_i-1$ as the integral of the squared difference of the two densities divided by the second density. If both boundaries are admissible, split the difference into the two normalized chart laws times their mass factors, and the remaining subprobabilities. For the chart part, the second density dominates its own chart contribution of mass at least $1-e^{-cL^4}$. Apply (11) to the difference of the normalized laws, then bound the difference of their mass factors by $2e^{-cL^4}$. This costs at most $C\sigma_i^2 B_i$ after decreasing the allowed $\sigma_i$, absorbing the polynomial in $A_i+A_i'$ into the exponential. For the discarded numerator $P_i^1$, Cauchy–Schwarz gives
$$
             \int(dP_i^1/dP_i')^2 dP_i'
                        \le [P_i^1(1) T_i]^{1/2}.
$$
The discarded second law costs at most its own mass. If either boundary fails, use $J_i\le\sqrt{T_i}$ on the whole pair. Thus one may take
$$
        R_i=C(1+\sqrt{T_i})
                 (e^{-c_0L^4}+\mathbf1_{(D_i\cap D_i')^c})
$$
with small fixed $c_0>0$. To check the last inequality of (15), use Cauchy–Schwarz between the products of the two factors, the bound on products of $T_i^2$, and expand the product of the fourth powers of the last factors. Every selected failure subset has the simultaneous probability bound just proved, and all other indices pay the exponential. Decreasing the allowed $\delta_i$ absorbs $C\sum_{i\in S}(a_i+8)^4$ into the negative exponent. This proves (15).

The conditional cores have product law given the joint exterior. Jensen for the mixture denominator therefore gives
$$
       1+\mathbb E\chi^2(\mathcal L(X\mid\mathcal E)\Vert\mu)
                  \le\mathbb E\prod_i J_i .
$$
Expand the right side using (15). For disjoint sets $S,T$, the expectation of $\prod_{i\in S} B_i\prod_{j\in T}R_j$ is at most $C^{|S|}e^{-cL^4|T|}$ by Cauchy–Schwarz, (14) and (15). Resumming gives at most $\prod_i(1+C\sigma_i^2+e^{-cL^4})$, proving (13). The signed-band proof is the same as in §6, after omitting cores with no used link. All retained boxes and their reflected copies are then separated across the two free gaps.

This controls an arbitrary function of a growing, spatially distributed record. It still leaves a large gap between the permitted number of cores and a cover of a region of fixed physical size along refinement.
