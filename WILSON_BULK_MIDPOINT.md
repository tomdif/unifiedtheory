# Midpoint domination in every periodic Wilson Gibbs state

29 December 2026 · Proof for review · [Periodic mirrors](WILSON_PERIODIC_MIRRORS.md) · [Midpoint substitutions](WILSON_MIDPOINT_JACOBIAN.md) · [Application to the energy](WILSON_PREDICTION_REMAINDER.md)

## 1. Moving from finite clocks to the bulk

Take any periodic Gibbs state $\nu$ for the homogeneous $SU(2)$ Wilson specification on $\mathbb Z^4$ at fixed $b>0$. Periodic means invariant under translations by some $N_0\mathbb Z^4$. Use the [periodic reflection theorem](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope), in particular positivity at axial site planes. Choose a time axis and finitely many successive crossings of a finite spatial region. Gauge away the time links on these crossings from their first cut, so all slice variables are in that temporal frame. Use the Euclidean midpoint auxiliaries of [the product estimate](WILSON_MIDPOINT_JACOBIAN.md#1-setting-and-trace-costs), independent conditional on the links.

On each step use any two of its norm-preserving substitutions on finitely many midpoint slots, identity on the others. They can use one another's slots **within that step** provided each of the two substitution operators is an isometry. Let $W_\ell$ be the positive Gram ratio there. Then
$$
                     \boxed{\displaystyle
                  \mathbb E_\nu\prod_{\ell=1}^k W_\ell\le1.}       \tag{1}
$$
In particular for tested slots $A_\ell$ and auxiliary slots $B_\ell$ disjoint from them, let $a_{\ell e}$ be functions only of the finitely many $Z_{\ell B_\ell}$. With $X,Y$ the old and new links in this frame and $F_{\ell e}=\operatorname{Im}(Y_e X_e^{-1})$,
$$
  \mathbb E_\nu\exp\sum_{\ell=1}^k\sum_{e\in A_\ell}
       \left(a_{\ell e}\cdot F_{\ell e}
             -\sqrt{b^2+|a_{\ell e}|^2}+b\right)\le1.             \tag{2}
$$
No limit-of-tori assumption on the state is needed. The coefficients may be arbitrary bounded measurable functions, with finite unbounded ones allowed by truncation and Fatou. For one step (2) implies its version conditional on the untested midpoints by setting every coefficient to zero on the complement of an arbitrary event of those midpoints. Use rational constant tests followed by continuity for a simultaneous conditional bound. For many steps the assertion is the unconditional compensated estimate.

## 2. Repetition of a positive mark

Integrate the auxiliaries in the mark $\prod W_\ell$ conditional on the raw fields. This is a bounded nonnegative local reading at fixed $b,k$ and support. In fact for a finite set of slots its modified crossing factor is the inner product of two transformed Gaussian features at the two cuts, each of norm one before spatial half-weights. The unmodified crossing factor on the same slots has a fixed positive minimum. Divide and multiply over the finitely many steps. Changes on null sets can be ignored by the local Haar densities.

Gauge-average the resulting mark at its initial spatial vertices, leaving its expectation unchanged by the specification. Write $A$ for the averaged mark. To see the averaging convention, the cut coordinates in temporal gauge on this segment change under a raw gauge only by the gauges at the **first** time at their corresponding sites, acting simultaneously on all the cuts of the segment. Thus $A$ is gauge invariant, and when evaluated in any common temporal frame it amounts to one simultaneous Haar average of the original mark. In particular this is one average per segment, shared across its steps. A time-reflected mark is evaluated in the reversed order with this same prescription.

Enclose $A$ in the interior of an integer rectangular block with a fixed positive buffer in all directions and with at least one untested crossing at each temporal end. Repeatedly reflect across the bounding site planes. If $A_i$ are the resulting marks on a doubled array of blocks of cardinality $m$, reflection positivity and Cauchy–Schwarz with the constant give
$$
                        \nu(A)^m\le\nu\!\left(\prod_i A_i\right).
$$
At each doubling apply this inequality to the product already formed. Bounded measurable local tests follow by approximation, using the local densities. Double all four directions equally often. In the enlarged box compare the conditional integral to the periodic integral on the box of block lengths by deleting or replacing boundary plaquettes. Each affected price lies in $[0,2]$, and the marks have buffer from the box exterior. In the ratio one incurs at most $\exp(O_b(|\partial|))$, uniformly over exterior links. One can take vertices half-open on the enlarged box, using all positive outgoing links with tails there and replacing the wrapping rule at its boundary. Both numerator and denominator have this surface bound. Hence
$$
      \nu(A)^m\le \exp(O_b(|\partial|))\,
                            \mathbb E_{\rm per}\prod_i A_i .       \tag{3}
$$
Here $|\partial|=o(m)$ since block dimensions stay fixed in this limit. This order of limits applies separately for every finite test at every fixed $b$.

## 3. One trace cost for the entire array

Use the ordinary unprojected transfer $U$ on the enlarged spatial slice with spatial half-weights, and $\Pi_0$ for spatial gauge averaging. The periodic partition is $\operatorname{Tr}\Pi_0 U^p$ with $p$ the full time length. In each array row in time the active segments across space are aligned. A horizontal reflection acts on the slots by permutation and possibly inversion of the unit quaternion. Inversion there is the restriction of real orthogonal conjugation on the four midpoint coordinates, so the reflected substitutions are still isometries. The time direction of all the marks in a row is the same.

For detail, on an active segment use temporal gauge with free end rotations. The integrals on the adjoining untested steps insert $\Pi_0$ at the segment ends, absorbing the end rotations. Equivalently average the boundary gauges on those two steps and change variables on the internal cuts by the ordered temporal products. The value of every $A_i$ is the simultaneous gauge average described in §2 in this frame. Freeze these averages first. At a fixed step the spatially disjoint marks act on disjoint sets of slots. The fixed simultaneous spatial rotations conjugate the substitutions by the corresponding Euclidean rotations on their slots. Thus the combined two substitutions are still isometries on the full list of midpoint variables. No intermediate projection is required within the segment. In a row reversed in time the step product is taken in reverse order with the kernels transposed, which has the same bounds.

For each such modified step $T$ there are operators $C,D$ with $T=C^*D$ and $C^*C=D^*D=U$, by [the Gram identity](WILSON_MIDPOINT_JACOBIAN.md#2-two-independent-changes-of-variables-on-one-step). Consequently
$$
                   \|T\|_{\mathcal S_p}
                        \le\|C\|_{\mathcal S_{2p}}\|D\|_{\mathcal S_{2p}}
                        =(\operatorname{Tr}U^p)^{1/p}.
$$
The same holds for ordinary steps, or their compressions by orthogonal projections. Apply trace Hölder over the whole clock and integrate the frozen gauge averages. The numerator of the periodic expectation in (3) is bounded by $\operatorname{Tr}U^p$. Its ratio to $\operatorname{Tr}\Pi_0 U^p$ is at most $\exp(2b N_e)$ with $N_e$ the number of spatial edges in **one** cut. Indeed in the positive integral change just the closing crossing from its gauge-average rule to the identity rotation. The spatial half-weights are invariant and every crossing slot has factor between $e^{-2b}$ and one.

Now $N_e=o(m)$. Taking the $m$-th root of (3) and sending the number of doublings to infinity proves (1). The angular substitution and the pointwise comparison in [the curvature inequality (1)](WILSON_TIME_TRANSPORTED_CURVATURE.md#1-result) give (2). The argument uses only a surface cost for removing the closing projection, even for midpoint functions that transform nontrivially at many vertices.

## 4. Inputs for the local estimates

For the $k$-step path bound in [the transported estimate (2)](WILSON_TIME_TRANSPORTED_CURVATURE.md#2-paths-of-untested-links), use in (2) the tested axes rotated by the untested paths and the bound $\sqrt{b^2+r^2}-b\le r^2/(2b)$. The time constant is one. The one-step conditional estimate needed in the [small gauge construction](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#3-three-dimensional-inverses-with-some-links-reserved) follows from (2) as in §1. Uniform single-face moments follow from [the bulk pressure comparison (3)](WILSON_BULK_COVARIANCE.md#2-moments-the-local-limit-and-a-uniform-lower-comparison), which bounds the exponential moment of $b(1-\operatorname{Re}U_f)/8$ uniformly at large $b$.

These are the probability inputs to §§2–5 of [the open patch argument](WILSON_COULOMB_PATCH_MOMENTS.md) and the [large patch estimate](WILSON_LARGE_PATCH_TRANSPORT.md). Every remaining gauge construction and deterministic kernel bound there is on an open box. The adjoint identities hold by conditioning on its exterior using the Wilson specification. Thus the [interior expansion](WILSON_INTERIOR_SECOND_PRICE.md), the [smooth tests](WILSON_SMOOTH_WINDOW_WARD.md), and the [separated energy products](WILSON_NEUTRAL_WINDOW_PRODUCTS.md) hold in every periodic Gibbs state with the same bounds. For the identification of the constant in the interior expansion, its finite patch coefficients are deterministic and can be compared with the same coefficients computed on the finite tori before passing to the limit. No independence of a state from its exterior is used.

