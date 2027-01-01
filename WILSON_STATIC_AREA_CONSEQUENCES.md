# Static charges and Wilson loops on the cylinder

29 December 2026 (New York) · Proof for review · [Sharper area constants](WILSON_ALTERNATING_FLUX_GROWTH.md) · [Flux estimate](WILSON_FLUX_AREA_PROPAGATION.md) · [Earlier two-direction proof with a fixed transverse twist](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/rectangular/flux_gap/static.md#2-the-two-transfers) · [Checks](scripts/wilson_flux_area_checks.py) · [Scalar deductions](UnifiedTheory/Audit/WilsonFluxAreaBounds.lean)

## 1. Bounds for the ordinary trace

Take hypothesis (1) of [the area argument](WILSON_FLUX_AREA_PROPAGATION.md#1-one-input-and-the-area-estimate) for $D=Z$ at fixed Wilson coefficient $\beta>0$ and use its $\sigma=(2A-13)/(4h^2)$. Use any spatial periods $L_1,L_2,L_3$ in $[M,2M]$ with $M\ge4h$ the integer minimum. Use the stationary law in time, obtained by taking the time circumference to infinity at fixed spatial sizes. In the one-step transfer allow a finite list of external charges in finite-dimensional irreducible representations of $SU(2)$ at specified spatial sites. Define
$$
        V_{\rm ext}=-\log(\Lambda_{\rm ext}/\Lambda),\qquad
        \sigma_M=\sigma-.06/M^2,
$$
where the numerator is the norm in the sector with these external charges and the denominator the ordinary Perron value. A missing sector has infinite energy.

For two fundamental charges at sites $a,b$ let $r_j$ be their shortest coordinate separation about direction $j$ and $r=\max_j r_j$. Then
$$
      \boxed{ V_{\rm ext}\ge\sigma_M r,\qquad
              0\le W_{\rm cyl}(a,b;S)\le e^{-\sigma_M rS}. }       \tag{1}
$$
Here $W_{\rm cyl}$ is the expected half trace with any one spatial path from $a$ to $b$ used at both ends of a rectangle, the two ends joined by straight temporal paths of length $S\ge1$. The conclusion applies without any dyadic placement condition on the rectangle. In particular on the infinite periodic limit
$$
                      0\le W(R,S)\le e^{-\sigma RS}                 \tag{2}
$$
for every coordinate rectangle. This proves the area conclusion of the preceding paper with prefactor one and without using an external Wilson-loop inequality. The proof uses the static-transfer argument from the linked note, now with linear unprojected electric energy on large untwisted spatial boxes.

For many charges the replacement for $r_j$ is as follows. Project sites onto that axis and mark the coordinate layers having an odd number of representations with nontrivial center action. An odd total number gives an empty sector. With an even nonzero number of marks, divide the circle at the marks and add up the arc lengths in alternating classes. Take $r_j$ to be the smaller of those two sums. When there are no marks take $r_j=0$. The energy part of (1) holds with $r=\max_j r_j$. The assertion uses only these projections, with no claim of a sharp three-dimensional transport cost or an increasing cost for sources with trivial center action.

## 2. Static traces

On the spatial Haar space let $D$ multiply by the spatial half weight, and let $K$ be the tensor product of the kinetic kernels $e^{\beta u\cdot v}$. The completely unprojected positive operator is $D K D$, up to a common scalar. It is positive by the nonnegative tensor-power expansion, and of trace class by the same expansion and the finite sum of the diagonal kernel. It commutes with spatial vertex gauge transformations because $u\cdot v$ is unchanged by simultaneous left and right multiplication. In the ordinary sector project onto vertex invariants. For the external transfer tensor the unprojected operator with identity on each representation space, then project onto invariants of the joint vertex action. Complex conjugate representations are allowed. A simultaneous central gauge element acts as the product of all the charge signs and trivially on the links, proving the odd-total assertion.

On the ordinary torus of time circumference $T$, let $F_i$ be the normalized character of the straight time winding at site $a_i$ in the specified representation of dimension $d_i$. Inserting the Haar integrals for vertex projection at each step gives
$$
            \mathbb E_T\prod_i F_i
               =\frac{\operatorname{Tr}T_{\rm ext}^{\,T}}
                          {(\prod_i d_i)\operatorname{Tr}T_0^{\,T}} .
                                                                    \tag{3}
$$
Indeed the integration variables of the projection are exactly the temporal links. They transport the upper spatial links back to the lower slice in $K$, while multiplication and contraction on the added spaces gives the winding characters. The Wilson half weights combine to a full spatial weight at each cut. The kernels are continuous and bounded at this fixed volume. Equation (3) works also with repeated sites. If the numerator is nonzero the negative log of (3) divided by $T$ tends to $V_{\rm ext}$ by the trace expansion.

## 3. Reading the same integral in space

Read now along axis $j$ with circumference $L=L_j$, so each $F_i$ is multiplication by a bounded function of modulus at most one on a cut. Use the two projections for the electric bit winding about the old **time** circle. Each layer product commutes with that bit if the layer is unmarked and interchanges the eigenspaces if marked. This follows by applying a center flip through one temporal seam.

In this trace insert the projections in every interval between successive layer products. There are only two possible patterns, complementary to one another. If their total odd lengths are $s$ and $L-s$ then $\min(s,L-s)=r_j$. Each nonzero interval of length $k$ in a pattern contributes the transfer in that sector to power $k$. Apply trace Hölder with exponent $L/k$ on each interval and operator norm on each layer product. After dividing by the full trace at $L$ this gives, with $p=p(T,L;B,C)$ for the other two spatial periods $B,C$,
$$
      0\le\mathbb E_T\prod_i F_i
        \le p^{s/L}(1-p)^{1-s/L}+p^{1-s/L}(1-p)^{s/L}
        \le 2p^{r_j/L}.                                           \tag{4}
$$
The zero exponent is interpreted as one. With no layers one simply has the constant one. The same $p$ is the thermal probability of electric bit one along $j$ in the original time reading. By the transfer limit
$$
       -\lim_{T\to\infty} T^{-1}\log p = \gamma_{-,j},
$$
where $\gamma_{-,j}$ is the minimum energy in that bit, combining all other electric bits. By [(12) of the flux argument](WILSON_FLUX_AREA_PROPAGATION.md#5-return-to-periodic-boxes-and-charged-transfer-energies) it is at least $\sigma L-.06/M$. Combining with (3) and (4) gives $V_{\rm ext}\ge r_j(\sigma-.06/(ML))\ge r_j\sigma_M$. If $r_j=0$ use (3) and boundedness to get $V_{\rm ext}\ge0$. The argument uses the area estimate on a comparable box to get an energy. It does not apply (3) of that estimate at unbounded aspect ratio.

## 4. The open path in the charged space

For a fundamental pair use matrices with normalized Hilbert–Schmidt inner product for the two external indices. Let $u$ be the unit ordinary vacuum wavefunction. Multiply it by the matrix of the spatial path. This is an invariant vector $v$ for the charged action with one representation and its dual, choosing the action convention to match the two endpoint transformations. It has norm one by unitarity. Multiplying the projected kernels and contracting the two matrices at the ends gives
$$
              W_{\rm cyl}(a,b;S)=
                  \langle v,(T_{\rm ext}/\Lambda)^S v\rangle .
$$
The ground vectors on the two uncharged ends come from the complementary arc of the original time ring by strict positivity of the ordinary kernel. Positivity of the charged transfer and its norm prove (1).

At fixed $R,S$ take spatial cubes with $M\to\infty$ and choose a straight spatial segment of length $R$. The cylinder expectation and the expectation on the four-cube differ by at most $U(M-S)+U(M)$ by the complementary transfer power estimate in [§5 of the area proof](WILSON_FLUX_AREA_PROPAGATION.md#5-return-to-periodic-boxes-and-charged-transfer-energies). Thus (1) gives (2) in the periodic limit. This argument is at fixed lattice spacing. The thermal input under refinement and the construction and normalization of continuum observables remain separate issues.

