# A local remainder and its use in a marked integration step

23 December 2026 · Research proof for review · [Real expansion](WILSON_SYM27_REAL_LAPLACE.md) · [Cut and normalization](WILSON_SYM27_EXCISIONS.md) · [Finite order](WILSON_SYM27_FINITE_ORDER.md) · [Smooth transport](WILSON_SYM27_SMOOTH_TRANSPORT.md) · [Response estimates](WILSON_SYM27_RESPONSE.md)

## 1. Statement

Fix finite $\alpha\ge4$ and a fixed order $P\ge24$. Keep the prescription of [the finite-order recursion](WILSON_SYM27_FINITE_ORDER.md) including its choice of the successive inverse couplings, constants $c_i$ per output site and zero-marginal corrections $D_i$. We use additional densities $f_i$ normalized at identity and additional real numbers $d_i^{\rm rem}$ per output site. The latter have no connection with the background determinant notation $d_i$ used elsewhere. At input and output use the actual values of the running parameter in $D$. Write
$$
 \begin{aligned}
    b=b_i,\quad b_+&=b+\lambda_i(b),\\
    L_i(U,\Gamma)&=b\mathcal B_i(U,\Gamma)+D_i^{\rm ext}(U;b)
                                           +\sum_y f_{i,y}^{\#}(U).
 \end{aligned}
$$
The extension $\#$ will be specified in §4. It uses a sum of gauge-invariant densities. For regular input it evaluates each density on the lift of the periodic field to the cover. Set $f_0=0$. We take all $b_i$ comparable to an initial $B$ for at most $C_0 B$ steps, where $C_0$ is fixed. The constants can depend on the comparison factors and $C_0$.

Use the same transitions and initial conditions as in [the marked comparison](WILSON_SYM27_BLENDED.md). For prescribed input marks $\Gamma$ and output state $(V,\Gamma')$ let $I_i$ be the integral of $e^{-L_i}$ against this transition and probability Haar input, with all admissibility indicators. Write $M,m$ for the output volume and shortest period, $n=147M$ for the number of real free variables and $\mathcal N_b$ for the one-step factor including the pin normalization and the Gaussian powers in [the cut calculation](WILSON_SYM27_EXCISIONS.md#1-the-comparison).

For an appropriate choice of the additional terms, on all sufficiently large periods, we claim
$$
 \boxed{\begin{split}
 I_i(V,\Gamma';\Gamma)
 &\le \mathcal N_b\,\exp\big[-M(c_i(b)+d_i^{\rm rem})
         -L_{i+1}(V,\Gamma')-c b(|\Gamma|+|\Gamma'|)+E_i\big],\\
 E_i&=C M (e^{-c b}+e^{-c m}).
 \end{split}}                                                        \tag{1}
$$
A matching lower estimate with $-E_i$ and no marks holds for the contribution of a fixed small tube when that entire tube is allowed on the ordinary unmarked branch. A requirement of at least one free displacement outside the corresponding small tube in the upper estimate gives a further factor $e^{-c' b}$, with constants adjusted. Moreover, with $J$ as in [the response proof](WILSON_SYM27_RESPONSE.md#1-setting-and-norms),
$$
                        J(f_i)+|d_i^{\rm rem}|\le C B^{1-P}.           \tag{2}
$$
The extra terms are defined by real expectation formulas on the cover. One cannot simply drop $d_i^{\rm rem}$ from (1) for a single partition function on exponentially large volumes. It cancels in comparisons of appropriate shapes. The cost of *summing* rough contributions is still extensive at order $e^{-c b}$.

## 2. Keeping the error of a single density

We first prove a localized version of the real Laplace estimate with external derivatives. On the regular domain use the full real extension in the response proof. Assign its $R_t$ to cells, writing $R_t=\sum_x R_{t,x}$, by assigning the action terms to their original bases and projecting the fine bases into the output cells. Subtract the Taylor polynomials of the classical contributions **at each base** through order two in $X$, including the linear terms, before composing with the radial cutoff. The sum of the linear terms vanishes by stationarity. For the correction and Haar logarithm subtract the constant only. The result agrees in sum with the centered extension
$$
           \tfrac12 Y^t H Y+ R_t,\qquad X=tY,\quad t=b^{-1/2},
$$
of [the real calculation](WILSON_SYM27_REAL_LAPLACE.md#2-a-real-extension-and-moments-independent-of-volume). The letter $t$ in $Y^t$ indicates transpose. All amplitudes and derivatives of the anchored remainders have the estimates in §2.1 of the response proof, including the base in the diameter weights.

For a finite torus the negative logarithm relative to the Gaussian power of the reference fluctuation integral is exactly
$$
             \frac12\log\det H+\sum_x J_{t,x},\qquad
             J_{t,x}=\int_0^1\langle R_{t,x}\rangle_u\,du,             \tag{3}
$$
where the expectation has potential $Y^t H Y/2+u R_t$. The input value $D_i(\widehat U_i(V);b)$ is outside this centered integral. In the cover prescription take the diagonal density of the log integral for $H$ and take (3) at base 0 by the limiting local expectation. The letter $J_{t,x}$ is a density, distinct from the norm $J(f)$.

Let $[J_{t,x}]_{<2P}$ be the formal Taylor result of orders strictly below $2P$ in $t$, also expanding the polynomial coefficients in $D_i(\cdot;b)$ by $b^{-1}=t^2$. Then the regular cover density
$$
                   r_{i,x}=J_{t,x}-[J_{t,x}]_{<2P}
$$
has the bound
$$
                               J(r_{i,0})\le C_P b^{-P} .             \tag{4}
$$
This is a genuine difference of local functions. We include the localization proof since an extensive Laplace estimate would not imply (4).

**Expansion.** Perform the real integration by parts recursion [(4) there](WILSON_SYM27_REAL_LAPLACE.md#2-a-real-extension-and-moments-independent-of-volume) starting with a single $R_{t,x}$. On any finite active region it uses the inverse of the restricted pivot. Expand the initial factor through degree $2P-1$ and the derivative terms as needed at the remaining order. Keep the exact normalized expectation in every terminal error. All retained coefficients are finite contractions of marked Taylor entries with inverse entries and powers of $u$. Each new entry of the derivative of the interaction in the recursion attaches to an already used index by an inverse pivot. A monomial derivative contracting two already present slots can only remove slots. Thus all sums are rooted at $x$, with the same exponential bounds as in the real calculation and with no free translation. The constant terms of the recursion are the formal normalized Gaussian calculation at that anchor. Integrating $u$ assigns each connected contraction in the log to a distinguished vertex, summing the assignments to its original coefficient. In particular odd powers vanish by $(t,Y)\mapsto(-t,-Y)$ in the formal expansion. There is no use of the convergence of an infinite perturbative series.

**Remainders.** At a terminal error use the integral Taylor remainder of the next degree, keeping its factor $t^{2P}$ including the already spent powers. Higher explicit powers can be bounded the same way. A typical remaining expectation contains a fixed monomial on the rooted indices times a smooth Taylor remainder at a point on the segment to $tY$. After division by the extracted power its fixed moments and first $Y$ derivatives are bounded by sums of products of a bounded number (depending on $P$) of coordinates, with coefficient arrays exponentially summable from the root. This follows from the derivative bounds of the global extension. At the classical terms one uses two more Taylor orders to pay for $t^{-2}$. Derivatives of the integral coefficients with respect to the background or one $Y$ coordinate keep these estimates. Every differentiated position joins the same root by the array bound, including for a differentiated inverse by $D H^{-1}=-H^{-1}(D H)H^{-1}$. Only finitely many arrays and degrees are needed. The subgaussian estimates therefore apply after every sum by Hölder. These arguments give the same bounds with up to four direct external derivatives and one additional $Y$ derivative. They are uniform for the chosen finite order on a smaller regular domain. They require higher fixed derivatives of the **reference** terms only.

When a derivative acts on the law of the terminal expectation, include a group of differentiated reference scores by the normalized derivative formula of §2.3 of the response proof. The remaining expectation is a joint cumulant with one anchored factor and at most four other factors. The anchored factor and its gradient have the preceding exponential tails, after a fixed reduction for the finite depth of this calculation. If any external slot is far from the anchor, either a single array already has a large diameter, or the score positions and anchored factor can be split as in §3 of the response proof. Truncation of coordinate dependences is bounded by integrating the first $Y$ derivatives toward zero in distant coordinates. Apply the product covariance estimate there to the split. This gives exponential decay in the largest radius of the external slots with a positive exponent depending only on the reference estimates and $P$. It applies equally to products involving already differentiated coefficients. One can first omit rooted index tuples reaching more than a small fixed fraction of that radius by the exponential sums. Take $S$ smaller than one quarter of this exponent to cover the diameter in (1) of the response proof as well as the weak sums. Positivity of this exponent is unaffected by decreasing the fixed cutoff radii, since the reference pivot supplies the common mixing rate and the cutoff derivatives change constants at fixed order only. This proves (4) in the limit by the same finite-region comparison as for (3).

## 3. Matching and defining the recursion

Keep $z=1/b$ as a formal variable in the following one polynomial operation. Write $D_{i+1}(\cdot;b_+)$ using $b_+=b+\lambda_i(b)$, and define
$$
     T_i(V)=[D_{i+1}(V;b_+)]_{z^{<P}}-D_{i+1}(V;b_+).
$$
Take the actual anchored representatives of $D_{i+1}$ for this subtraction. Each density of $T_i$ has norm $J$ at most $C_P b^{-P}$ by the finite series and uniformly bounded coefficients, and the same size in absolute value on the clipped extensions. Define on the regular cover
$$
 \begin{aligned}
       u_i(V)&=r_{i,0}(V)+T_{i,0}(V)+K_i f_i(V),\\
       d_i^{\rm rem}&=u_i(I),\qquad f_{i+1}=u_i-d_i^{\rm rem}.         \tag{5}
 \end{aligned}
$$
All the terms are gauge invariant at their own bases. We use the chosen representatives, without assuming that a single density is invariant under lattice rotations. The initial input is zero. The fresh source estimate (4) and the preceding estimate on $T_i$ now verify the last hypotheses of [the response proof, §7](WILSON_SYM27_RESPONSE.md#7-consecutive-steps). That proof, including the deterministic transport estimates, gives (2). In bounding $d_i^{\rm rem}$ one can simply use $|K_i f_i|\le16 N_0(f_i)$.

For clarity the formal matching of all other terms in (3) is
$$
 \begin{split}
   D_i(\widehat U_i(V);b)+\tfrac12\log\det H
                  +\sum_x[J_{t,x}]_{<2P}
   \quad\longleftrightarrow\quad
      M c_i(b)+\lambda_i(b) A_{i+1}(V)
                       +[D_{i+1}(V;b_+)]_{z^{<P}} .                 \tag{6}
 \end{split}
$$
The arrow denotes equality in total on periodizing the regular cover calculation, using the cover density of the determinant. It permits $O(M e^{-c m})$ for finite tori and the local cut error below. Equation (6) is the coefficient identity in [the triangular recursion](WILSON_SYM27_FINITE_ORDER.md#5-the-triangular-recursion) **before** bounding the discarded tail. On the left the formal terms have already been truncated after expanding the input correction. There is no $M b^{-P}$ error in (6). The right side retains exactly its indicated polynomial. Adding $T_i$ on the output in (5) accounts for using the full rational value of the new correction. Thus the sign of $T_i$ in (5) is positive. Adding the last term of (5) accounts for the change due to the real input error by (3) of the response proof. This explains why the prescription for $b_+$ itself need not be changed.

In using (6) near holes, terms of degree at most $P-1$ in $z$ are compared separately. They have the anchored exponential estimates and the signed base transfers in [§§2–4 of the finite-order calculation](WILSON_SYM27_FINITE_ORDER.md#2-higher-order-sources-as-local-functions). Distinguishing a vertex in (3) instead of the previous choice of slot changes a base by a path already charged in the connected graph. For the log determinant use the diagonal log integral. Hence comparing all those coefficients on a set of quiet cells with their clipped output representatives costs at most $C_P$ per deleted cell plus $C_P M e^{-c_P m}$. The extra replacement of $A_{i+1}^{\rm ext}$ by $\mathcal B_{i+1}$ in (6) costs $C|\Gamma'|$ since $\lambda_i(b)$ is bounded. This replacement is confined to (6). The deterministic inequality has already retained the full $b\mathcal B_{i+1}$.


## 4. A choice of extension on rough links

We make explicit how the error densities can be used in excisions. Fix a common small $d_0>0$ such that all phase domains used above contain $\mathcal R(10 C_*d_0)$, with $C_*$ at least the clamping constant of §2 of the transport proof. Decrease the radii for the real extensions and the actual marking thresholds so that in a quiet region the interpolated fine field with arbitrary compressed displacements has chord at most $d_0/4$ on faces a fixed distance inside that region. This follows from (5) of [the cut proof](WILSON_SYM27_EXCISIONS.md#2-room-between-the-thresholds). The phase sets can retain their original margins on decreasing the allowed displacements. Use $\tau,\tau_*$ much smaller than $d_0$ also allowing the fixed conversion between amplitude and chord. Take any displacement threshold used to split the actual integral strictly inside both identity regions of the reference and error compressions.

At base $y$ lift the data to the cover and clamp them about $y$ to the largest integer cube on which the plaquette chords are at most $d_0$. Test faces entirely inside the cube. Radius zero is allowed and for an infinite radius use the original lift. Evaluate $f_{i,y}$ there. This defines $f_{i,y}^{\#}$ on the actual links. The definition is measurable and gauge invariant since clamping pulls back site transformations. Actual values can be discontinuous on changing the test. They will not be differentiated. For a regular input in the ordinary unmarked branch the extension agrees with the original functions.

Two evaluations on regular completions that agree on a cube of radius $R$ differ by at most $C e^{-c R}$ at its base. The same holds for their first derivatives on the inner half in summed norm. This is [the consecutive-clamp comparison](WILSON_SYM27_SMOOTH_TRANSPORT.md#2-local-comparison-with-the-flat-field), using the spare domains for the intermediate arcs. For the first derivatives only links strictly inside the common cube are compared, so the aligning gauges are identity on the tested slots. If a clamped pullback uses the same link at many sites, all occurrences outside the smaller cube cost their tail by (1) of the transport proof. Agreement up to a uniform distance $\epsilon$ in the cube adds $C\epsilon$ for sufficiently small $\epsilon$ by first clamping both arguments to a common inner cube and integrating changes along short arcs there. The curvature margin covers those arcs. By the same proof values of the output $f_{i+1}$ have these comparison properties, including when the comparison is made term by term in (5). For the term $K_i f_i$ one may use its own bounds (4) in the response proof.

## 5. The exterior integral

Use the notation of [the artificial cut](WILSON_SYM27_EXCISIONS.md#4-comparing-across-an-artificial-cut). The set of exceptional coordinates is $T$, the number $m_*=|\Gamma|+|\Gamma'|+|T|$, and $O=O_j$ a quiet exterior, $I_j$ its complement. Retain the constants, distance collars and the average in (10) there. We only change the treatment of the correction and the exterior normalization. The exceptional collars have $O(m_*)$ cells. The same proof works if the quiet exterior is empty, omitting its integral.

On the exterior take the restricted ordinary classical action $F_O$ with constant and linear terms subtracted, including the ordinary pin terms, and the correction $G_O$ of §3 of that proof. Put all interior displacements to zero in the exterior integral. Include the constant $D_i^{\rm ext}(\widehat U_i(V);b)$ once. For the new input use a **fixed** auxiliary rule on this integral as follows.

* If there are no holes and $V$ is regular, evaluate the densities on the periodic lift.
* Otherwise discard anchors within a fixed extra collar of the deleted cells. At every remaining input base take the clamped evaluation on a cube of radius a small fixed fraction of its distance to the deleted cells in output units, rounded down, capped at $m/16$ when comparing through an embedded ball. Use the same radii for all $Y$. Take the ordinary interpolated links of (2) of the response proof on $O$, with all other displacements zero. These cubes stay far enough inside the quiet region that their links obey the preceding regularity margin, even in the unrestricted scaled integral. Denote the resulting sum of densities by $F_f^O(Y)$.

On the actual restricted tube, the input $\#$ sum and $F_f^O$ differ by at most $C m_*+C M e^{-c m}$. The discarded sites and the entire interior cost $C m_*$. For the others the configurations agree on their cubes, so §4 applies. Summing an exponential of distance to a union of deleted cells costs a constant per deleted cell by polynomial ball growth. The radius cap costs the second term. This proves the required analogue of (8) of the cut calculation. All estimates for the coarser interaction $D_i^{\rm ext}$ in that argument are unchanged.

The reference scaled extension with $F_O,G_O$ and the extra tilt $\rho F_f^O$ has the same uniform real convexity and moment bounds as in §2 of the response proof. For $F_O$ use the pivot comparison for a region with holes, [§3 of the cut proof](WILSON_SYM27_EXCISIONS.md#3-the-regular-coefficients-on-a-perforated-region). The auxiliary tilt has first derivatives of order $O(t)$ and second derivative row sums of order $O(t^2)$ with exponential weights. To see this for the clamped evaluations, an argument indexed by a link before clamping can map only to a link no farther from its own base, or to a constant. Hence summing all its derivative suprema dominates the repeated occurrences on differentiation of the pullback. For summed densities with one fixed target slot one may bound each density by its tail to reach that slot, reserving a smaller exponent for summation over bases. With two target slots their separation is bounded by the sum of their distances from the base. A small positive exponent suffices here. These observations also apply to estimates for the first derivative away from a change in the clamping rule. No surface differentiations of a rough indicator occur.

As in (9)–(10) of the cut proof, an additional term $-\sum_{h\in O} z_h |Y_h|^2$ occurs, with $0\le z_h\le C/K$ and $\sum z_h\le C m_*$. Take $K$ large enough for the uniform moment bounds at every intermediate strength. The change of the negative log integral is at most $C\sum z_h$ by differentiation and the second-moment estimate. We can therefore use the zero-allowance exterior normalization below.

## 6. Exact normalization up to a boundary charge

The negative log of the unrestricted exterior integral, relative to its Gaussian power and including the constant input correction, has the decomposition
$$
 \begin{split}
  D_i^{\rm ext}(\widehat U_i(V);b)+\tfrac12\log\det H_O
       +\sum_x\int_0^1\langle R^O_{t,x}\rangle_u\,du
       +\int_0^1\langle F_f^O\rangle_{\rho,O}\,d\rho .                 \tag{7}
 \end{split}
$$
The third term uses just the reference interpolation, the fourth the full reference with the tilt. On a perforated domain the classical and correction terms are subtracted at zero as in §2, with derivatives in $O$ only. Terms on pins never touched can be omitted there since their variations vanish. This avoids using any value of a singular polar map in a Taylor formula. The fourth term has no subtraction since the tilt includes its constant.

We justify the local agreement of the last two terms with the cover expressions at a distant base. Denote by $R$ a small fixed fraction of the distance to the holes, capped by a small fraction of $m$. In a ball about the base of radius $R$ compare with an everywhere regular completion of $V$, for example by clamping an enclosing quiet cube on the cover. All input corrections in that comparison are computed with the same rules as on the full regular domain. The original cutoff words, the stationary shifts and all their fixed derivatives in the smaller ball agree up to $C e^{-c R}$ in the local sums. The terms of the centered scaled potential and its $Y$ gradient therefore agree to that order in any required fixed moment, including at the nonzero scaled coordinates. For this last assertion use the integral Taylor representation of the centered classical changes **after subtracting the linear terms on both sides**. No $t^{-2}$ multiplies the discrepancy estimate on the scaled remainder. The same proof applies to the correction and Haar terms.

For the additional $f$ tilt on a still smaller ball, the cubes used to evaluate nearby anchors contain a common ball of radius at least $c_1 R$ about each such anchor, with $c_1>0$ fixed. The two link arguments there are uniformly within $C e^{-c_2 R}$ when the same active $Y$ are used. Thus the local values and the $Y$ gradients agree up to this order with adjusted constants by §4. Anchors farther away cost an exponential in the gradients on the smaller ball by the summed tails. Polynomial counts of anchors are absorbed by decreasing the exponent.

To compare the expectations themselves, restrict both laws to a still smaller common ball by the interpolation with decoupled complements in §2.3 of the response proof. This costs $C e^{-cR}$ for the local test and its anchored tails, for both reference and tilted interpolations. Then interpolate the two restricted potentials on this common ball. All Hessians remain uniformly positive along this interpolation. The difference in gradients has exponentially small $L^2$ norm on the ball by the previous two paragraphs and the fixed moments. The estimates hold along the interpolation as well, since the pivots retain their lower and row bounds and the gradient errors from the higher terms are uniformly small. Use (6) of the response proof with constant weights to compare the expectations. This proves the claimed exponential agreement. An equivalent argument for the log determinant uses the resolvent along the positive segment from identity. The above uses only the small positive rate needed for a single comparison with holes, not the full norms required to transport the density.

Consequently we may compare (7) at each quiet anchor with (3) and (5) on its own regular completion. On a changed anchoring in a coefficient of (6), retain the local signed transfers of §3, extended by the original clipped evaluations. Their sums cancel, with differences on local completions bounded by the same exponential tails. For $u_i$ in (5) use §4 and the actual output extension. The number of anchors not covered is $O(m_*)$, with uniformly bounded order-one costs. Summing gives
$$
 \begin{split}
  (7)=\ &M(c_i(b)+d_i^{\rm rem})
       +\lambda_i(b)\mathcal B_{i+1}(V,\Gamma')
       +D_{i+1}^{\rm ext}(V;b_+)+\sum_x f_{i+1,x}^{\#}(V)\\
       &\hspace{15mm}+O(m_*+M e^{-c m}).                              \tag{8}
 \end{split}
$$
When the holes are absent one uses the full periodic calculation and the period comparison of the response proof. In the marked case the estimates compare different local completions, never asserting that a single regular completion agrees at all the quiet anchors.


## 7. Finishing the positive comparisons

Apply inequality (10) of [the cut proof](WILSON_SYM27_EXCISIONS.md#5-averaging-the-cuts-before-exponentiating) to the leading price. Average the Boltzmann weights over cuts as in that proof. Each interior real vector costs at most $C b^{-3/2}$ including its probability Haar normalization, and the discrepancy relative to the prescribed Gaussian powers is at most exponential in $C m_*$. The exterior tube integral can be enlarged to the unrestricted positive extension of §5 since they agree on the tube. Use (8) and the allowance estimate of §5. Thus the upper bound at fixed $T$ is
$$
       \mathcal N_b\exp[-M(c_i+d_i^{\rm rem})-L_{i+1}
                   -c b\,m_*+C m_*+C M e^{-c m}].
$$
In this formula $b+\lambda_i(b)=b_+$ multiplies the full $\mathcal B_{i+1}$. Absorb the linear error in $m_*$ and sum over $T$ at a cost at most $(1+e^{-c' b})^{49 M}$. Retaining a fraction of the gain for a required exceptional link gives the asserted improved estimate. This proves (1). All discarded indicators were removed after applying the leading deterministic comparison in the admissible set.

In the ordinary unmarked case with an entire allowed small tube, the reference and the $f$ tilt on it agree with the actual weight, the removed leading constant is exactly $b A_{i+1}$, and the internal gauges have total integral one. For a lower bound on the tube use the compression and Jensen estimate [(6) of the real integral proof](WILSON_SYM27_REAL_LAPLACE.md#3-cost-of-the-restriction-to-a-product-of-balls) on the full unrestricted scaled law including the tilt. It only needs the moment bound and the absolute Hessian row and gradient-at-zero bounds already proved. This costs at most $C M e^{-c b}$ in logarithm. The equality (8) on the torus gives the lower estimate with the same constants enlarged. Decreasing the fixed tube radius within the identity regions just reduces the positive exponent.

## 8. Order of uniform choices

First fix $P$, the finite pin coefficient and the common domains of the stationary and finite-order coefficients. The reference exponents for the differentiated estimates of §2 are available before choosing the group size. Decreasing real cutoff radii changes derivative constants but preserves these exponents and the pivot lower bound, provided $b$ is sufficiently large. Use a sufficiently small $S$ and $s=S/1000$, then choose the fixed $L$ in the transport proof. Fix its norm weights and choose $d$ and displacement bounds small enough for the grouped argument, with margins for all its phases. Choose a smaller common full regular domain and $d_0$ in it. It is harmless to reduce the actual displacement caps again. Choose the marking thresholds and the collars, and a small fixed tube inside all identity regions. Take $b$ and minimum periods sufficiently large only after those choices. None of the small parameters is taken to zero with the volume. In particular this proof offers no numerical lower bound of practical size for the exponent $c$ in (1).

The construction is for regular interactions with the positive marked estimates as input. It restores a volume-local error of exponential order on one step, but does not yet organize the surviving marks into an interacting expansion with an error localized to each mark over the entire history.

