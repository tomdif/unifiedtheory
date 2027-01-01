# A fixed-distance neutral test for the ordinary Wilson hierarchy

31 December 2026 · Conditional proof for review · [Worker report §§4–7](wilson_swarm/results/continuum-20261231T144753796431Z.md) · [Separated smearings](WILSON_CONTINUUM_ADVANCE.md) · [Checks](scripts/check_wilson_neutral_audit.py) · [Record](data/wilson_neutral_audit.json)

## 1. Audit conclusion and main result

The factor eight survives for fixed compact physical smearings, including ones whose support contains a growing number of spatial links. It compares **limiting local quadratic forms**. The transverse projection is positive already at finite cutoff. Returning it to the original clock requires an extra argument. Section 4 gives one using only a quarter turn, diagonal reflection positivity of the continuum hierarchy and averages along two diagonals. It avoids a lattice point limit, replication bounds, a contour estimate, and any assumption that the ordinary vacuum is simple.

Let $a>0$ be fixed with $aD$ an integer eventually on the retained mesh sequence, for example $a=1$. Use the ordinary periodic reference four-cube with $P$ physical units on a side, $D$ ticks per unit and $L=PD$. Let $T_a$ denote physical Euclidean time translation in the ordinary reflected Hilbert space with constant vector $\Omega$. For every fixed positive-time smeared word combination $A$ define $d^0_t(A)$ by (3) below, a **neutral connected correlation** at delay $t$ on this very reference cube. Under §2,
$$
 \boxed{\displaystyle
 \sup_{A}\liminf_P\liminf_D\frac{d^0_{2a}(A)}{d^0_0(A)}
   =\|T_a|_{\Omega^\perp}\|^2
   =\sup_A\limsup_P\limsup_D\frac{d^0_{2a}(A)}{d^0_0(A)}.}           \tag{1}
$$
Take $A$ with positive limiting ordinary centered norm. Its neutral denominator is eventually positive. The empty supremum is zero. First take the indicated mesh limits at fixed retained period and then the period limits.

Consequently a **single lag** suffices. If some $0<q<1$ works for every $A$, in the sense that for every $\epsilon>0$ at arbitrarily large retained $P$ there are arbitrarily late retained $D$ with $d^0_{2a}(A)\le(q+\epsilon)d^0_0(A)$, the ordinary strict space has a simple ground state and gap at least $-\log(q)/(2a)$. With the additional selection and continuation hypotheses in §6 the same lower bound holds for the selected physical mass. Each $A$ may use its own successful periods and meshes. Section 5 shows that testing individual monomials from a total family and their time translates suffices, even if no successful bounds are known for linear combinations.

No thermal trace or eigenvalue condition enters (1). Establishing the required uniform bound away from one for Wilson observables is still a dynamical problem. The result identifies the norm on the local continuum space and makes no assertion about modes invisible to that space.

## 2. Normalizations and inputs

Use the isotropic $SU(2)$ Wilson action at the actual reference coefficient, its positive gauge-projected transfer $Q$ in Perron units on a spatial slice, and the ordinary cut, conjugate reflection and translation rules. Write $z=\operatorname{Tr}Q^L$. All sectors enter $z$. Let $U_g$ be the commuting seam flips indexed by $g\in(\mathbb Z/2)^3$, $P_0=8^{-1}\sum_g U_g$. The positive transfer commutes with these unitaries. Let $\sigma_g(B)$ denote the Wilson integral with temporal closing twist $g$, divided by the **ordinary** partition. Put
$$
 \sigma=\sigma_{g=0},\qquad \sigma^0=8^{-1}\sum_g\sigma_g,\qquad
 \mu=\sigma^0(1)=\operatorname{Tr}(P_0 Q^L)/z\in[1/8,1].            \tag{2}
$$
For the lower bound on $\mu$ retain the untwisted term among positive partition functions. The upper bound follows by spectral projection. In this convention $\sigma^0$ is unnormalized.

Take finite linear combinations of products of true local gauge-invariant primary cylinders, independently smeared by compact smooth tests with the factor $D^{-4}$ per variable. The supports within any monomial are mutually separated in **four dimensions**. For positive words they lie strictly in positive time with fixed margins. Include constants. The stencils of each fixed label have vanishing physical radius, and transform by the specified signed coordinate symmetries, conjugation and translations. We require the ordered limits of the ordinary expectations of all such separated products to a normalized, translation invariant, permutation symmetric, separated-continuous hierarchy $S$. In particular we use the full separated test input of [the pinned extraction](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Extraction/Limits.lean). Restriction to products in disjoint original time bands alone would not justify §4 for a rotated word. A vanishing iterated upper limit of absolute errors is enough here.

Use the antilinear time reflection $\Theta_0$ including its action on the labels. For each transverse axis $b$ require covariance of $S$ under the proper quarter turn $R_b e_0=e_b,\ R_b e_b=-e_0$, fixing the other axes, with compatible labels. Also require continuum reflection positivity in $x_0=x_b$, with reflection $\Theta_0 R_b$. This last property follows from ordinary reflection positivity and real Euclidean covariance with compatible labels by rotating the half-space through $\pi/4$. It is not inferred from a diagonal transfer on a periodic cube with a translated closing. Only these continuum symmetries are needed for the norm comparison.

Write $\tau_t$ for a time shift and $\Theta=\Theta_0$. At a physical delay $t$ in grid units define
$$
 \begin{aligned}
 C_t(A)&=\sigma((\Theta A)\tau_t A),&
 d_t(A)&=C_t(A)-|\sigma(A)|^2,\\
 C^0_t(A)&=\sigma^0((\Theta A)\tau_t A),&
 d^0_t(A)&=C^0_t(A)-|\sigma^0(A)|^2/\mu .
 \end{aligned}                                                       \tag{3}
$$
Each quantity depends on $P,D$. The limiting ordinary centered pairing is $c_A(t)=S((\Theta A)\tau_t A)-|S(A)|^2$. The two occurrences of a smearing have independent lattice variables, including when the spatial supports agree.

## 3. Which seams can be avoided

Choose centered representatives in all four coordinates. The standard temporal twist $g$ puts a negative sign on the $0i$ plaquettes whose base crosses both the time cut and the $i$ cut, for $g_i=1$. These are the only changed plaquette weights. The representation follows by closing the ordinary transfer with the center flip of the spatial links crossing the $i$ seam. All marks and their stencils can be kept in the interior of one fixed compact physical box before taking the ordered limits. The same is true simultaneously for any fixed finite list of translated, reflected or quarter-turned occurrences. For large enough $P$ the cuts can all be placed outside this box. No changing of representatives inside a marked support is needed.

In the clock $b$, the $0i$ signs with $i\ne b$ are time independent spatial plaquette signs. Their spatial half weights remain positive multiplication operators. The new transfer $K$ is positive by sandwiching the ordinary positive electric kernel between those half weights. The $0b$ sign inserts at closing a flip $V$ of the $0$ links crossing the time seam of the original clock. It is a self-adjoint involution commuting with $K$. Indeed a spatial plaquette meets an even number of flipped links, and the electric action is invariant under simultaneous flips on both cuts. This also explains why the static background can be kept identical in a pair of twists.

For any positive $b$-half word $F$ as above, with $g_b=0$, the finite inequalities are
$$
 \sigma_g((\Theta_b F)F)\ \ge\
       |\sigma_{g+e_b}((\Theta_b F)F)| .                            \tag{4}
$$
For the two signs insert $(I\pm V)/2$ in the long closing gap. With $J$ the marked half-strip, the numerator is a positive scalar times $\operatorname{Tr}(((I\pm V)/2)K^h J^*J)$ for the remaining free length $h$. This is nonnegative since the first two factors commute and are positive in product. An inserted middle free gap can be absorbed in $J$. The mark need not have a positive sign. The denominator is common to both twists. With a mark adjacent to a moved seam one would have to transform the mark as well.

In the original clock the same argument with $P_0$ and $I-P_0$ gives $0\le C^0_t(A)\le C_t(A)$. In addition the marked insertion $F_A$ commutes with all flips. Flip the same seam on each successive slice throughout the open strip. The plaquettes are invariant and the marks are untouched. Equivalently the seam away from the contractible supports acts as a pure gauge there. Thus both rows and columns of the projected trace are neutral. If $w$ is the padded width in ticks, the neutral pairing is
$$
 C^0_t(A)=z^{-1}\operatorname{Tr}
       \big(P_0 Q^{L-2w-tD}F_A^*Q^{tD}F_A\big).
$$
The centered version replaces $F_A$ by $F_A-\sigma^0(A)Q^w/\mu$. Consequently $d^0_t(A)\ge0$ and it is log-convex in the delay on its admissible interval. This follows by Hölder on the nonnegative weighted sums of powers of eigenvalue ratios. Free padding removes null states. The analogous facts hold in the ordinary trace.

**Support hazard.** A spatially smeared cylinder with fixed compact physical support can involve $O(D^3)$ sites on one time slice. This is harmless. Arbitrary momentum projections over an entire spatial torus, supports growing with $P$, and winding loops are outside the claim. After a quarter turn a whole spatial sum can cross the temporal seam. In particular moving a stack of $0i$ signs forward one tick amounts to flipping $i$ links on the intermediate layer at the $i$ cut. A bare fundamental plaquette on either changed stack changes sign. On an identity configuration the sum of the $0i$ half traces on the entire torus changes by $4L^2$ in magnitude. Gauge invariance alone does not permit ignoring this change. A winding fundamental loop can also have a nontrivial electric character. One must prove a separate approximation for such probes, or take a compact spatial cutoff before all volume limits.

## 4. Rotating a marked twist in the limit

### The ordinary contraction

The ordinary Gram kernel $\langle[A],[B]\rangle=S((\Theta A)B)$ is positive semidefinite by the lattice form on independent smearings. Translation defines a symmetric semigroup on the formal positive span. To see contractivity without a large-distance growth input, at finite cutoff use log-convexity of $C_t(A)$ between the two endpoints in ticks $0$ and $L-2w$. Take $w$ an integer physical width times $D$. At the second endpoint cyclicity gives the reflected pair in the reverse order in two adjacent fixed slabs. Thus both endpoint values are eventually bounded by ordinary separated test convergence. For each fixed integer $n$, the interpolation weight $nD/(L-2w)$ tends to zero as $P\to\infty$, so the limiting pairing at $n$ is at most its value at zero. This holds also for zero starting value by replacing each endpoint by a strictly positive upper bound and then sending the initial bound down to zero.

At real delays the pairing is nonnegative by reflecting the half-shifted word. Cauchy–Schwarz gives midpoint log-convexity. Continuity extends the integer bound by bisection. Hence all positive time translations act on the quotient by contractions. On its completion they are strongly continuous by the Gram kernels and self-adjoint, with $T_t=T_{t/2}^2\ge0$. Spatial translations are commuting unitaries. The empty word gives the unit vector $\Omega$. Strict point words and separated compact smearings give the same closed span by continuity, mollification and Riemann sums.

### What a twisted expectation can detect

Fix one transverse direction $b$. Let $U$ denote spatial translation by one physical unit along it. Let $\Pi_b$ project onto the simultaneous fixed space of $T_1$ and $U$ in the ordinary continuum space. For any separated word combination $B$, define
$$
                  h_b(B)=\Pi_b[\tau_m B],
$$
where the integer $m$ is large enough to place all of $B$ at positive times. Its value is independent of that integer. We claim for every twist $g$ that
$$
             \limsup_P\limsup_D |\sigma_g(B)|^2
                               \le \|h_b(B)\|^2.                    \tag{5}
$$
In a common eigenbasis of $Q$ and the flips, let $\lambda_j$ be the positive eigenvalues and $\chi_j(g)$ the signs. On a translated positive slab of width $w$, write $p_j=\lambda_j^L/z$. Then
$$
 |\sigma_g(B)|^2=
 \left|\sum_j p_j\chi_j(g)\lambda_j^{-w}(F_B)_{jj}\right|^2
 \le\sum_j p_j\lambda_j^{-2w}|(F_B)_{jj}|^2
 \le C_n(B)
$$
for any fixed integer $n\ge0$ and large enough $P,D$. The last expression uses the translated word. Its diagonal contribution is the preceding sum. The whole word can be translated within the free room of the cut, by cyclicity and commutation with $Q$. Spatial translations preserve the twisted trace as well. Two parallel seam flips at different positions differ by the vertex gauge equal to $-1$ in the intervening strip. They therefore act identically on the physical slice space. This gives commutation of the flip with spatial translations there.

Apply this inequality to the average of $J$ spatial translates by $0,1,\ldots,J-1$ in direction $b$. Its twisted expectation is unchanged. For fixed $J,n$ all required ordinary products are compact separated tests after the common positive time translation. Take the ordered limits first. Send $n\to\infty$, using strong convergence of $T_1^n$ to the projection onto its fixed vectors. Then send $J\to\infty$ using the mean ergodic theorem for $U$. The two projections commute, giving (5). In particular no estimate uniform over a spatial box growing with $P$ was used.

### A quarter turn on the joint fixed subspace

For fixed word combinations $F,G$ and either sign, the limit
$$
 \lim_{J\to\infty}\frac1J\sum_{j=j_0}^{J}
          S(F\,\tau_{j(e_0\pm e_b)}G)
           =\langle h_b(\Theta F),h_b(G)\rangle=:L_b(F,G)           \tag{6}
$$
is independent of the sign. Here vector shifts use the displayed four-vector, and $j_0$ is any sufficiently large fixed integer to separate the clusters. Indeed translate $\Theta F,G$ separately by fixed integers to the positive half. The pairing then contains $T_1^{j-c} U^{\pm j}$ for a fixed integer $c$. Replacing the time power by its strong limit costs $o(1)$ uniformly in the spatial translate, by commutation and unitarity. The two spatial Cesàro averages converge to the same projection.

Write $R=R_b$. Since $R(e_0-e_b)=e_0+e_b$, covariance and (6) imply $L_b(RF,RG)=L_b(F,G)$. The relation $\Theta R=R^{-1}\Theta$ therefore gives
$$
     \langle h_b(RF),h_b(G)\rangle
               =\langle h_b(F),h_b(RG)\rangle.
$$
This defines a symmetric map on the span of the $h_b(F)$, since a null relation maps into that span orthogonally to itself. It is positive. In fact its quadratic form is $L_b(\Theta R F,F)$. In the minus direction in (6) every sufficiently late summand is nonnegative by reflection positivity about $x_0=x_b$ applied to the half-shifted $F$. On the span of each orbit the map is finite-dimensional, positive and has fourth power the identity. Hence
$$
                         h_b(RF)=h_b(F).
$$
Applying (5) to $B-RB$ proves $\sigma_g(B)-\sigma_g(RB)\to0$ in the ordered sense, without extracting a limiting functional or normalizing a twist.

### Summing the eight terms

Take $B=(\Theta A)A$ in the original clock. Its rotated word is $(\Theta_b R_b A)(R_b A)$. Write $v_g=\sigma_g(B)$, real by the original reflected trace. By (4) and the rotation estimate,
$$
                    v_g\ge |v_{g+e_b}|-o(1)\qquad(g_b=0)
$$
for each direction $b$. Fix one such direction and pair the eight terms. Each pair sum is at least $-o(1)$. The pair containing $v_0$ is at least $v_0-o(1)$ since its singleton partner is nonnegative up to $o(1)$ by using another direction. Together with the original projected upper bound this proves
$$
                 C_0(A)/8-o(1)\le C^0_0(A)\le C_0(A).
$$
Here and below the error has vanishing iterated upper limit in absolute value. Apply the comparison to $A-c1$ and minimize in $c$. The neutral minimizer is $\sigma^0(A)/\mu$ and stays bounded since $\mu\ge1/8$ and $|\sigma^0(A)|^2\le\mu C^0_0(A)$. The errors are uniform on bounded $c$ by expanding the four fixed products in $(\Theta(A-c1))(A-c1)$ and using (5) on their rotation differences. Thus
$$
                 d_0(A)/8-o(1)\le d^0_0(A)\le d_0(A).              \tag{7}
$$
The identical inequalities hold at delay $2na$ by shifting $A$ by $na$ first, for every fixed nonnegative integer $n$. The factor eight is sharp for the sign inequalities alone, since $v_0=1$ and $v_g=0$ for $g\ne0$ satisfy them. This does not prove sharpness for the Wilson local continuum hierarchy.

## 5. Proof of the fixed-distance identity

Write $p=\|T_a|_{\Omega^\perp}\|$. Let $A_c=[A]-S(A)\Omega$, so $c_A(0)=\|A_c\|^2$ and $c_A(2na)=\|T_a^n A_c\|^2$. For $c_A(0)>0$ take each integer $n\ge1$ fixed. Log-convexity of the finite centered neutral form gives
$$
 \left(\frac{d^0_{2a}(A)}{d^0_0(A)}\right)^n
                \le \frac{d^0_{2na}(A)}{d^0_0(A)} .
$$
The ordered upper limit of the right side is at most $8c_A(2na)/c_A(0)\le8p^{2n}$ by (7). Taking roots and sending $n\to\infty$ gives the upper bound in (1).

For the reverse inequality suppose the left supremum in (1) were strictly below $p^2$. Choose $q$ strictly between them. For each $A$ with positive centered norm, arbitrarily large retained $P$ and arbitrarily late retained $D$ there have $d^0_{2a}(A)\le q d^0_0(A)$. At those finite meshes the seminorm $\sqrt{d^0_0}$ and the identity $d^0_0(\tau_a A)=d^0_{2a}(A)$ give
$$
 \sqrt{d^0_0(\tau_a A-pA)}
       \ge p\sqrt{d^0_0(A)}-\sqrt{d^0_{2a}(A)}
       \ge (p-\sqrt q)\sqrt{d^0_0(A)} .
$$
Use the ordinary upper bound from (7) on the left and its lower bound on the right. Pass to the ordinary limits along the witnesses for this one $A$. The result is
$$
      \|(T_a-pI)A_c\|^2\ge (p-\sqrt q)^2\|A_c\|^2/8.                \tag{8}
$$
This extends by density to the entire centered space, including the zero vector. But the positive self-adjoint operator $T_a$ there has $p$ in its spectrum and hence admits unit approximate eigenvectors at $p$. This contradicts (8). This argument is why successful witnesses can be chosen separately for each test. It also explains why the factor eight costs nothing in the final rate.

### Single monomials suffice

Let $\mathcal A$ be a family of individual positive words whose centered vectors have dense linear span in $\Omega^\perp$. For example take products of independent compact smearings in disjoint positive time bands. Mollifying at strict point words proves totality. In a separable space a countable total subfamily suffices. For fixed $A\in\mathcal A$ with $c_A(0)>0$, write $X=T_a$ and let $p_A$ be the upper endpoint of the spectral support of $X$ on $A_c$. This is positive since the heat operator is injective. For $A_j=\tau_{ja} A$ and each fixed nonnegative integer $j$, the reverse triangle inequality for the finite neutral seminorm gives
$$
 \left|\sqrt{\frac{d^0_{2(j+1)a}(A)}{d^0_{2ja}(A)}}-p_A\right|
       \le \sqrt{\frac{d^0_0(\tau_a A_j-p_A A_j)}{d^0_0(A_j)}} .
$$
By (7) the ordered upper limit of the left side is at most
$$
                 \sqrt8\,\frac{\|(X-p_A)X^j A_c\|}{\|X^j A_c\|}
                     \longrightarrow 0 \quad(j\to\infty).          \tag{9}
$$
Indeed the probability measure obtained by weighting the spectral measure by $x^{2j}$ concentrates at $p_A$. For $0<\epsilon<p_A$, compare $[0,p_A-\epsilon]$ with the positive mass in $[p_A-\epsilon/2,p_A]$ to obtain geometric suppression of the first interval. No claim is made that the endpoint is an eigenvalue.

The supremum of the $p_A$ is $p$, since a spectral projection above that supremum kills a total family. Thus (1) still holds with the suprema restricted to $A_j$ from this family. It is enough for each $A$ to have successful bounds at arbitrarily large fixed $j$, followed at each such $j$ by arbitrarily large periods and arbitrarily late meshes there. The separation increment being tested is always $2a$. Neither the input word length nor its internal spacings change. The translates recede from the reflection plane **after** the ordered limits, so this argument does not authorize windows moving with the size of a finite torus.

## 6. Physical consequence and the worker's sufficient condition

By the spectral theorem for the strongly continuous contraction semigroup, the right side of (1) is $e^{-2a m_{\rm OS}}$ where $m_{\rm OS}$ is the bottom of the centered spectrum, with value zero for an empty centered space. If (1) is bounded by $q<1$, the centered norms decay at rate at least $-\log(q)/(2a)$. In particular the zero eigenspace is the constant line. To infer the selected physical bound assume the [selection and continuation data](WILSON_CONTINUUM_ADVANCE.md#5-selection-and-the-physical-ground-state) on the same hierarchy. These include the full-support phase comparison if required, the selected holomorphic contour with joint tempered boundary, dense physical realization with nonnegative energy, and Lorentz covariance. The phase variance tends to zero by the ordinary centered bound. The centered spectral filter at each contour cut gives the physical vacuum projection below the claimed energy, and boosts give the mass bound as in that argument. Equation (1) by itself is an identity on the ordinary reflected space.

To check the worker's sufficient condition, suppose on arbitrarily large retained periods and arbitrarily late retained meshes there that $z^0(L)-1\to0$ and the first neutral physical energy has lower limit at least $r>0$, with $z^0(t)=\operatorname{Tr}(P_0Q^t)$. For any fixed $A$ center its insertion by $\sigma^0(A)/\mu$. Let $M$ be the ordinary trace of two copies of the reflected pair at delay $2a$, separated by one physical unit, in the normalization of [the four-occurrence comparison](WILSON_CONTINUUM_ADVANCE.md#3-the-four-occurrences-are-independent-tests). It stays bounded by ordered convergence and boundedness of the centering coefficient. All occurrences have independent smearing variables. Within the neutral transfer the corresponding normalized fourth moment is at most $M/\mu$. Indeed the reflected block is self-adjoint and commutes with $P_0$, so dropping the restriction adds nonnegative squared matrix elements. The centered thermal-column comparison in that sector gives
$$
 d^0_{2a}(A)\le (\lambda^0_1)^{2aD}d^0_0(A)
       +\sqrt{\mu\, z^0(L)(z^0(L)-1)M}.
$$
Thus (7) and (1) give the rate $r$, without any requirement that charged thermal weight vanish. This verifies the stated implication for the compact smeared domain under §2. It does not independently verify the worker's alternative derivation of contour and field reconstruction from replication.

## 7. Finite checks and limits of the claim

~~~sh
python3 -B -W error scripts/check_wilson_neutral_audit.py | diff -u data/wilson_neutral_audit.json -
~~~

An example illustrates why positivity in the original clock alone is insufficient. Take two orbits of the eight-element group, with points $(i,g)$, $i\in\{0,1\}$. Set $f(i,g)=(-1)^i$, choose a nontrivial sign character $\chi$, and put $\eta=1/100,\ r=1/2$. The kernel
$$
 Q((i,g),(j,h))=\tfrac18\left[
       \tfrac12(1+\eta(-1)^{i+j})+r\,\mathbf1_{i=j}\chi(g+h)\right]
$$
is strictly positive entrywise and positive semidefinite. Its neutral eigenvalues are $1,\eta$, its $\chi$ eigenvalues are $r,r$ and the other characters vanish. On a ring of four steps the neutral numerator for the opposite pair of $f$ is $2\eta^2$, and the ordinary numerator is $2\eta^2+2r^4$. The ratio is $626$ although the mark is invariant under the group. This is a transfer example outside Wilson theory without the transverse comparison.

The checker verifies 49,152 plaquette readings in four clocks, seam moves, the 65,536 eight-character arrays with integer sector weights from zero to three, the two-orbit example and rational norm inequalities. These checks do not establish Wilson dynamics. In particular the bound strictly below one in (1), the extraction itself and the physical continuation data still require independent justification.
