# Signed curvature control for the actual coarse field

27 December 2026 · Proof for review · [Bare estimate](WILSON_CURVATURE_FORM_BOUND.md) · [Stack moments](WILSON_STACK_ENERGY_MOMENTS.md) · [Covariant expansion](WILSON_COVARIANT_TAYLOR_FORM.md)

## 1. Result and setup

Use the [normalized Wilson stack](WILSON_PINNED_ENERGY.md#1-model-and-conclusion) with $J\ge1$ doublings at the same $b$, $N=2^J$, final $V$, and no extra retained links. Require fine periods divisible by $N$ and at least $\sqrt b$, $b\ge P$ where $P=C N^a$ can increase a fixed number of times. Work on original fields except where the simultaneous tree section is specified. Use the gauge convention $U_e\mapsto R_s U_e R_t^{-1}$ and adjoint vectors at **vertices** throughout. The final vertex difference energy is $\mathcal D_V$ as in [the bare estimate](WILSON_CURVATURE_FORM_BOUND.md#1-a-bound-before-any-blocking).

Fix an orientation $\mu\nu$ and deterministic $|c_x|\le1$. With $0<\epsilon\le1$ there are weights $0\le W_x(V)\le P$ such that simultaneously for all final adjoint vector fields $h,k$,
$$
 \boxed{\begin{aligned}
 \left|\sum_x c_x\operatorname{Im}V_{x,\mu\nu}
                                \cdot(h(x)\times k(x))\right|
   &\le \epsilon(\mathcal D_V(h)+\mathcal D_V(k))+
                                      \sum_x W_x(|h(x)|^2+|k(x)|^2),\\
        \mathbb E\exp\left(\frac{\epsilon b W_x}
                                    {P\log^2(2b)}\right)&\le2 .       \tag{1}
 \end{aligned}} 
$$
The expectation is under the **true** output law. The proof relates signed curvature to the bare face fields and a list of centered noises. Using just absolute deviations in this step would lose a power of $\sqrt b$.

## 2. Linear identities on a bounded neighborhood

For a pin $e$ giving output $Q_e$ from the quaternion mean $M_e$ put
$$
                  \eta_e=\frac{\operatorname{Im}(Q_e \overline{M_e})}
                                      {D(|M_e|)} ,
$$
using quaternion conjugation, also at zero. This is an adjoint vector at its **starting** vertex. It has length at most one. Before fixing the section the noises in one step are independent given the earlier levels. Each has a symmetric law conditional on the parents, because $Q_e$ relative to the polar mean has density depending only on its scalar part. At zero mean $\eta_e=0$. The bound
$$
            |\eta_e|^2\le 2 p_e/\alpha_e
$$
follows from $1-z^2\le2(1-z)$ and $r(t)\le1$. Thus by [the pin Laplace estimate](WILSON_FACE_LAPLACE_ORDER.md#3-consequences-for-the-actual-stack) these variables satisfy (1) of [the plane inequality](WILSON_RANDOM_PLANE_FORMS.md) conditionally on all earlier levels. Indeed the even scalar moments of a projection on a unit vector are at most $C^m m! b^{-m}$ at order $2m$ by the exponential moment of the square. Expand the scalar exponential, using symmetry and $(2m)!\ge (m!)^2$, and multiply over slots.

Now use the tree section, writing $F_f^j$ for the face vectors at level $j$ there. All base points, including pin origins, are assigned by floor to the final cell of their starting vertex. For a final face $f$ based at $x$ there are deterministic real coefficients such that
$$
 F_f^J = \sum_g a_{fg}\,\tau_{x,x(g)} F_g^0+
          \sum_e d_{fe}\,\tau_{x,x(e)}\eta_e + R_f .                 \tag{2}
$$
Use individual lifted locations and periodize after evaluating, including repeated terms if necessary. The transport $\tau_{x,z}$ is the adjoint product of $V$ along ordered paths from $x$ to $z$. All arguments lie at bounded distance in final coordinates, the coefficient sums and counts in a row or column are polynomial, and
$$
          |R_f|\le P,\qquad \mathbb E\exp(b |R_f|/P)\le2 .           \tag{3}
$$

For a proof, on a bounded cover patch at $x$ use the ordered-path gauge with rotations constant in each final cell as in [the lift comparison](WILSON_COVARIANT_VELOCITY.md#3-the-actual-stationary-derivative). In those frames every link used at any level is compared with identity by the local frame estimate. More precisely its distance to identity is bounded by its own deviation from the canonical lift plus a bounded multiple of the local final face sum. Use one frame for the whole calculation of this face. Write $u^j$ for the imaginary parts of links in that frame, $d$ for the linear curl and $Q$ for the linear path average. Taylor expansion about identity gives
$$
      F^j=d u^j+O(\text{local squares}),\qquad
      u^{j+1}=Q u^j+\eta^{j+1}+O(\text{local squares}).
$$
Here each local square is a squared distance to identity and each estimate costs a fixed finite multiple of their sum on the indicated stencil. The derivative of the pin denominator does not change the linear term. These estimates hold for all fields by a boundedness argument when any stencil entry is outside a fixed small chart.

There is an exact local matrix identity $d Q=S d$. To obtain a row, take the four coarse edge paths of a plaquette, averaging independently over their finite choices. Each resulting oriented closed walk equals a bounded sum of elementary face boundaries by sorting its signed coordinate steps on the cover. The linear integrals over backtracking cancel. Thus $S$ has bounded range, row and column sums at each one-step scale. Substituting gives
$F^{j+1}=S F^j+d\eta^{j+1}+O(\text{local squares})$. Iterate. The range in final cells is bounded by a geometric sum of spacings. At most $C^{J+1}$ terms with multiplicity or absolute coefficient cost arise, hence a polynomial. The rotations of the chosen frame are precisely the transports in (2). By [the simultaneous moment estimate](WILSON_STACK_ENERGY_MOMENTS.md#3-one-exponential-inequality-including-the-transformed-variables), the sum of the squared deviations from the lift and the squared final face chords on the bounded patch has an exponential moment with scale $P/b$. This proves (3), including the case of identified links on short periods.

## 3. Moving the tests to the origins of the signed terms

In the contraction in (1), transport $h(x),k(x)$ to the base cell $z$ of the individual entry on the right of (2). Replace them by $h(z),k(z)$. Along the bounded path the discrepancy is bounded by the sum of the corresponding covariant differences. By $2ab\le s a^2+s^{-1}b^2$ the replacement costs at most
$$
         \tfrac{\epsilon}{2}\big(\mathcal D_V(h)+\mathcal D_V(k)\big)
                       +\sum_z W'_z(|h(z)|^2+|k(z)|^2).
$$
Indeed telescope the two factors separately, pairing the difference with the other field at one endpoint times $|F_g^0|$ or $|\eta_e|$. Use $s$ an inverse polynomial times $\epsilon$ and sum with the coefficient and overlap bounds. The weights can be taken bounded by $P/\epsilon$ and satisfy $\mathbb E\exp(\epsilon b W'_z/P)\le2$ by the original price estimates and Jensen. Include (3) in this error with the same bounds.

After this replacement the coefficients multiplying the scalar triple products are deterministic. Group them by orientation and by pin level and direction, placing each entry at its actual finest vertex. Any duplicates at that vertex are summed. Each of the resulting coefficient lists has maximum at most $P$, and there are at most $P$ lists. There are no remaining transports in the coefficients.

## 4. Applying the plane estimates

Extend $h,k$ as constant vectors in the section on the finest vertices of each final cell, denoting the copies by $h^0,k^0$. Undo the tree gauge by rotating these vectors back to the original frames. Each term just obtained is now a triple product in the original gauge. This is valid because pin noises also transform by the rotation of their starting vertex, which is a finest vertex. The copied test vectors may depend on the full history.

For the original face lists apply [the bare estimate (1)](WILSON_CURVATURE_FORM_BOUND.md#1-a-bound-before-any-blocking). For each pin list use (2) of [the random plane proof](WILSON_RANDOM_PLANE_FORMS.md#1-a-form-inequality-for-all-test-vectors-at-once) on coordinate planes of the finest lattice, with the actual finest connection, conditionally on all levels before that observation. It is permitted to use this connection since it is already revealed. Fill unused sites with zero. The conditional moment assumption was proved in §2. Both applications are simultaneous in the test, so dependence of $h^0,k^0$ on later variables causes no loss. Divide each coefficient list first by its polynomial upper bound and use allowance $\epsilon/P_1$ for a sufficiently large polynomial $P_1$.

To pay for derivatives, in section coordinates
$$
 \mathcal D_{U^0}(h^0)\le 2 N^3\mathcal D_V(h)
                     +8\sum_e |U_e^0-\bar U_e|^2
                                          |h(x(t_e))|^2 .
$$
Indeed only the crossing edges contribute for the canonical lift, $N^3$ per final edge, and the discrepancy of unit-quaternion adjoints costs at most twice the chord. The same holds for $k$. Thus after choosing $P_1$ the gradient costs total at most the remaining $\epsilon/2$. Sum the weights per cell and across the lists. There are polynomially many summands per cell. The moment bound in (1) follows with an enlarged polynomial by Jensen for the sum and the [stack energy bound](WILSON_STACK_ENERGY_MOMENTS.md). Average the weights conditionally on $V$ at the end.

For completeness, the bound $P/\epsilon$ above need not grow for a small allowance in the stated result. Each replacement term can also be bounded by a fixed multiple of the sum of the two endpoint squares using just the norm-one bound on the signed entry. For each such elementary comparison use this bound instead of the squared-discrepancy estimate whenever the magnitude of the signed entry exceeds $s$. On that event a constant cost may be charged to the endpoints. To see the required moment at very small $s$, use the stronger crude cost proportional to the **magnitude** of that entry, at most its square divided by $s$ on this event. The resulting weights are bounded by $P$ and have the previously stated exponential moment. The other weights were already bounded independently of $\epsilon$. This proves (1).
