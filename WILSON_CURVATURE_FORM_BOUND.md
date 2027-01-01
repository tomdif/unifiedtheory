# Infinitesimal form control of signed Wilson curvature

27 December 2026 · Proof for review · [Midpoint comparison](WILSON_MIDPOINT_DOMINATION.md) · [Random plane estimate](WILSON_RANDOM_PLANE_FORMS.md) · [Coarse version](WILSON_SIGNED_COARSE_CURVATURE.md)

## 1. A bound before any blocking

Use the ordinary four-dimensional Wilson law $\mu_b$ for $SU(2)$ with $b\ge2$, and periodic sides at least $\max(2,\sqrt b)$. Take a face orientation $\mu\nu$ and put
$$
      F_x=\operatorname{Im}U_{x,\mu\nu},\qquad
      U_{x,\mu\nu}=U_{x,\mu}U_{x+\hat\mu,\nu}
                         U_{x+\hat\nu,\mu}^{-1}U_{x,\nu}^{-1}.
$$
For adjoint vector fields put
$$
   \mathcal D_U(h)=\sum_{x,i}|h(x)-\operatorname{Ad}_{U_{x,i}} h(x+\hat i)|^2.
$$
In fact only $i$ transverse to both $\mu,\nu$ are needed here. For any deterministic coefficients $|c_x|\le1$ and any $0<\epsilon\le1$, there are random numbers $0\le W_x(U)\le C$ such that **simultaneously for every pair of real adjoint vector fields** $h,k$,
$$
 \boxed{\begin{aligned}
     \left|\sum_x c_x\, F_x\cdot (h(x)\times k(x))\right|
      &\le \epsilon\big(\mathcal D_U(h)+\mathcal D_U(k)\big)
                          +\sum_x W_x (|h(x)|^2+|k(x)|^2),\\
    \mathbb E_{\mu_b}\exp\left(\frac{\epsilon b W_x}
                                      {C\log^2(2b)}\right)&\le2 .
 \end{aligned}}                                                       \tag{1}
$$
The coefficient $C$ is absolute. The two tests are allowed to depend on $U$. The vector convention uses the imaginary quaternion basis with the usual three-dimensional cross product. Changes in the normalization of the Lie bracket change constants. More generally one can use any prescribed bounded real bilinear tensor in the two fields and the three components of $F$, in the original frames of the starting vertices.

## 2. Proof by using untested directions as the connection

Choose $\mu$ for time. On a fixed step take as $A$ **every** $\nu$-oriented transverse slot, and as $B$ all transverse links in the two other directions. Thus (2) of [the conditional domination proof](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on) applies to the list $F$ on the entire step. The first slice has not been gauge transformed, so the imaginary parts are in the original base frames. The auxiliary normalized links $\widehat Z$ on $B$ give an orthogonal adjoint connection on the two-dimensional planes at fixed $\mu,\nu$ coordinates.

On each plane use [the random plane estimate (2)](WILSON_RANDOM_PLANE_FORMS.md#1-a-form-inequality-for-all-test-vectors-at-once) with the direct sum of two copies of that connection, the six-component field $(h,k)$, and the symmetric off-diagonal matrices giving $c_x F_x\cdot(h(x)\times k(x))$. For instance each component of the cross product is a bilinear form with operator norm at most one. The matrices for the combined vector use half that form and half its transpose. Take allowance $\epsilon/2$. There is no dependence of the matrices or the connection in this step on the tested $F$ beyond the permitted information in the midpoint theorem.

Return from $\widehat Z$ to the original first-slice links. At an untested edge $x y$ the discrepancy satisfies
$$
 |h(x)-\operatorname{Ad}_{\widehat Z_{xy}}h(y)|^2
 \le 2 |h(x)-\operatorname{Ad}_{U_{xy}}h(y)|^2+
                              8|\widehat Z_{xy}-U_{xy}|^2 |h(y)|^2 .
$$
This follows by the quaternion product rule. The second cost has the exponential moment of [the midpoint estimate (3)](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on). Give the other field the same treatment. Each site is charged a bounded number of incident links. By convexity of the exponential the enlarged sum of weights has the moment in (1) after increasing $C$. It remains bounded by an absolute constant. Sum all planes and time steps. Their estimates need not be independent, since every site belongs to exactly one plane for this orientation.

Finally take conditional expectations of the weights over all auxiliary midpoints given $U$. The left side and original gradient costs are now independent of those auxiliary choices for a fixed test. The matrix form holds simultaneously, so it can be averaged in positive order. Jensen preserves the moment inequality. This proves (1) on the original lattice. If the left side is the gauge-invariant contraction and scalar coefficients are fixed, the weights can also be averaged over vertex gauge orbits, by covariance of the inequality and invariance of $\mu_b$.

## 3. Consequences and the scale of the cost

For any random $h,k$ on a common extension of the Wilson probability, put
$E_x=|h(x)|^2+|k(x)|^2$. Then the mean absolute left side in (1) satisfies
$$
 \mathbb E\left|\sum_x c_x F_x\cdot(h(x)\times k(x))\right|
  \le \epsilon\,\mathbb E(\mathcal D_U(h)+\mathcal D_U(k))+
       \frac{C\log^2(2b)}{\epsilon b}
               \sum_x \big(\mathbb E E_x+\operatorname{Ent}(E_x)\big), \tag{2}
$$
where $\operatorname{Ent}(a)=\mathbb E[a\log a]-\mathbb E[a]\log\mathbb E[a]$ when finite. Apply Jensen for log under the density $E_x/\mathbb E E_x$ to the exponential estimate at $x$ and drop zero terms. Another version uses $C\log^2(2b)\sum_x\|E_x\|_2/(\epsilon b)$ instead, by Cauchy.

Taking $|F_x|$ at the outset would usually give a coefficient of order $b^{-1/2}$ even on slowly varying fields. The estimate here uses the sign through the curvature on an entire plane, at the price of the adjustable covariant difference term. It does not assert that the corresponding random Schrödinger operator has a strictly positive lower bound. In particular fixed finite-moment control at a site leaves the possibility of large weights at exceptional locations.
