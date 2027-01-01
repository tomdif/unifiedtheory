# A finite-range flow with the determinant variables kept local

29 December 2026 · Derivation for review · [Overview](WILSON_POLYNOMIAL_DISTANCE_WINDOW.md) · [Gauge identity](WILSON_REGULATED_GAUGE_IDENTITY.md)

## 1. Conventions

We work on a large periodic grid in four dimensions until specified otherwise. Write $g=1/B$, $b=B^2$, and use the [link conventions](WILSON_TRANSVERSE_WILSON_SCORE.md#1-coordinates). The boson $x$ is an array of real three-component link logs in scaled coordinates. In formal calculations it is **unrestricted**, including in the longitudinal directions. The two odd fields $c,\bar c$ are three-component vertex arrays with exterior-algebra entries. They have ghost numbers $1,-1$ respectively, with zero ghost number assigned to $x$.

For a graded coordinate $z_i$ of parity $p_i$ use the left derivative $\partial_i$ with rule $\partial_i(hq)=(\partial_i h)q+(-1)^{p_i|h|}h\partial_i q$ on a homogeneous $h$ of parity $|h|$. The total field is $z=(x,c,\bar c)$. A covariance $A$ pairs equal parities, symmetrically for even variables and antisymmetrically for odd ones. Set
$$
 \begin{aligned}
 L_A&=\tfrac12\sum_{ij} A^{ij}\partial_j\partial_i,\qquad
 {\cal H}_A=\exp L_A,\\
 {\cal D}_A(h,E)&=\sum_{ij}(-1)^{p_i(|h|+1)}A^{ij}(\partial_i h)E_j,\qquad
 \Gamma_A(h,q)={\cal D}_A(h,\partial q).
 \end{aligned}                                                       \tag{1}
$$
Linear extension in parity is understood. The cross term in $L_A(hq)$ is exactly $\Gamma_A(h,q)$ by the two product rules. In particular $L_A(z_i z_j)=A^{ij}$. The exponential is finite on polynomials and gives the ordinary Gaussian contractions and the signed odd pairings. For $\langle c\bar c^t\rangle=G$ use blocks $G,-G^t$ in that order, with both like blocks zero. Then
$$
 [ {\cal H}_A e^{-\bar c^t W c}]_{c=\bar c=0}=\det(I+GW)              \tag{2}
$$
for this odd covariance alone. One proof expands in minors, moving the $c$ entries past the $\bar c$ entries. For distinct rows and columns the signed sum of pairings of a product of $k$ factors $-\bar c_{i_l}c_{j_l}$ is the determinant of the matrix $(G_{j_l i_m})_{lm}$. Multilinearity gives (2), including for singular $G$.

Use the [compact filters](WILSON_SMOOTH_LINK_SHELLS.md#1-filters) $M_s$ of length $r=2^s$, and take the covariance $A_s$ to have even block $C_s=(1-M_s)P/\lambda$ and odd blocks given by
$$
                  G_s=(1-M_s)/\lambda .
$$
In formulas at zero momentum use the polynomial extensions, which vanish there. Both increments $\dot C_s,\dot G_s$ are positive semidefinite as real matrices. The odd covariance itself has no probability interpretation. All blocks of $A_s$ have range $O(r)$. For $0\le j\le 2$ all $j$th differences of the blocks of $\dot A_s$ are bounded by $C r^{-2-j}$ by the same symbol integration as for $\dot C_s$. The derivative bounds and the range give absolute row sums $C r^{2-j}$. Time derivatives can be taken on open unit intervals.

## 2. Bare functions and finite polynomials

Put $X_f=g^{-2}(1-\operatorname{Re}U_f)$ for the ordered elementary plaquette on the exponential links. Use $R_e$ for the one-link exponential derivative, and $K=D+Q$ for the generator of a vertex gauge transformation as in the [chart formula](WILSON_TRANSVERSE_WILSON_SCORE.md#1-coordinates). Write
$$
 \begin{aligned}
 V^b(x)&=\sum_f X_f(x)-\tfrac12 |dx|^2-\sum_e\log\det R_e(x)
                         +\tau\sum_{f\parallel f_0} X_f(x),\\
 W(x)&=D^*Q(x),\qquad
 V(z)=V^b(x)+\bar c^t W(x)c.                                         \tag{3}
 \end{aligned}
$$
Here $f_0$ is one chosen positive orientation and $\tau^2=0$. We use $\tau$ only in formal estimates. All terms have positive order in $(g,\tau)$. Work at arbitrary fixed truncation $g^{N+1}=0$. Coefficients are computed by Taylor expansion at zero coupling. Define
$$
 V_s=-\log {\cal H}_{A_s}e^{-V},\qquad F_s=\partial V_s,\qquad
 [h]_s=\frac{{\cal H}_{A_s}(h e^{-V})}{{\cal H}_{A_s} e^{-V}}.       \tag{4}
$$
These operations are well defined in the finite quotient. Besides the face $h=X_f$ we use two local insertions
$$
              h=Q(x)c,\qquad h=\tfrac12[c,c]_g,\qquad
              [v,w]_g=2g\,v\times w                                  \tag{5}
$$
at any single output link or vertex. The latter uses anticommuting components and hence can be nonzero. In a polarized two-ghost evaluation on ordinary vertex vectors $\omega,\zeta$ take the coefficient of $\theta_1\theta_2$ in $c=\theta_1\omega+\theta_2\zeta$ with independent odd scalars. Thus the bare insertion gives $[\omega,\zeta]_g$.

The derivative of (4) in $\tau$ at zero is the sum of the single-face insertions over all translates of $f_0$. The following identities hold in the quotient:
$$
 \begin{aligned}
 \dot V_s&=L_{\dot A_s} V_s-\tfrac12\Gamma_{\dot A_s}(V_s,V_s),\\
 \dot F_{s,i}&=L_{\dot A_s}F_{s,i}-{\cal D}_{\dot A_s}(F_{s,i},F_s),\\
 \partial_s[h]_s&=L_{\dot A_s}[h]_s-{\cal D}_{\dot A_s}([h]_s,F_s).
 \end{aligned}                                                       \tag{6}
$$
For the first use the product rule and that $V_s$ is even. For the second each derivative commutes with $L$, and either differentiated slot of the quadratic term gives the same cross term because $V_s$ is even. For the third apply $L$ to $[h]_s e^{-V_s}$, keeping $[h]_s$ on the left. These arguments apply also for an odd insertion. Spatial derivatives in $F_s$ mean derivatives with respect to field components, prior to setting any field to zero.

## 3. Support, degree and symmetries

Order coefficients first by their degree $n$ in $g$, then by the degree $e=0,1$ in $\tau$. In each force product the two orders are strictly smaller in this ordering, since there is no $(0,0)$ force. For the marks we may first construct the forces. In a fixed order integrate by decreasing field degree, since $L$ lowers it by two. Degree is bounded independently of volume and time. The maximum is $n+1$ for the force and $n+2$ for the face. Indeed a bare vertex of order $n$ has at most $n+2$ fields and each product in the action joins two vertices with two derivatives. The insertions (5) have degree at most $n+1$ by the same reasoning. All these operations terminate at fixed $(N,1)$. These recursions prove that each output in (6), apart from the summed action, has range at most $C_N r$, since each contraction or product adds at most two preceding ranges and one filter range. This includes every source in its time integral at the length of that source. Thus individual coefficients stabilize as the auxiliary torus grows. Spatial supports and all coefficient sizes at length $r$ are at most polynomial in $r$ for fixed orders, also directly by (6) and the row bounds. No volume estimate for the field-independent part of $V_s$ is required.

The following symmetries hold separately in every order and field degree.

* Common proper color rotations act on all fields. In particular no force has a constant term and no scalar face insertion has a linear term.
* Ghost number is preserved with the appropriate charge of each insertion. Adding a constant to $\bar c$ leaves the action and the face insertion unchanged since $D$ kills constants. This holds for unrestricted $x$.
* The action is translation invariant and is invariant under individual coordinate reversals with signs on reversed links. The chosen orientation sum is preserved by these reversals, since changing the traversal of a plaquette to its inverse preserves the real part. Under total coordinate inversion the insertions (5) transform as a link and a vertex, respectively. The single price is invariant under central inversion about its face center. The odd fields transform as vertex scalars under lattice symmetries. All assertions follow at time zero including the transformation of $Q$ by differentiating the group action, and then by invariance of the contractions.

A symmetry at a link midpoint or a face center is a lattice symmetry, since twice that center is integral. In particular a central inversion can be used about the output in a local Taylor estimate.

