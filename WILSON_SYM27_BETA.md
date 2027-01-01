# The logarithmic coefficient of the sym27 saddle determinant

23 December 2026 · Research proof for review · [Classical induction](WILSON_SYM27_CLASSICAL.md) · [Quadratic locality](WILSON_SYM27_LOCALITY.md) · [Fixed-depth integral](WILSON_SYM27_INTEGRAL.md) · [Route D, Wave 19](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE19_CLOSING_UV_LOCAL_BETA_AND_SLICE_BRIDGE.md)

## 1. What is being computed

Use $SU(2)$ quaternions, $S_W=\sum_p(1-\operatorname{Re}U_p)$, $b=4/g^2$ and the [sym27 polar pins](WILSON_SYM27_CURVED.md#1-which-action-is-being-controlled) with a fixed $4\le\alpha<\infty$. Work on the cover in four Euclidean dimensions. Write $A_j$ for the regular stationary action after $j$ steps, in units of the common leading coefficient. Use its local series from the [classical induction](WILSON_SYM27_CLASSICAL.md). For a constant abelian curvature in plane 12 put
$$
 U_{x,\mu}(B)=\exp\{\mathbf i B(x_1\delta_{2\mu}-x_2\delta_{1\mu})/2\}.
$$
Here $\mathbf i$ is a unit imaginary quaternion and $B$ is the **angle** on a plaquette. In particular the coefficient of $B^2$ in the Wilson density is $1/2$. Write $[B^2]$ for one half the second derivative at zero.

Let $K_j(B)$ be the fine-link tree-slice pivot in the next stationary elimination, with coarse curvature $B$ and fine curvature $B/4$. Take left exponential coordinates at the stationary point. Define
$$
 d_j=[B^2]\,\tfrac12\tau_c\log K_j(B),\qquad \Delta b_j=-2d_j,          \tag{1}
$$
where the trace is per coarse site, including all colors. The minus sign measures the **decrease** in the inverse coupling under blocking. Determinants and their derivatives here are bulk densities. A finite torus can also have contributions winding around the torus.

The claim is that there are real constants $c_j$ with $\sup_j|c_j|<\infty$ such that
$$
 \boxed{\displaystyle
       \Delta b_j=\frac{11}{3\pi^2}\log 2+2(c_{j+1}-c_j).}              \tag{2}
$$
Consequently the sum over any $n$ successive steps is $11 n\log 2/(3\pi^2)+O(1)$ uniformly in the starting step and $n$. At one loop the incoming determinant density also has to be evaluated at the stationary field. On this particular background its $B^2$ coefficient passes through unchanged, since the cell volume $16$ cancels the square of $1/4$. Thus the sum in (2) is the coefficient for the full stationary determinant. The individual increments need not equal their average. The formula does not fix the sign of any specified early increment.

The numerical factor is the usual pure-gauge one in Wilson units. For comparison see the background-field lattice calculations by [Lüscher and Weisz](https://arxiv.org/abs/hep-lat/9505011). The issue addressed here is why it occurs for this **particular blocking map** with nonlinear, changing incoming actions. We use a small auxiliary mass in a comparison of two gauges. The integrated mass error has to vanish even after taking two curvature derivatives.

This is a statement about the Gaussian term in the stationary expansion. It gives no uniform bound on the error of that expansion when the number of doublings grows with $b$. It does not by itself establish an interacting continuum theory or a gap.

## 2. Stationary background and Hessians

The pin sends $U(B/4)$ to $U(B)$ for small $|B|$. Indeed the ratio of each path product to the straight one is an abelian phase determined by projected area. Reflection of the transverse deviations pairs opposite phases with the same weight. The real average is positive near zero. The straight product has the displayed coarse field. The same argument applies successively. At the fine end the Wilson equations hold by cancellation of the two opposite staples for each plane.

More generally every $A_j$ is stationary there. For the neutral variation, each closed word depends on abelian increments whose sum for a constant added link in any direction is zero on the cover. The derivative per link is independent of position by translation up to gauge. Summing occurrences in each translated word therefore gives zero. Constant rotations about $\mathbf i$ rule out a derivative in either charged color. The argument applies to face insertions by opening them in the derivative, or differentiating their abelian phases. Absolute convergence including polynomial factors in the length justifies the calculation.

Let $Q_j(B)$ be the Hessian of $A_j$ there. Set
$$
 (D_B h)_{x,\mu}=\operatorname{Ad}_{U_{x,\mu}(B)} h_{x+e_\mu}-h_x,\qquad
 G(B)=D_B^*D_B,\qquad H_j(B)=Q_j(B)+D_BD_B^*.
$$
Since the action is gauge invariant and stationary, $Q_j(B)D_B=0$. At zero flux $Q_j(0)$ is the [flat precision](WILSON_SYM27_LOCALITY.md#1-result). In particular $H_j(0)$ is comparable to the scalar lattice Laplacian on every component, and
$$
 H_j(0,p)=|p|^2 I+O(|p|^3)
$$
uniformly in $j$, in link starting-vertex coordinates. All fixed momentum derivatives needed below are bounded uniformly.

Write $L=2$, $N=L^4$, $D=D_{B/L^2}$, $D_c=D_B$, and $P$ for the derivative of the polar map at the fine field, in left coordinates. Let $R$ restrict sites to cell roots. Gauge covariance gives $PD=D_cR$. At these fields the joint Hessian for fine variation $a$ and coarse variation $v$ has form
$$
 \langle(a,v),\mathcal Q(a,v)\rangle
   =\langle a,Q_j(B/L^2)a\rangle+\alpha\|Pa-v\|^2.                    \tag{3}
$$
This follows because the pin mismatch is exactly zero. Its fine pivot on the subspace with vanishing tree links is $K_j(B)$. The Schur complement there is $Q_{j+1}(B)$.

Here are details of this last identification. At any fixed depth the constant fields on the entire stack are in the stationary chart after tree gauge for sufficiently small flux. In the trees every remaining ratio to the pullback is a closed-path difference with bounded area at this fixed depth. The [fixed-stack stationary uniqueness](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack) and the construction of the regular actions identify the germs. For the latter, the concatenated stationary history is also in this chart for fixed depth as the maximum curvature goes to zero, by the construction at every group. Differentiating after each stationary elimination gives precisely the stated Schur identity. One can first work on periodic lattices. For rational $B/(4\pi)$ take periods divisible by all necessary denominators, also at finer scales, so the symmetric gauge is periodic. Take these periods to infinity. At fixed depth the Hessians periodize by the word estimates and the positive tree pivots have exponentially local inverses, uniformly in the periods. The kernel identities therefore pass to the cover. Continuity in the flux in the phased kernels of §3 gives the identities for all sufficiently small real flux at that depth. Only derivatives at zero will be needed.

The tree pivot at $B=0$ has a uniform positive lower bound by the [pinned comparison](WILSON_SYM27_CURVED.md#4-the-stationary-branch-and-its-precision). At small real flux it stays gapped. For example lift a flat strictly positive inverse square root by parallel transport and also lift its inverse. Their products differ from identity by a small row and column norm by the path comparison in the [curved calculation](WILSON_SYM27_CURVED.md#3-local-operators-in-a-curved-field). Conjugating the actual pivot by the lifted inverse square root has the same property. Equivalently use the phased products in §3. Taking tree links fixed at their original values or fixing them to one by a background gauge transformation gives the same determinant.

## 3. Traces with magnetic translations

The complexified adjoint representation splits into charges $q=0,2,-2$. The sum of the three complex traces is the original real trace. With $x\wedge y=x_1y_2-x_2y_1$, a charge kernel in lattice units has form
$$
 (T f)(x)=\sum_y e^{i q B x\wedge y/2}\,T_B(y-x) f(y),
 \qquad T(B,p)=\sum_z T_B(z)e^{i p\cdot z}.
$$
In cell coordinates parallel transport internal frames to the root first, using paths within the cell. Fine objects then have the same phase in **coarse units** as coarse objects. The residual coefficients depend on the cell displacement, the two species and $B$. This follows by translating each path to the origin, factoring off the endpoint phase. All kernels of (3) have exponential coefficient bounds including arbitrary fixed numbers of $B$ derivatives at small real flux, uniformly in $j$. For the Hessians this follows by marking two variations in the word expansion. Undifferentiated faces remain small. A fixed number of further derivatives on them opens at most that many additional insertions. Differentiation of other phases after removal of the endpoint phase costs powers of $C(1+n+4k)^2$ for a word of $n$ steps and $k$ insertions. These are absorbed by the spare exponential and the smaller curvature radius. This only requires smoothness to finite order in real $B$.

The trace $\tau$ is the ordinary internal trace of the diagonal coefficient, or the integral of the symbol trace with measure $d^4p/(2\pi)^4$ over $[-\pi,\pi]^4$. It is cyclic, also between species when both products are traceable per cell, by summing opposite displacements. A fine-translation-covariant trace counts $N$ times its fine-site value when taken per coarse site. Products of symbols use the twisted convolution $\star$. In fact displacement pair $u,v$ carries the extra factor $e^{iqB u\wedge v/2}$. Thus through order two the product is
$$
 f\star g=fg-\frac{i q B}{2}(f_1g_2-f_2g_1)
 -\frac{q^2 B^2}{8}(f_{11}g_{22}-2 f_{12}g_{12}+f_{22}g_{11})
 +O(B^3),                                                            \tag{4}
$$
where the subscripts are momentum derivatives. The $B$ dependence of $f,g$ is retained on the right. A factor of order $h$ in this product differentiates each symbol $h$ times.

We specify the determinant manipulations used below. Write $\ell(T)=\tfrac12\tau\log(T^*T)$ for invertible square operators, agreeing with $\tau\log T$ for positive $T$. At fixed $B$ its derivative along an invertible path is $\operatorname{Re}\tau(T^{-1}\dot T)$ by cyclicity and the resolvent formula for the logarithm. This also proves the product rule for $\ell$ by differentiating along a path of factors, with the constant fixed at identity. For the triangular operations below one needs only unitriangular paths (their derivative has zero trace after multiplication by the inverse), positive paths, and changes of orthonormal bases. In particular the rule applies to Schur elimination and the triangular ghost factors, with diagonal constant scalings included explicitly up to $B$-independent terms. The same derivative argument works when a triangular factor multiplies an arbitrary fixed invertible matrix.

At fixed positive regulator every inverse used below exists for sufficiently small $|B|$, potentially depending on that regulator. To justify this and taking $[B^2]$, start with the exponentially local inverse at $B=0$ from the invertible flat symbol on the compact momentum torus. Twist it by the common endpoint phase. The two products with the true kernel are identity plus errors tending to zero in an exponentially weighted absolute kernel norm, by (4) or the displacement formula. The norm is submultiplicative for real $B$, and the two Neumann series give a common inverse. Fixed-order derivatives of this inverse in phased coefficients follow by differentiating the twisted equation, shrinking the exponent finitely many times. More explicitly a difference quotient of products uses the bound $|u\wedge v|\le |u|_1|v|_1$, absorbed by any spare exponential. Applying the bounded inverse and iterating gives the derivatives. For positive operators positivity follows as for the pivot at the end of §2. Integrating the derivative along the positive segment from identity to the operator proves the same smooth trace assertion for logarithms. At fixed regulator the segment has a uniform flat gap and the argument applies on its compact parameter set. We will differentiate in ordinary parameters at fixed $B$, then extract $[B^2]$. No formula differentiating a log trace as if the product were independent of $B$ is used.

## 4. Comparing two gauges with matched masses

In one set of lattice units define the auxiliary density
$$
 W_j(B,m)=\tfrac12\tau\log(H_j(B)+m^2 I)-\tau\log(G(B)+m^2 I),
 \qquad w_j(m)=[B^2]W_j(B,m).                                        \tag{5}
$$
We prove
$$
             d_j=\lim_{m\downarrow0}\{w_j(m/L)-w_{j+1}(m)\}.           \tag{6}
$$
The mass in (5) serves only to make the zero-flux expansion well defined. Taking the limit at fixed nonzero flux is unnecessary and could encounter unstable modes.

### 4.1 Interpolation

Use cell units from now through §5. Use rooted frames as in §3. Let $J$ inject fine site fields with the root omitted by putting zero at the root. Let $E$ extend a root value constantly through its cell in these frames. Put $X=(J,E)$ so that a fine gauge parameter is $X(f,h)=Jf+Eh$. It has root value $h$. In appropriate ordering $X$ is unitriangular. Define
$$
 \mathcal D(f,h)=(D X(f,h),D_c h),\qquad
 \mathcal L_t(a,v)=
  \begin{pmatrix}
    J^*D^*a\\
    (1-t)E^*D^*a/L^2+t D_c^*v
  \end{pmatrix},\qquad 0\le t\le1.
$$
Thus $\mathcal Q\mathcal D=0$. With $\mu=m^2$, let
$$
 \begin{aligned}
   M_t&=\operatorname{diag}((1-t) I_a/L^2,t I_v),\\
   Y&=\begin{pmatrix}J^*\\E^*/L^2\end{pmatrix},&
   Z_t&=(1-t)Y X/L^2+t\operatorname{diag}(0,I_h),\\
   A_t&=\mathcal Q+\mathcal L_t^*\mathcal L_t+\mu M_t,&
   T_t&=\mathcal L_t\mathcal D+\mu Z_t,\qquad
   \mathcal W_t=\tfrac12\ell(A_t)-\ell(T_t).
 \end{aligned}                                                       \tag{7}
$$
Here $A_t$ is a joint link matrix just in this comparison, distinct from the actions indexed by integer depth. The ghost matrix $T_t$ need not be symmetric. We check invertibility and the needed estimates in §5. The factor $L^2$ in the gauge condition matches the low-momentum divergence in four dimensions.

At $t=1$ the ghost is upper triangular with diagonal
$J^*D^*D J$ and $D_c^*D_c+\mu$. In the links change variables to $a=a_0+D J f$ with the tree components of $a_0$ zero. The tree rows of $DJ$ form a triangular matrix with orthogonal diagonal blocks of determinant of modulus one, since a vertex can be added after its parent. This change thus costs zero log determinant. The first gauge condition is $J^*D^*a_0+J^*D^*DJ f$. Shifting $f$ eliminates its cross term. The log determinant from this gauge square, with its factor $1/2$, cancels the first ghost determinant. Using the Schur complement of (3) now gives
$$
       \mathcal W_1=\tfrac12\tau_c\log K_j(B)+W_{j+1}(B,m).             \tag{8}
$$

At $t=0$ shift $v$ by $Pa$. The only leftover from $v$ is constant. The fine link operator is $Q_j(B/L^2)+D C D^*+\lambda I$ with
$$
   C=Y^*Y=JJ^*+EE^*/L^4,\qquad \lambda=\mu/L^2 .
$$
The ghost is $Y(D^*D+\lambda I)X$. Write $G_f=D^*D$. Up to $B$-independent constants,
$$
 \mathcal W_0=N W_j(B/L^2,m/L)+
 \tfrac12\{\ell(G_f+\lambda C^{-1})-\ell(G_f+\lambda I)\}.            \tag{9}
$$
Indeed $H_j(B/L^2)D=D G_f$, so replacing $D D^*$ by $D C D^*$ in the positive massive link determinant changes its logarithm by
$\ell(I+(C-I)G_f(G_f+\lambda I)^{-1})$.
To see this, interpolate the positive $C$ linearly from $I$ and use cyclicity and the identity for the inverse on the $D$ factor, or perform triangular elimination with $I+UV$ and $I+VU$. The displayed operator is $C(G_f+\lambda C^{-1})(G_f+\lambda I)^{-1}$. Both $C$ and the two outside ghost factors contribute constants only. In (9) insert $N=L^4$ **before** taking the coefficient in the coarse angle. It cancels the factor $L^{-4}$.

### 4.2 A Ward identity for the interpolation error

In this paragraph write $A,T,\mathcal L,M,Z$ for the matrices at $t$, dots for $t$ derivatives and all traces per coarse cell. From (7)
$$
                A\mathcal D=\mathcal L^* T+\mu(M\mathcal D-\mathcal L^*Z).
$$
Differentiate $\mathcal W_t$ at fixed $B$. The exact cancellation of the mass-free terms gives
$$
 \dot{\mathcal W}_t=\mu\,\operatorname{Re}\tau_c
   \left\{\dot{\mathcal L} A^{-1}
        (\mathcal L^* Z-M\mathcal D) T^{-1}
       +\tfrac12\dot M A^{-1}-\dot Z T^{-1}\right\}.                  \tag{10}
$$
Traces on different spaces here are added as scalars. This follows by substituting
$A^{-1}\mathcal L^*-\mathcal D T^{-1}
 =\mu A^{-1}(\mathcal L^* Z-M\mathcal D)T^{-1}$
in the derivative. These are operator products with the phases included.

## 5. Vanishing of the two regulator errors

We give details since the prefactor $\mu$ alone does not suffice. Near zero momentum use $r=|p|+m$ and $0<m\le m_0$. Constants may be taken for fixed $j$ in this section. Use a constant orthogonal splitting into low and high subspaces in each of the three spaces as follows.

* For gauge parameters and gauge conditions in (7) the low subspace is the $h$ component.
* For joint links the low subspace is
$$
                \mathcal U u=(a_{\xi,i}=u_i/L,\ v_i=u_i)
$$
for all cell offsets $\xi$.
* For $G_f+\lambda C_s$ with $C_s=(1-s)I+s C^{-1}$ the low subspace consists of the constant fine-site values in the rooted cell frames.

Write $\sigma=1$ for a low index and $\sigma=0$ for a high one. We claim for $P=A_t,T_t,G_f+\lambda C_s$ the following bounds in constant blocks, uniformly in $s,t$,
$$
 \left|\partial_p^\nu[B^i] P^{-1}_{ab}\right|
 \le C_\nu r^{-\sigma_a-\sigma_b-2i-|\nu|},\qquad 0\le i\le2 .         \tag{11}
$$
Here $[B^i]$ acts on the phased inverse symbol. Away from zero the estimates mean uniform boundedness, for the finite set of derivatives used. The proof starts at $B=0$.

For $G_f$ the fine aliases have one small eigenvalue $4\sum_i\sin^2(p_i/(2L))$ and the others are strictly positive near zero. Its small eigenspace approaches the constant subspace to order $O(|p|)$ since the low plane wave in the cell has entries $\exp(i p\cdot \xi/L)$. The added matrix is uniformly comparable to $\mu I$. This proves the block inverse bounds at order zero for this case by comparing the quadratic form with $r^2\|\mathrm{low}\|^2+\|\mathrm{high}\|^2$.

For $T_t$ first set $\mu=0$. Its high diagonal is $F=J^*G_f J$, bounded below by the grounded Dirichlet estimate. Its low Schur complement equals
$$
       (1-t)L^{-2}(E^*G_f E-E^*G_f J F^{-1}J^*G_f E)+t G_c ,
                  \qquad G_c=D_c^* D_c .                             \tag{12}
$$
For $p\ne0$ the parenthesis is the inverse of the root entry of $G_f^{-1}$ by the triangular change to $X$, since $R X=(0,I)$. That entry is $N^{-1}$ times the sum of the $N$ inverse alias eigenvalues. Thus the parenthesis is $L^2 |p|^2+O(|p|^4)$, while $G_c=|p|^2+O(|p|^4)$. All high-low and low-high blocks vanish at zero. Restoring $\mu$ changes the low Schur complement by $\mu+O(\mu |p|+\mu^2)$, since $E^*E=L^4 I$ and $(Z_t)_{hh}=I$. This proves the inverse estimates by the two-block inverse formula and compactness off zero, for all sufficiently small $m$.

For $A_t$ consider first the positive form
$$
   B_0(a,v)=\langle a,Q_j(0)a\rangle+\alpha\|Pa-v\|^2+\|J^*D^*a\|^2
$$
at flat background. At $p=0$ its kernel consists of $\mathcal U u$. In fact nonconstant zero-action fine modes are gradients there, every gradient can be grounded by subtracting a constant potential, and the grounded gauge term removes them. Constant fine vectors map to $L$ times their value. At $p\ne0$ the only possible zero of this form is a residual gauge direction $\mathcal D(f,h)$ with $f=-F^{-1}J^*G_f E h$. By (12) the remaining gauge condition excludes it.

For a quantitative proof suppose the lower comparison with $r^2\|\mathrm{low}\|^2+\|\mathrm{high}\|^2$ fails as $p,m\to0$. Write $y=\mathcal U u+w$ with $w$ high and normalize $r^2|u|^2+\|w\|^2=1$. Take a subsequence so that $r u\to z$, $w\to w_*$, $p/r\to\omega$, $m/r\to\eta$ and $t$ converges. Every nonnegative term tends to zero. The restriction of $M_t$ to $\mathcal U$ has form $I$ in the $u$ coordinate, so $\eta z=0$. If $\eta=0$, $|\omega|=1$. On the lowest fine alias the transverse part of $a$ costs at least a constant times $|p|^2$ times its squared norm by the flat precision bound. The low alias of $r a$ tends to $\sqrt N\, z/L$ and its gradient line tends to the line of $\omega$. Thus $z$ must be parallel to $\omega$. But
$$
           E^*D^*(a_{\xi}=u/L)/L^2=D_c^*u
$$
exactly at every flat cell momentum, since only $L^3$ seam links in each direction survive in the sum. On $w$ the last gauge row costs $O(|p|)\|w\|$ in amplitude. Vanishing of that row gives $\omega\cdot z=0$, hence again $z=0$. Now the contribution of $\mathcal U u$ to each square tends to zero, since at flat momentum zero it vanishes and its squared form is $O(|p|^2+\mu)|u|^2$ by positivity and smoothness. Thus $w_*$ lies in the zero-momentum kernel and is high, a contradiction. Compactness away from zero completes the comparison and gives the order-zero inverse bounds for $A_t$.

For all three matrices the direct blocks satisfy
$$
 \left|\partial_p^\nu[B^i]P_{ab}\right|\le
        C_\nu r^{\sigma_a+\sigma_b-2i-|\nu|}.
$$
At $i=0$ this uses the low-low second-order zeros just proved or explicit in (7), and the cross-block first-order zeros. For $i\ge1$ bounded derivatives suffice. Differentiate the ordinary inverse for $i=0$, then solve $P\star P^{-1}=I$ successively at $i=1,2$ by (4). Each ordinary derivative costs at most one inverse power of $r$, and each order in the product costs two in total. At every intermediate index the positive weight of a direct block cancels the negative weight of an inverse block. This proves (11), including momentum derivatives by the same argument.

For $\dot M,\dot Z$ the low-low blocks are zero,
$$
  \mathcal U^*\dot M\mathcal U=0,\qquad (\dot Z)_{hh}=0 .
$$
Indeed $N/L^4=1$. The same cancellation holds for $C^{-1}-I$ on the constant fine-site space since $C=X\operatorname{diag}(I,L^{-4}I)X^*$ gives $E^* C^{-1}E=L^4 I$. These constant matrices are independent of momentum and flux in the rooted frames. By (11) the last two terms of (10), and the derivative in $s$ of the log trace with $G_f+\lambda C_s$ in (9), have $[B^2]$ integrands bounded by $C\mu r^{-5}$ including the prefactors.

For the first term in (10), put $K=\mathcal L^* Z-M\mathcal D$. At flat flux $\dot{\mathcal L}$ has only a low row, annihilates $\mathcal U$ for **all** momenta by the seam identity, and is $O(|p|)$ on its high columns. The low link row of $K$ is $O(|p|)$. At zero momentum $\mathcal L\mathcal U=0$, and pairing the weighted constant links with $\mathcal D$ sums a fine or coarse gradient to zero. Consequently the bounds for $\dot{\mathcal L}_{ab}$ and $K_{cd}$ are respectively
$$
   C_\nu r^{\sigma_a+\sigma_b-2i-|\nu|},\qquad
   C_\nu r^{\sigma_c-2i-|\nu|}
$$
at order $i$ and derivative $\nu$. Bounded derivatives suffice for $i\ge1$. In $\dot{\mathcal L}_{ab}(A^{-1})_{bc} K_{cd}(T^{-1})_{da}$ the total order before the two flux derivatives is at worst $-\sigma_d\ge-1$. Equations (4) and (11) therefore give the same $C\mu r^{-5}$ bound as above. Since
$$
           m^2\int_{|p|\le1} (|p|+m)^{-5}d^4p=O(m),
$$
both regulator errors vanish after taking the coefficient. Integrate in $t,s$ and use (8)–(9). This proves (6).

## 6. Universal singular part in one set of lattice units

We evaluate $w_j$ by differentiating (5) in $\mu=m^2$, then taking the flux coefficient of the resolvents. This step uses no cell coordinates. In starting-vertex frames $D(p)_\nu=e^{ip_\nu}-1$ and $G(p)=4\sum_\nu\sin^2(p_\nu/2)$ as phased symbols, independent of $B$. For each charge write $J_{12}p=p_1 e_2-p_2 e_1$. The leading terms of $H_j(B,p)$, counting $p$ with degree one and $B$ with degree two, are
$$
                   |p|^2 I+B S_q,\qquad S_q=2i q J_{12}.              \tag{13}
$$
Indeed use $H_j\star D=D\star G$ at order $B p$. The product correction in (4) gives $q J_{12}p$ on the left and $-q J_{12}p$ on the right. Hence $S_q i p=-2q J_{12}p$. This determination of the spin term uses stationarity and gauge invariance. In particular $\operatorname{tr} S_q^2=8q^2$. The undetermined $B^2$ coefficient of the action Hessian is of higher weighted order.

Here are error bounds for keeping only (13) in the resolvent calculation. In a fixed small ball put $r=|p|+m$ again. The difference between the massive direct symbol and its leading model is bounded at flux order $i=0,1,2$, after $\nu$ momentum derivatives, by $C_\nu r^{3-2i-|\nu|}$. This follows from §2, (13), and the uniform differentiated coefficient bounds in §3. For the scalar use the same bound relative to $|p|^2+\mu$. The inverse bounds at those orders are $C_\nu r^{-2-2i-|\nu|}$, by flat ellipticity and the recursion in (11) with all indices low. The inverse **difference** gains one power, by applying the twisted inverse identity to the direct difference or subtracting the recursions. These local statements only use the finite bidifferential formulas (4) at the point $p$. Thus the error for the desired inverse coefficient is $O(r^{-5})$, integrable with integral $O(1/m)$. Away from zero the actual coefficients are uniformly bounded. The leading model can be integrated over all of $\mathbb R^4$ as the added tail is uniformly integrable. All constants in this paragraph are uniform in $j$.

Set $R=(|p|^2+\mu)^{-1}$. For the scalar inverse, the linear correction in (4) is zero for radial functions of $p$. The second coefficient of the leading model is
$$
   \frac{q^2}4 R(\partial_1^2+\partial_2^2)R
       =-q^2 R^3+2q^2(p_1^2+p_2^2)R^4 .
$$
Its spherical average in dimension four is $-q^2\mu R^4$. The vector inverse has the same scalar coefficient times $I$ and the additional $S_q^2 R^3$. Indeed the first coefficient is $-S_q R^2$ and the first product correction on this radial matrix again vanishes. Combining half the vector and minus one ghost leaves the angular average $q^2(4R^3-\mu R^4)$. In the measure $d^4p/(2\pi)^4$,
$$
            \int R^3=\frac1{32\pi^2\mu},\qquad
            \int\mu R^4=\frac1{96\pi^2\mu}.
$$
These integrals follow by putting $s=|p|^2/\mu$ in the radial integral. Summing $q^2$ over $0,2,-2$ gives eight. We have proved
$$
 \partial_\mu w_j(\sqrt\mu)=\frac{11}{12\pi^2\mu}+O(\mu^{-1/2}),
 \qquad
 w_j(m)=\frac{11}{6\pi^2}\log m+c_j+O(m).                             \tag{14}
$$
The constants $c_j$ are uniformly bounded. In fact $w_j(1)$ is uniformly bounded by the flat massive gap and the coefficient bounds in §3, for instance by integrating the positive interpolation from identity with (4) for its inverse. The difference between the derivative in (14) and its first term is integrable down to zero with a common majorant. Substitution in (6) gives
$$
              d_j=-\frac{11}{6\pi^2}\log 2+c_j-c_{j+1},
$$
as claimed.

## 7. Scope and normalization checks

Successive stationary eliminations of a fixed stack factor its tree determinant by unitriangular substitutions. The simultaneous tree gauge is the one in [the fixed-depth integral, §2](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack). In left coordinates based at the stationary field the Haar density at zero is independent of that field. At one loop the measure normalization and the pin normalization add constants. Older pivots are evaluated at the stationary fields of the remaining stack. On the abelian background every inner step divides the angle by four, exactly, proving the density assertion in §1. If the common coefficient multiplying the actions is changed after any step, its determinant scaling is also a constant in the background at this order.

The proof of (2) only needs the uniform regular classical action bounds and fixed-depth stationary identities. In particular it does not require convergence of a sequence of renormalization conventions, a uniform classical minimum theorem on extensive backgrounds, a small total energy for nonzero flux, or positivity of the unpinned zero-mass Hessian at nonzero flux. The order of operations is essential. The auxiliary mass first stays positive, then the two flux derivatives are taken at zero, and only then is the mass removed.

Further work must control the rest of the determinant as a local interaction, the higher-order errors of the actual finite-$b$ integral over many steps, and the passage from this weak-coupling information to a physical gap. Neither the bounded endpoints in (2) nor its positive mean supplies any finite-$b$ threshold.

## 8. Convergence of the individual increments

One can strengthen (2). The following argument uses the full contraction in the classical proof, beyond the bounds needed in §§1–7. With the fixed finite penalty, there exist $C<\infty$ and $\gamma<1$ such that
$$
        |c_{j+1}-c_j|\le C\gamma^j,\qquad
        |\Delta b_j-11\log 2/(3\pi^2)|\le 2 C\gamma^j .                \tag{15}
$$
The constants here do not provide an effective threshold.

Use the same fixed large $L=2^a$ as in [the classical construction, §§5–6](WILSON_SYM27_CLASSICAL.md#5-substitution-of-an-arbitrary-incoming-series), allowing it to be enlarged there in advance. In this section $L$ has this larger value. Write $S_j=S_j^+$ and $R_j=A_j-S_j$. We seek a representation of $R_{j+1}-R_j$ of degree at least three with **small norm**, allowing new words. Subtracting the two existing coefficient lists need not exhibit smallness. In particular no norm is being inferred from pointwise smallness alone.

Interpolate the input actions by $I_t=(1-t)A_j+t A_{j+1}$. Let $U_t$ denote the fine field in the stationary group with prescribed final $V$. For all sufficiently large $j$ these stationary fields have uniform word expansions with a common exponent and radius, and the fine face profile and long segment bounds of (10)–(11) of the classical proof hold uniformly on smaller exponents and radii as specified below. To verify this, use $S_j$ as reference and note that $S_{j+1}-S_j$ has path coefficient bound $O(4^{-j})$ at fixed positive exponent by [the positive reference estimate](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms). This difference consists of products of two face errors for $j\ge1$. Its gradient at the reference stationary field has degree at least one and is $O_L(4^{-j}r)$ in radius $r$, with Lipschitz bound $O_L(4^{-j})$ in a fixed small ball. This follows by the path estimates of the reference expansion, marking one and two letters respectively. The interpolated $R$ terms have the same uniform cubic bounds as the individual ones.

Apply the equation (14) of the classical proof allowing an additional shift of degree one and size $O_L(4^{-j}r)$, besides the $O_L(r^2)$ shift there. The substitution and derivative estimates (10)–(13) there hold for such shifts. For this purpose the raw difference of a face has degree at least one with norm at most $C_L|Y|$, and its linear contribution may be included in the upper profile by taking $4^{-j}$ sufficiently small at fixed $L$. The proofs of those estimates use only this positive degree and the condition $|Y|\le c_L r/2$. The extra Lipschitz bound is absorbed for large $j$, giving the claimed uniform expansion with shift $O_L(r^2+4^{-j}r)$. Fix these data at a first sufficiently small radius and exponent where the incoming $R_j$ are uniformly controlled. When restricting the resulting fields to smaller radii the degree-one bound for this shift remains sufficiently small as a fraction of the radius. Keep the ordinary path compression from §5.1 there, choosing the final smaller radius **after** the final positive exponent, so $e^{5s}+C_L r\le e^{6s}$. The group profile bound including this small enlargement can be taken with contraction factor at most $1/2$ in (12) there by the initial choice of $L$.

The envelope identity at the two endpoints gives the following equality as regular actions, up to choosing a common sufficiently small neighborhood,
$$
 \begin{aligned}
 R_{j+a+1}-R_{j+a}
    &= \int_0^1 (R_{j+1}-R_j)(U_t)\,dt+\mathcal B_j,\\
 \mathcal B_j
    &=\int_0^1 (S_{j+1}-S_j)(U_t)\,dt-(S_{j+a+1}-S_{j+a})(V).
 \end{aligned}                                                       \tag{16}
$$
The full group endpoint identities hold by the construction in each residue class. Potentially different choices of the stationary chart give the same solution by local uniqueness. For symmetry statements one can also use the fixed-group global comparison with the clipped inputs, valid for the two endpoints.

Before reduction $\mathcal B_j$ has degree at least two with uniform norm $O_L(4^{-j})$ by the exponential reference difference bound and substitution in the first common radius. Its flat Hessian is zero by (16), since the other terms have degree at least three. To apply the quadratic reduction one must check the scalar condition at zero. For this it suffices that the degree-two ordinary face kernel at zero is invariant under signed permutations, or that the whole value has an invariant word representative. Here the input $I_t$ is invariant as a regular action. Indeed the regular $A_i$ agree with the stationary histories, which are equivariant by uniqueness, or with the constrained minima by [the maximum-curvature argument](WILSON_SYM27_CLASSICAL_LOCAL.md). At fixed $j$ symmetry of the germs alone follows on an entire small-curvature neighborhood from [the fixed-depth comparison](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack). For uniform radii one may proceed as follows. A transformed group solution, restored to the chosen tree gauge, is still within the small chart at regular $V$ by bounded-length path comparisons at fixed $L$. At these fields the invariant regular inputs are evaluated strictly within their radii. Local uniqueness then gives equivariance of the stationary costs and the substituted reference differences. This proves invariance of $\mathcal B_j$. Equivalently use the group minimum on the regular set and the symmetry of its incoming germs there. Periodic tests can be confined to arbitrarily large sides.

Thus symmetrize **only** $\mathcal B_j$ and use the bounded division of [the classical proof, §4.3](WILSON_SYM27_CLASSICAL.md#43-vanishing-of-the-quadratic-discrepancy-in-words) on its quadratic part. This yields words of degree at least three with norm $\le C_L4^{-j}$ on a smaller, fixed exponent and radius. The reductions use the first uniform bounds and are never applied to the first term in (16). Choose the final radius so that fine face chords of the $U_t$ are at most half the output maximum by the profile bound. In using (16) on the smaller domain it is therefore legitimate to evaluate a previous representation there. By (12) of the classical proof the first term transports any degree-three-or-higher representation at this **same** exponent and radius with norm factor at most $1/2$.

Starting with ordinary subtractions for a finite initial range in each residue class gives representatives with bounds
$$
               E_{j+a}\le \tfrac12 E_j+C_L4^{-j}.
$$
In particular $E_j\le C\gamma^j$ with $\gamma=2^{-1/a}$ after a finite change of constant. Together with the reference estimate this proves exponential convergence of successive differences of the regular actions in the stated sense.

Finally the differentiated estimates of §3 for $H_{j+1}-H_j$ gain the factor $C\gamma^j$ through order two in $B$, including every fixed number of momentum derivatives. Their Taylor polynomials of weighted degree at most two vanish by (13) and the common leading flat symbol. Thus the difference of the inverse coefficients in §6 has bound $C\gamma^j r^{-5}$ at order two, using the same twisted inverse identity. Also $|w_{j+1}(1)-w_j(1)|\le C\gamma^j$ by positive interpolation at fixed mass. Integrating the difference down to zero gives (15). The common logarithmic terms cancel before integration. This is one way of deriving convergence of the finite parts from contraction of the actual nonlinear saddle actions.

## 9. Finite controls

The [charged Bloch cell check](scripts/wilson_sym27_beta.py) constructs the Wilson Hessian and the differential of all sym27 polar paths in Landau gauge. It uses one complex charged sector and ordinary finite matrices on a cell of $2K\times2\times2\times2$ fine sites, with Bloch phases across the periods. For the nonzero flux cases $B=2\pi/K$ the fine adjoint phase is periodic on this cell. The momenta give positive joint link matrices at the sampled points. The script evaluates the two endpoint reductions independently, including the constant from eliminating the coarse pin, and compares the two trace derivatives in (10). The unrooted-frame implementation uses the tree transports in $E$.

Across [12 controls](data/wilson_sym27_beta.json), $K=1,3,4,6$, $m=0,0.2,0.65$, with $\alpha=4$ or $18$, both endpoint errors were below $6\cdot10^{-13}$ and the Ward trace discrepancy below $5\cdot10^{-13}$. The $K=1$ controls have zero flux. In these finite nonsingular fibers the two expressions agree directly at zero mass to within $3\cdot10^{-13}$. At positive mass the endpoints differ as expected. These are floating-point checks on (3), (7)–(10) and the charge conventions. They cannot test the integrability of the derivatives at the zero-momentum singularity.

The [Lean module](UnifiedTheory/Audit/WilsonSymBeta.lean) and [axiom replay](scripts/CheckWilsonSymBeta.lean) check the noncommutative Ward cancellation, the angular identity, the matched-error radial integral and its bound by $m/4$, the singular radial integral and its infinite-cutoff limit, and the two scale-sum identities. All eight results compiled under Lean 4.28.0 with the standard three axioms. The singular limit checked there is
$$
     \lim_{b\to\infty}\int_0^b x^3
     \left(\frac4{(x^2+\mu)^3}-\frac{\mu}{(x^2+\mu)^4}\right)\,dx
                  =\frac{11}{12\mu}\qquad(\mu>0).
$$
The factor $8$ from the charged colors times the four-dimensional angular measure in the chosen Fourier normalization is $1/\pi^2$. The proof of the phased inverse estimates and the derivation of the angular integrand from the gauge action are outside that Lean module.
