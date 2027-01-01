# A quadratic Ward estimate at a free or weakened Wilson boundary

25 December 2026 AST · Proof for review · [Transported curvature moments](WILSON_SLICE_CURVATURE.md) · [Weak steps](WILSON_SEAM_WINDINGS.md)

## 1. Conclusion

Use four-dimensional periodic $SU(2)$ Wilson theory with unit quaternions, probability Haar and coefficient $b\ge 1$ on all spatial plaquettes and all ordinary temporal steps. Selected temporal steps may have coefficients in $[0,g_*]$, where $g_*$ is fixed independently of $b$. Each step is spatially homogeneous. Use the full law including the links on the selected steps.

Take a boundary spatial slice incident on a selected step and look **inward** on the side of the ordinary action. Use the time coordinate $t\ge0$ there, with the slice at $t=0$. In the interior version use a patch containing no weakened steps, with both time directions available. Let $p,q$ be two spatial plaquettes on the slice, with base points within sup distance $h$ of a common root on that slice. Use positive coordinate orientations with either order of axes, and a coordinate tree from the root. Put
$$
           Z_p=\sqrt b\,\operatorname{Im}(B_x U_p B_x^{-1}),\qquad
           Q=Z_p^a Z_q^c,                                             \tag{1}
$$
for any two color coordinates $a,c$. Here $B_x$ goes to the base point $x$ along the axes in fixed order, in either sign on an axis. For the proof choose a common spatial axis of $p,q$ first, and time last. A change of local frame is discussed in §6.

Let $R$ be dyadic, $1\le R\le b^{1/4}$. Assume the box of radius $h+10R+10$, restricted to the inward side in the boundary case, embeds without identifications and meets no other weakened step. There is a deterministic number $C_Q$ equal to $\delta_{ac}$ times the corresponding entry of the linear Maxwell curvature covariance (specified below). Set
$$
                   \varepsilon_R=R^{-3}+b^{-1/2}\log(2R).
$$
For every fixed finite $k\ge1$ there is a decomposition under the actual Wilson law,
$$
  \boxed{\displaystyle
       Q-C_Q=\sum_e D_e^* W_e+\mathcal R,\qquad
       \sum_e\|W_e\|_k\le C_k(1+h)^A,\qquad
       \|\mathcal R\|_k\le C_k(1+h)^A\varepsilon_R.}                \tag{2}
$$
Here $D_e=b^{-1/2}\nabla_e$ in the frame of **left multiplication** of the link by a unit quaternion, and $D_e^*$ is its adjoint for the full probability measure. All vector fields $W_e$ depend only on links of the inward patch. Their differentiation indices $e$ lie there. In the interior the remainder is also local to the patch. At the boundary its only additional dependence comes from the weak plaquettes incident on these indices, with the explicit form (11) below. $A$ is an absolute finite exponent. Constants may depend on $g_*$. No transfer gap, bulk mixing or restriction to smooth configurations is assumed.

For example the conditional mean of $Q$ given the links outside the patch differs from $C_Q$ in $L^k$ by at most the remainder bound. For two such patches $A,B$ on **opposite sides of the same weak step**, disjoint as sets of ordinary links, one obtains with the same $R,h$
$$
   \boxed{\displaystyle
        |\mathbb E [(Q_A-C_A)(Q_B-C_B)]|
            +|\operatorname{Cov}(Q_A,Q_B)|
                    \le C(1+h)^{A'}\varepsilon_R^2 .}               \tag{3}
$$
This holds even for two plaquettes at the same spatial position on opposite sheets. It also holds for two separated interior patches with disjoint enlarged supports. For $R$ comparable to $b^{1/6}$, the error in (3) at fixed support is $O(b^{-1}\log^2 b)$. The estimate concerns the **scaled** curvatures in (1).

## 2. A compactly supported smoothing identity

Use real lattice cochains on $\mathbb Z^4$, counting one orientation per cell with lower corner its base point. The exterior difference $d$ uses forward differences, and $d^*$ is the counting adjoint. The Laplacian $\Delta=dd^*+d^*d$ acts separately on each component by the positive nearest-neighbor scalar Laplacian. This follows by commuting differences in different directions and canceling the mixed terms of opposite alternating signs.

For the half space extend objects by reflection in $t=-1/2$. Spatial components are even, components containing the time direction are odd with base point reflected as that of the cell. In particular a cell straddling the mirror has value zero if it contains time. These conventions commute with $d$ and $d^*$ on reflected arrays. Indeed reflection reverses the orientation of each cell containing the time direction and preserves incidence numbers with these signs. At $t=0$ the incoming time face in $d^*Z$ is zero, exactly the omission in the strong action. Denote extension by $E$ and the counting transpose on tests by $E^\top$, which folds with signs. In the interior both maps are identity.

There are scalar kernels $\phi_r,\Gamma_r$ for $r=1,2,4,\ldots$ such that
$$
 \begin{split}
   \phi_1&=\delta_0,\qquad
           \phi_r-\phi_{2r}=\Delta\Gamma_r,\\
   |\phi_r|&\le C r^{-4},\qquad
           |\nabla\Gamma_r|\le C r^{-3}.
 \end{split}                                                        \tag{4}
$$
Both supports and the supports of the first differences lie in radius $4r+2$. For a proof take the full Green kernel $G$ with multiplier $[4\sum_i\sin^2(k_i/2)]^{-1}$ on the Fourier torus. Its differences of order $j=0,1,2$ are bounded by $C_j(1+|x|)^{-2-j}$. Indeed near zero use a smooth dyadic partition at frequencies of size $s$. The multiplier of the $j$-th difference on such an annulus has derivatives of order $l$ bounded by $C_l s^{j-2-l}$ by rescaling. Integration by parts gives $C_{l,j}s^{2+j}(1+s|x|)^{-l}$ for its inverse transform. Sum geometrically for $l>2+j$ and use smoothness off zero. Let $G_1=0$, and for $r\ge2$ take $G_r=G\chi(x/r)$ with a smooth radial cutoff equal to one up to radius one and zero beyond two. Use $\phi_r=\delta_0-\Delta G_r$ and $\Gamma_r=G_{2r}-G_r$. Only the cutoff annulus contributes to $\phi_r$ for large $r$. The difference product rule gives (4).

For a spatial face $p$ let $f_{r,p}$ be $\phi_r$ centered at $p$ on its orientation, carrying its sign. Write $g_{r,p}$ for the corresponding translate of $\Gamma_r$. Set
$$
       T_{r,p}=\langle f_{r,p},EZ\rangle,\quad
       v_{r,p}=E^\top d^* g_{r,p},\quad
       w_{r,p}=E^\top d g_{r,p}.
$$
Pairings with $Z$ are componentwise in color. Locally extend the coordinate tree throughout the inward patch. Summation by parts gives
$$
          T_{r,p}-T_{2r,p}=
                      \langle v_{r,p},d^*Z\rangle
                       +\langle w_{r,p},dZ\rangle .                  \tag{5}
$$
The right side uses the inward cochains, with missing incoming time cells omitted. No artificial outer boundary is used since all differences are supported inside the patch. Both tests in (5) have sup norm at most $C r^{-3}$ and counting $\ell^1$ norm at most $C r$.

## 3. Actual fields and the link identities

On the inward patch write $\widehat U_e=B_x U_e B_y^{-1}$ for $e=(x,y)$. Temporal links are identity in this gauge. For a spatial link, the two ordered root paths and this link differ by the strip one step wide over the part of the path on the later axes. This remains true with cancellations on a negatively directed coordinate segment. All slots swept by the strip have coefficient $b$. Hence for links in the supports at scale $r$, enlarged by a bounded number of neighbors,
$$
   \||1-\widehat U_e|\|_k\le C_k\sqrt{(1+h+r)/b},\qquad
   \||1-U_f|\|_k\le C_k/\sqrt b                                      \tag{6}
$$
on every strong face there. Use [the strip estimate](WILSON_SLICE_CURVATURE.md#1-two-estimates) and for a single face transfer along a spatial axis of it. The face bound includes strong temporal faces. Moreover
$$
                  \|T_{r,p}\|_k+\|T_{r,q}\|_k
                     \le C_k(1+h)^A r^{-3/2}.                       \tag{7}
$$
Use [the layer average](WILSON_SLICE_CURVATURE.md#5-averaging-four-coordinates) with the common first spatial axis, reversing either face by a sign as needed. There are $O(r)$ layers, with $O(r^3)$ sites each even after folding, weights bounded by $C r^{-4}$ and path length $O(1+h+r)$. The additional term $\sqrt{(1+h+r)/b}$ is admissible since $r\le b^{1/4}$. These bounds use every fixed moment, so products below are covered by Hölder.

Use one fixed imaginary coordinate $a$ at the root. On each link $e=(x,y)$ let $u_e^a=B_x^{-1}a B_x$ in the left multiplication frame, identifying color labels with imaginary units. The following bounds hold on the supports of (5), with $d^*$ calculated from strong faces only,
$$
 \begin{split}
       \|(dZ)_c\|_k
              &\le C_k\sqrt{(1+h+r)/b},\\
       \|(d^*Z)^a_e-D_e^*u_e^a\|_k
              &\le C_k\sqrt{(1+h+r)/b}.                               \tag{8}
 \end{split}
$$
The first index $c$ in (8) denotes a cube. Here are details.

* On a cube compare the products along all six positive monotone paths from one corner to its opposite. In the cyclic order given by adjacent swaps, each consecutive product times the inverse of the next is a face loop or its inverse, conjugated by a prefix of length at most one. Their product telescopes to identity. For instance use the orders $123,213,231,321,312,132,123$. The six face signs are those of $d$ up to a global sign. On the gauged cube the conjugators differ from identity by at most a constant times the sum of its link chords. Replacing the imaginary part of the product by the sum of the imaginary parts costs at most a constant times the square of the sum of the face chords, by expansion about one. Multiply by $\sqrt b$ and use (6). This proof uses smallness of **faces** as well as that of links.
* For the second line write $S=-\sum b_f\operatorname{Re}U_f$. The adjoint gives $D_e^*u_e^a=b^{-1/2}(u_e^a\cdot\nabla_e S-\operatorname{div}_e u_e^a)$. The divergence is uniformly bounded since each tree path uses the link at most once. For a strong incident face the left derivative cyclically puts the insertion at the tail of $e$ with the incidence sign. Since $-\operatorname{Re}(aQ)=a\cdot\operatorname{Im}Q$ for a unit imaginary $a$, its contribution is the signed scaled imaginary curvature transported to that tail. In the tree frame the change of base from the chosen face corner costs at most a constant times $|Z_f|$ times the sum of at most four link chords. Equation (6) proves the bound. Each omitted weak face contributes at most $g_*/\sqrt b$ to the adjoint.

One more derivative estimate will be useful. Write $[f:e]$ for the incidence of edge $e$ in face $f$. With $\mathcal P_f$ the tree path to the base of $f$, one has
$$
 \left\| u_e^a\cdot D_e Z_f^c-\delta_{ac}[f:e]\right\|_k
   \le C_k\left({\bf1}_{e\subset f}\sqrt{(1+h+r)/b}
                    +{\bf1}_{e\in\mathcal P_f}/\sqrt b\right).        \tag{9}
$$
For derivatives on the face itself, freeze the frame and replace each of the at most four gauged links by one in the differentiated product. This gives the incidence term and costs the first error by (6). Differentiation of the common frame conjugates the imaginary part infinitesimally and costs at most $2|Z_f|/\sqrt b$ on that path. This explains why a long path in a frame derivative carries no unsuppressed contribution.

## 4. Telescope the quadratic product

Use
$$
 T_{r,p}^a T_{r,q}^c-T_{2r,p}^a T_{2r,q}^c
   =(T_{r,p}^a-T_{2r,p}^a) T_{r,q}^c+
        T_{2r,p}^a(T_{r,q}^c-T_{2r,q}^c).
$$
For the first term apply (5) and (8). Their errors multiplied by the other factor have $L^k$ norm bounded by
$$
       C_k(1+h)^A\, r\sqrt{r/b}\,r^{-3/2}
                              = C_k(1+h)^A/\sqrt b .
$$
Here and below increase the fixed exponent $A$ to absorb polynomial factors in $1+h$. Use the product rule
$$
        (D_e^*u_e^a)T_{r,q}^c
         =D_e^*(u_e^a T_{r,q}^c)+u_e^a\cdot D_e T_{r,q}^c.
$$
The vector fields in this term are $v_{r,p}(e) u_e^a T_{r,q}^c$. Their norm sum costs $C_k(1+h)^A r^{-1/2}$ by (7), summable on dyadic scales. By (9) the second term after summing against $v_{r,p}$ contributes the deterministic quantity
$$
                 \delta_{ac}\langle d v_{r,p}, E^\top f_{r,q}\rangle
$$
up to $C_k(1+h)^A/\sqrt b$ in $L^k$. Indeed at each face there are four direct incidences and $O(1+h+r)$ possible path hits. Use $\|v_{r,p}\|_\infty\le C r^{-3}$ and $\|E^\top f_{r,q}\|_1\le C$. This use of the supremum on the frame term is important. The second term in the telescope works with $p,q$ exchanged and $f_{2r,p}$ as partner.

Stop at $R$. The terminal product has $L^k$ norm at most $C_k(1+h)^A R^{-3}$ by (7). For clarity the deterministic constant from these steps agrees, up to an error $O(R^{-4})$, with
$$
                C_Q=\delta_{ac}\langle E^\top f_{1,p},
                                      \Pi E^\top f_{1,q}\rangle,       \tag{10}
$$
where $\Pi$ is the orthogonal projection in counting $\ell^2$ of faces of the half space (or full lattice) onto the closure of the range of $d$ on edges. This is the linear Gaussian covariance for price $\frac12\|dY\|^2$ on the curl range, defined directly by this projection. In fact (5) on arbitrary cochains gives
$$
              E^\top(f_{r,p}-f_{2r,p})=d v_{r,p}+d^* w_{r,p}.
$$
Projection kills the second summand by $d^2=0$ and fixes the first. Thus telescoping (10) with the smoothed tests gives **exactly** the two deterministic contributions at each scale. The omitted terminal pairing costs $O(R^{-4})$ since each folded test has $\ell^2$ norm $O(R^{-2})$. This proves (2). No limit of Wilson expectations has been exchanged with a series.

## 5. Two sides of the weak step

Only one part of the remainder in (2) uses anything outside the inward patch. With $S_{\rm w}$ the price from the weakened step it is
$$
                 \mathcal R=\mathcal R^{\rm in}
                         -\sum_{e\ {\rm on\ boundary}}
                                   W_e\cdot D_e S_{\rm w}.            \tag{11}
$$
Indeed subtract the divergence terms for the full measure from the original local quantity. The derivative of a boundary spatial link in $S_{\rm w}$ sees just the matching opposite spatial link and the two temporal links. In particular for another ordinary link $j$ on the opposite side,
$$
              \|D_j D_e S_{\rm w}\|_\infty
                          \le Cg_*\,{\bf1}_{j\ {\rm matches}\ e}/b .
$$
Treat axis frames as the raw left multiplication frames here. Products of the two small remainders are small in expectation. The divergence on side $A$ against $Q_B-C_B$ has zero integral, and applying the other adjoint gives exactly
$$
 \mathbb E[(Q_A-C_A)(Q_B-C_B)]
    =\mathbb E[\mathcal R_A\mathcal R_B]
       -\sum_{e,j}\mathbb E[
                 W_{B,j}\cdot(D_jD_e S_{\rm w})W_{A,e}].             \tag{12}
$$
The second term is bounded by $C(1+h)^{A'}/b$ by the norm sums in (2). This proves (3), including the covariance since each mean error is bounded separately. For disjoint interior patches there is no second term. The same applies if the two readings are taken in independent replicas.

For comparison, applying integration by parts on one side and then simply bounding the other quadratic by its norm loses one whole factor $\varepsilon_R$. Conditioning on the seam links alone would also leave the matching-plaquette interaction. Formula (12) handles that interaction explicitly.

## 6. Local loops and checks

For a path in a boundary cube of radius $h$ with length at most a fixed polynomial in $1+h$, built from the local tree and an extra edge and returned to the root, write the resulting loop as $U$. In any fixed $L^k$,
$$
         \sqrt b\,\operatorname{Im}U
              =\sum_f n_f Z_f+O_k((1+h)^A/\sqrt b)                 \tag{13}
$$
for deterministic signed integer multiplicities with polynomial total absolute value. Indeed sort steps of the word by axes and cancel returns, using at most the square of its length in face interchanges. Sorting can be done by moving steps to their canonical positions within the coordinate box for a tree path closed by one edge. More explicitly this loop is just a bent strip of the later coordinates, with a common prefix and possible reversal. Each face is conjugated by a path in that box. In a fixed local tree gauge every such conjugator differs from identity by a sum of polynomially many link chords, each controlled by (6). The product of the conjugated faces differs in imaginary part from the sum by at most the square of the sum of their chords, using telescoping and the isometry of unit multiplication. This proves (13) for the tree loops used here. More general contractible words can be split into one such loop per edge by inserting the root paths. The same product bound applies.

For products of two such scaled imaginary parts, (13) and Hölder therefore give a polynomially weighted sum of terms (1), with an inward local error $O_k((1+h)^A/\sqrt b)$. Each pair can be put in its own tree with a common first axis. Changing the paths to two face corners changes the scaled quadratic by at most the same error, by comparing the paths through their polynomial face fillings. Thus (2), (11) and (12) apply with polynomial losses and with the appropriate linear combination of (10). The same holds for the shortest imaginary logarithm of a loop in place of its imaginary part since $|\log U-\operatorname{Im}U|\le C|1-U|^3$ for the shortest choice also at the antipode.

As a normalization check at an interior face, the Fourier projection at nonzero momentum projects onto the three-dimensional space of wedges of the exterior-difference symbol with a one-form. Its trace is three on six orientations. Coordinate symmetry gives $\Pi_{pp}=1/2$. Since $2(1-\operatorname{Re}U_p)=|\operatorname{Im}U_p|^2+(1-\operatorname{Re}U_p)^2$, the bound with $R$ comparable to $b^{1/6}$ gives
$$
          \mathbb E(1-\operatorname{Re}U_p)
                    =3/(4b)+O(b^{-3/2}\log(2b))
$$
whenever that interior patch fits. The error estimate (3) does not supply decay as distance tends to infinity at fixed $b$. Its use here is to improve the weak-coupling power in a finite-box comparison.
