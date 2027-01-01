# A Gaussian law in total variation for whole growing Wilson boxes

25 December 2026 AST · Proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Strip moments](WILSON_SLICE_CURVATURE.md) · [Linear Ward identity](WILSON_LONG_WARD.md) · [Earlier spectral comparison](WILSON_SPECTRAL_UPPER.md) · [Maxwell limit](WILSON_MAXWELL_WINDOW.md)

## 1. The result and the comparison measure

Consider the original isotropic four-dimensional $SU(2)$ Wilson law on a periodic rectangle, using probability Haar, real part equal to half trace, and density proportional to $\exp(b\sum_p\Re U_p)$. Write
$$
      B=\sqrt b,\quad L=\log(2b),\quad 1\le R\le\sqrt B,\qquad
                      R\text{ dyadic}.
$$
Take even spatial periods at least $C_* R L$ and time period at least $C_* R$, with $C_*$ sufficiently large and $b$ sufficiently large. We also allow the stationary law at fixed spatial sizes with infinite time. Let $Q$ be a coordinate cube of $m$ steps per side, $1\le m\le R/16$. Write $\mathcal E$ for any information on links at vertex sup distance at least $C_* R/2$ from $Q$. Use the whole array $U_Q$ of links internal to $Q$. Write $\|\cdot\|_{\rm TV}=\sup_{|h|\le1}|\int h\,d(\cdot)|$.

Here is a specific reference probability $N_{m,b}$ for this array.

1. Use three independent copies of the centered Gaussian on infinite lattice faces with covariance $\Pi$, the counting $\ell^2$ projection onto the closed span of finite exact two-forms. Restrict to the internal faces of $Q$, getting $X$. This is a **restriction** of the free field, so the exterior is included in its covariance.
2. With $D$ the vertex gradient and $d$ the link curl on the open cube, solve
   $d a=X,\ D^*a=0$ in the three imaginary quaternion coordinates. Take $\exp(a_e/B)$ on the positive links.
3. Apply independent Haar gauge rotations at every vertex of the cube.

Then
$$
   \boxed{\displaystyle
   \mathbb E\left\|\mathcal L(U_Q\mid\mathcal E)-N_{m,b}\right\|_{\rm TV}
      \le C m^2\left(\frac{\log(2R)}{R^2}
                        +\frac{L\sqrt{\log(2m)}}B\right).}            \tag{1}
$$
In particular one may observe **every link** of a cube of side $o(b^{1/4}/(\log b)^{3/4})$ when $R$ is the largest allowed dyadic. This implies the same estimate, with twice the constant, for comparison with the true unconditional law. The proof controls an average over exterior data. Individual boundary values can have very different behavior.

There is a useful version before the final two steps. On a high probability set choose a Coulomb representative on $Q$ with $U_e^C=\exp(a_e/B)$, giving its global frame an independent uniform rotation as specified below. Give $d a$ an arbitrary value on failure. Its conditional law is within the bound (1) of the law of $X$. The argument uses finite Wilson identities. No marked flow, uniform physical mass bound or ground-state approximation enters.

## 2. Open cube linear estimates

Set $K_j(x,y)=(1+|x-y|_\infty)^{-j}$ using base points, absorbing bounded shifts in constants. Write $X_Q=\operatorname{im}d$ for one color. Zero curl on the cube means a vertex gradient, by path reduction in squares. The inverse $H_Q:X_Q\to\ker D^*$ of $d$ exists. Use its extension by zero on $X_Q^\perp$. On an open cube of side $s$ the following kernels obey
$$
 \begin{split}
  H_Q=d^*\Delta_2^{-1},\quad J_Q=(D^*D)^\dagger D^* &: \quad C K_3,\\
       D J_Q,\quad d H_Q &: \quad C K_4 .                           \tag{2}
 \end{split}
$$
Here $\Delta_2$ is the cochain Laplacian with open incidence matrices. The dagger omits constants. In particular $H_Qd=I-DJ_Q$. Both kernels in the second row have absolute row sum $\le C\log(2s)$.

For detail, in each coordinate reflect the $s+1$ vertices evenly across the planes half a step beyond the ends, and the edges oddly, zero on straddling edges. Repeat to period $2(s+1)$. On forms use the edge rule in the axes of the component and the vertex rule in the others. Incidence and its adjoint commute with the extensions, as is seen in one dimension. The extended Laplacian acts by the positive scalar difference Laplacian. Every component of positive degree has zero mean on the extension. This proves the inverse formulas, including the usual orthogonal exact projection by commutation. For the torus Green function the $j$th differences for $j=1,2$ are bounded by $C K_{2+j}$ in periodic distance. Indeed cut the Fourier multiplier into smooth annuli of radii $u$ from order one down to inverse period. The inverse on an annulus, with $j$ differences, is bounded by $C_N u^{2+j}(1+u\,\mathrm{dist})^{-N}$ by discrete summation by parts $N$ times. There are $O((su)^4)$ terms and a frequency-grid difference of order $h$ costs $O_h((su)^{-h}u^{j-2})$. The last bounded number of frequencies cost $O(s^{-2-j})$. Sum dyadically and fold the bounded number of reflected images, each at least the original distance up to fixed shifts. This gives (2).

We will use
$$
       \sum_e K_3(i,e)K_3(e,j)\le C K_2(i,j),\qquad
       \sum_e K_4(i,e)K_3(e,j)\le C\log(2s)K_3(i,j)                 \tag{3}
$$
on such boxes. Split the sum into the balls of half the separation at the ends and the remaining dyadic annuli. The row sums of $K_j$ for $j<4$ cost $C_j s^{4-j}$. The sum of $K_3$ on any straight coordinate segment is bounded.

Let $C_Q$ be the restriction of $\Pi$ on both indices to the internal faces. As an operator on $X_Q$,
$$
                         cI\le C_Q\le I .                           \tag{4}
$$
In fact restriction of every exact form, hence also of its limits, belongs to $X_Q$. Every $x\in X_Q$ has an extension $\tilde x$ which is a finite curl and has norm $\le C\|x\|_2$. Take $a=H_Qx$, so $\|a\|_2\le Cs\|x\|_2$ by (2). Reflect as above, multiply this link array by a scalar cutoff on bases equal to one on the box, vanishing outside a fixed enlargement and of slope $\le C/s$, and take its curl. The difference product rule and the bounded replication give the norm estimate. Pairing the zero extension of $x$ against $\tilde x$ gives (4). This lower bound is intrinsic to the exact subspace, with no small boundary eigenvalues there.


## 3. The tree identity and a bounded linear potential

Use the following earlier Wilson estimates in ordinary patches of radius any fixed multiple of $R$, by increasing $C_*$. In an ordered coordinate tree based in a patch, with time last, put
$$
  U^T_{xy}=h_x U_{xy}h_y^{-1},\qquad
  Z^T_f=B\,\operatorname{Im} U^T_f,\qquad
  \eta=R^{-2}\log(2R).
$$
All $O_k$ estimates below are in $L^k$ for every fixed finite $k$, possibly using larger fixed moments in products. The [strip bound](WILSON_SLICE_CURVATURE.md#1-two-estimates) gives $B|1-U_e^T|=O_k(\sqrt s)$ on a cube of side $s\le C R$ rooted there, and $B|1-U_f|=O_k(1)$. Let $\partial_e=B^{-1}\nabla_e$ be differentiation by left multiplication on the raw link and $\delta$ its summed adjoint in the actual Wilson probability. Denote by $r_e^T=\operatorname{Ad} h_{\mathrm{tail}(e)}$ the color map from the raw to the tree frame. Use vectors with three output rows. By [the linear identity (9)–(13)](WILSON_LONG_WARD.md#3-re-rooting-and-three-substitutions) in the ordinary interior,
$$
 \begin{split}
  Z^T_i&=\delta V_i+\rho_i,\qquad \rho_i=O_k(\eta),\\
  V_i(e)&=O_k(K_3(i,e)),\\
  V_i(e)-\beta_i(e)r_e^T
       &=O_k\big(B^{-1}(\sqrt s\,K_2(i,e)+K_{3/2}(i,e))\big).         \tag{5}
 \end{split}
$$
Here $s$ in the last line can bound the parent distance plus one. The divergence is taken separately on each row. The deterministic row $\beta_i=d^*G_R(\cdot-i)$ uses the cutoff Green kernel of [the compact telescope](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity) acting on the unit two-form of type $i$. Thus $|\beta_i(e)|\le C K_3(i,e)$. These estimates use the fixed finite number of substitutions there. They apply on every orientation since each face contains a spatial direction and the proof starts its new tree with such an axis. All vector indices and field dependences are within a fixed multiple of $R$ of the chosen box. We use the tree on any required enlargement. On the original isotropic lattice all adjoints on the support are the full adjoints.

Here is one consequence of (5) used for gauge fixing. For a deterministic row $|c_i|\le C K_3(x,i)$ on the box,
$$
                             \sum_i c_i Z_i^T=O_k(1).               \tag{6}
$$
For a scalar component $Y$ of the left side, the sum of remainders costs at most $C_k s\eta\le C_k$. Test the identity by $Y^{2l-1}$. At $j$ the direct derivative of $Z_j^T$ is bounded on the four edges. On its transport path it costs $C|Z_j^T|/B$ per hit. Thus the contraction of the weighted vectors against $\partial Y$ has $L^l$ norm bounded by
$$
  C_l\sum_{i,j} K_3(x,i)K_3(x,j)
            (K_3(i,j)+1/B)\le C_l(1+s^2/B)\le C_l.
$$
This uses (3), summability of $K_3 K_2$ at one center, and the segment sum. Hölder now gives $\|Y\|_{2l}^{2l}\le C_l(\|Y\|_{2l}^{2l-1}+\|Y\|_{2l}^{2l-2})$, proving (6).

## 4. A small Coulomb gauge in the actual law

On **each** cube of side $s\le C R$ needed below there is, except for probability $O_N(B^{-N})$ for every fixed $N$, a representative
$$
       U^C_e=\exp(a_e/B),\qquad D^*a=0,\qquad \max_e|a_e|<B^\kappa ,
                   \qquad \kappa=1/40.                             \tag{7}
$$
It is unique up to constant conjugation in the larger region $\max|a_e|<4B^\kappa$. On that region, taken with its indicator, each $a_e=O_k(1)$ uniformly. No estimate by the total action of the cube is needed.

To see existence start with shortest tree logs $x=B\log U^T$. They are $O_k(\sqrt s)$ and $dx=Z^T+O_k(s/B)$ by the second-order product bound, valid also for logs of size up to $\pi$ before scaling. Put $a_0=H_Qdx=x-D\psi$ with $\psi=J_Q x$ using this cube's operators. Equations (2), (6) give
$$
       (a_0)_e=O_k(1+s^2/B)=O_k(1),\qquad \psi_y=O_k(s).
$$
Indeed on tree edges $D\psi=-a_0$, so integrate along the tree from its root and subtract the mean. Rotate the tree field by $\exp(\psi_y/B)$ at $y$, acting on the left at the tail and inversely on the right at the head. Its new scaled log $a_1$ differs from $a_0$ by $O_k(s^{3/2}/B)$. On small arguments the nonlinear error at $e=yz$ is bounded by
$$
       (C/B)(|\psi_y|+|\psi_z|+|x_e|)(|x_e|+|D\psi_e|).
$$
This follows by smoothness and vanishing of the error when $x_e=D\psi_e=0$. Exceptional large arguments have arbitrarily small polynomial probability by higher moments, so bounded scaled logs there give the same estimate.

By union and moment bounds we can impose $\max|a_0|\le B^\kappa/4$ and $\max|a_1-a_0|\le B^{-1/5}$ at cost $O_N(B^{-N})$. Complete the gauge by a mean-zero rotation parameter $\zeta$, with new scaled log
$a_1-D\zeta+F(\zeta)$. Solve $\zeta=J_Q(a_1-a_0+F(\zeta))$ in the ball $\|D\zeta\|_\infty\le B^{-1/6}$. In this norm $F(0)=0$ and its sup Lipschitz bound is $C s(B^\kappa+1)/B$. Indeed $\|\zeta\|_\infty\le Cs\|D\zeta\|_\infty$ and the error is a smooth function of $\zeta_y/B,D\zeta_e/B,(a_1)_e/B$, vanishing at $D\zeta_e=(a_1)_e=0$ and with zero linear part. Now use $\|D J_Q\|_{\infty\to\infty}\le C\log(2s)$ for a contraction. This proves (7) and the moment bound there.

If two representatives in the enlarged region are related by $g_y \exp(a_e/B)=\exp(a'_e/B)g_z$, then
$$
          Dg_e=(g_y a_e-a'_e g_y)/B+O(B^{\kappa-1}|Dg_e|).
$$
For the error expand the difference of exponentials after conjugation and use local inverse Lipschitz continuity. Pair with $Dg_e$ using real quaternion coordinates. The terms with $g_y$ replaced by its constant average vanish by the Coulomb conditions. Poincaré on the cube costs $Cs$ on the remainder, so $\|Dg\|_2^2\le CsB^{\kappa-1}\|Dg\|_2^2$. This forces a constant. The moment assertion on the entire enlarged region follows by uniqueness on the successful event and its probability estimate on the rest.


## 5. Differentiating moving frames

Choose the gauge transformations $g_y$ realizing (7) with a free common left rotation, given the probability Haar law. This is a choice of the **transformations**, even when the represented configuration has a stabilizer. Write $r_y=\operatorname{Ad} g_y$, $r_e=r_{\mathrm{tail}(e)}$. Use independent such rotations for different cubes. On differentiation choose the infinitesimal restoring rotation $\exp(t\zeta_y/B)$ of the current representative with $\sum_y\zeta_y=0$. This lift preserves integration by parts with the same Wilson adjoint rule. In fact the rooted representative is smooth locally by the invertibility below. In the coordinates of this section and its free left multiplier $q$, lifting a fixed raw link direction adds a vertical field $q\omega(U)$, for a Lie algebra element independent of $q$ by equivariance. It has zero Haar divergence. A vector field with varying coefficients uses the product rule with these lifted derivatives. For several frames use the sum of these vertical fields. A direction outside a frame's cube leaves that frame unchanged.

For a variation by $\partial_e$ along a raw unit $h$, put $v=r_e h$. The scaled log derivative at $l=yz$ is
$$
   \partial_{e,h} a_l={\bf1}_{l=e}v-D\zeta_l+E_l,\qquad
   |E_l|\le (C/B)|a_l|({\bf1}_{l=e}+|\zeta_y|+|\zeta_z|).
$$
This is the first derivative of the group product in the chart. Hence $\zeta=J_Q({\bf1}_e v+E)$. By (2)–(3) the linear perturbation has norm $\le Cs B^{\kappa-1}$ on vertex arrays with norm $\sup_y |\zeta_y|/K_3(y,e)$, since $K_2\le C s K_3$. This proves invertibility and $|\zeta_y|\le C K_3(y,e)$. It gives the smooth local sections as well, since fixing the root instead just changes an infinitesimal constant rotation. Consequently
$$
 \begin{split}
 \zeta_y &=J_Q(y,e)v+O_k(B^{-1}K_2(y,e)),\\
 \partial_{e,h}a_l&=(I-DJ_Q)(l,e)v+
                   O_k(B^{-1}\log(2s)K_3(l,e)),\\
 \partial_{e,h}(d a)_i &=d(i,e)v+O_k(B^{-1} K_3(i,e)),\\
 \partial_{e,h}r_y &= B^{-1}\operatorname{ad}(\zeta_y)r_y .          \tag{8}
 \end{split}
$$
Use the moment estimate on $E$ and (3). In the third line $dD\zeta=0$ exactly. Also for $Z^C_i=B\operatorname{Im}U_i^C$,
$$
    \partial_{e,h}Z_i^C=d(i,e)v+O_k(B^{-1}K_3(i,e)).
$$
Use a direct face derivative at fixed frame and the conjugation at the base. These estimates are on the enlarged region.

For all subsequent integrations within these charts use smooth cutoffs $\chi$ that are products of link factors equal to one for $|a_l|\le B^\kappa$, zero for $|a_l|\ge2B^\kappa$, with uniformly bounded first derivatives in $a_l$. They are constant along global conjugation. They extend by zero since a limit of representatives in the smaller closed region stays in the enlarged region by compactness. On the support of a cutoff derivative the probability is $O_N(B^{-N})$ for every $N$. The derivative is polynomially bounded by (8) and the pointwise bound on $\zeta$. In finite sums of polynomial size with polynomially bounded factors, all first-derivative cutoff terms therefore cost $O_N(B^{-N})$ in every fixed $L^k$. We will write identities under these cutoffs, extending the products in adjoints by zero. The approximations of coefficients away from one have the same negligible cost where used. One may nest fixed intermediate radii between $2B^\kappa$ and $4B^\kappa$.

## 6. A smoothed terminal reading in the Coulomb frame

Work in a larger cube $P$ of side $s=C_1 R$ centered around $Q$, with fixed $C_1$ so that all the compact tests around its faces in the next step are interior to $P$. Superscripts $P$ and $Q$ henceforth distinguish the two Coulomb frames. For every row $|w_i|\le C R^{-4}$ supported there we claim, with the cutoff of $P$ understood,
$$
                           \left\|\sum_i w_i Z_i^P\right\|_2
                                     \le C\eta .                    \tag{9}
$$
The tree version for a single orientation with a spatial axis of that face first follows from [the four-direction estimate](WILSON_CURVATURE_AVERAGES.md#1-a-bound-in-the-original-law). Use a separate such tree for each orientation. Put $O_i=r_i^P(r_i^T)^{-1}$ using base frames, $o$ its tree root, $H_i=O_i-O_o$. The path of the $P$ representative gives
$$
   H_i=O_k(R/B),\qquad
    |\partial_e H_i|\le C B^{-1}
          ({\bf1}_{e\in\mathrm{path}(i)}+K_3(i,e)+K_3(o,e)).
$$
For the first bound multiply its links along the path. For the second differentiate the raw path and use (8). It suffices to bound $Y=\sum_i w_i H_i Z_i^T$ in $L^2$, since $O_o$ is an isometry.

Test (5) for one of the two factors in the square of this sum, with the cutoff squared. Write $y$ for the norm of the cutoff times $Y$. The residual and the derivative of the **same** $H_i$ cost at most $C(\eta R/B+1/B)y$ by Hölder, (3) and the segment bound. For the partner at $j$ use $\sum_i|w_i|K_3(i,e)\le C R^{-3}$ first. The derivative of $H_j$ then costs $\le C(R/B)R^{-2}/B$, since the sum over $e$ of its derivative bound is $O(R/B)$. The derivative of $Z_j^T$ costs $\le C(R/B)^2(R^{-3}+R^{-2}/B)$, using its four edges and the path hits as in §3. Thus
$$
       y^2\le C(\eta R/B+1/B)y+
                       C((RB^2)^{-1}+B^{-3})+O_N(B^{-N}).
$$
This proves (9) since $R^2\le B$. All gradients here are along raw links with the additional orientation derivative of §5, so no averaging of a signed tree difference separately from its field was assumed.


## 7. Improving the vector on the links where it is tested

We will prove for each face $f$ of $Q$ the following Ward formula in the $P$ frame, on the charts of §5:
$$
 \begin{split}
 Z_f^P&=\delta W_f+E_f,\qquad \|E_f\|_2\le C\eta,\\
 W_f(e)&=O_k(K_3(f,e))\quad\text{on all links},\\
 W_f(e)&=\beta_f(e)r^P_e+O_k(B^{-1}K_2(f,e))
                                         \quad (e\in Q).            \tag{10}
 \end{split}
$$
In the first line the norm and the integration identity include cutoffs, as described in §5. Equivalently one may multiply the left side and the vectors by the cutoffs and take the residual on the entire probability space.

Start by transferring (5) on any needed face $i$ in $P$ to this frame. Put $\widetilde V_i=O_i V_i$. Moving the rotation inside the adjoint costs $O_k(1/B)$ by (8), the tree path derivative, (3) and the segment bound. Hence
$$
     Z_i^P=\delta\widetilde V_i+O_k(\eta).                            \tag{11}
$$
For $e\in P$ we have
$$
\left|\widetilde V_i(e)-\beta_i(e)r^P_e\right|
        =O_k\left(B^{-1}
          [R K_3(i,e)+\sqrt R K_2(i,e)+K_{3/2}(i,e)]\right).         \tag{12}
$$
Indeed $O_i-O_{\mathrm{tail}(e)}=O_k(R/B)$ by §6 and (5) gives the other terms. In particular the error in (12) summed against $K_4(i,e)$ costs $O_k(R/B)$. Throughout, $\widetilde V_i(e)=O_k(K_3(i,e))$ holds directly by (5).

Now apply the compact telescope to $Z^P$ itself. On every link or cube used in this telescope, each of
$d^*Z^P-\delta r^P$ and $dZ^P$ is a sum of boundedly many terms
$$
                         B^{-1}c A_i\times Z_i^P+O_k(B^{-2}),       \tag{13}
$$
where $c$ is a bounded deterministic number and $A_i$ is a nearby component vector $a_l^P$ or $Z_j^P$. All offsets here are bounded. To check this, differentiate the Wilson price. The result at a raw link in the $P$ frame is the signed sum of its incident imaginary faces after changing the base to that link's tail. Expanding the change of base by at most four links gives (13). In the divergence of the frame itself the leading derivative cancels. By (8) each raw color direction $h$ contributes $B^{-1}J_P(y,e)[r_e^P h,r_e^P h]=0$ at its own tail $y$, leaving $O_k(B^{-2})$. For the cube use the oriented six-face identity obtained by adjacent swaps of the orders $123,213,231,321,312,132,123$. Each pair of consecutive paths gives one face, possibly inverted and transported by at most one link. In the imaginary part the first-order terms give the additive boundary, and the next terms are the cross products of two imaginary inputs. All remaining terms after scaling cost $O_k(B^{-2})$ by §4 and the face moments.

The telescope with (9) and (13) gives
$$
 Z_f^P=\delta(\beta_f r^P)+
            B^{-1}\sum_i k_{fi} A_i\times Z_i^P+O_{2}(\eta),
                  \qquad |k_{fi}|\le C K_3(f,i).
$$
An index can occur with bounded multiplicity. The Taylor remainders cost $O_2(R/B^2)$. Insert (11) in the cross products and move $A_i$ inside the adjoint. The residual costs $O_2(R\eta/B)$. In a derivative on $A_i$, (8) gives a scalar incidence or a scalar entry of $I-DJ_P$ times $r_e^P$ to leading order. Contraction with $\beta_i(e)r_e^P$ in the cross product is **zero**, by the equal colors after summing the raw color basis. The error of (12) against this derivative costs $O_2(R/B)$ before the outer sum, since the scalar kernel is bounded by $C K_4(i,e)$. The error of (8) against the entire $\widetilde V_i$ costs $O_2(\log(2R)/B)$ by (3). In total these derivatives cost at most $C R^2/B^2\le C\eta$. This step keeps the cross product until after the differentiation.

The new vector apart from the direct term is bounded by
$$
          (C_k/B)\sum_i K_3(f,i)K_3(i,e)
                                      \le (C'_k/B)K_2(f,e)
$$
by (3). It also satisfies the middle line of (10) since its indices are within $C R$. This proves (10).


## 8. Returning to the small cube

Give the $Q$ representative its own independent choice of orientation. Write $S_y=r_y^Q(r_y^P)^{-1}$ for the rotation changing frames at site $y$. As a consequence of (8),
$$
    |\partial_e S_y|\le C B^{-1}K_3(y,e),\qquad
   S_y-S_z=O_k((1+|y-z|)/B)\quad(y,z\in Q).
$$
For the latter use both representatives on a shortest path in $Q$ and (7) with its moment bounds. Multiply (10) by $S_{\mathrm{base}(f)}$ and move it inside the adjoint. The differentiated rotation costs $O_2(1/B)$ by (3). On $e$ in $Q$ the resulting vector has leading term $\beta_f(e) r_e^Q$, with the same error $O_k(K_2(f,e)/B)$ by the path estimate. Since $Z_f^Q-(d a^Q)_f=O_k(1/B)$, we obtain a vector $T_f$ for
$X'_f=(d a^Q)_f$ and residual $r_f$ such that
$$
       \chi X'_f=\delta(\chi T_f)+r_f,\qquad
       \mathbb E |r_f|^2\le C\eta^2.                                \tag{14}
$$
Here $\chi$ is the product of the two cutoffs. Products in (14) are defined by zero off the charts. On their support $T_f(e)=O_k(K_3(f,e))$ and its error on $Q$ is as just computed.

Set $M_{fi}=\sum_e T_f(e)(\partial_e X'_i)^\top$ including color indices. Only links in $Q$ affect $X'$. Thus (8), (3) and the direct incidence give
$$
  \chi\left(M_{fi}- (d\beta_f)_i I_3\right)
                   =O_k(B^{-1}K_2(f,i)).                            \tag{15}
$$
Indeed the direct error on a face uses just four edges, and the derivative error uses the entire vector bound. Since $m\le R/16$, the Green function agrees with its uncut value at every difference between these faces, with the neighboring shifts needed by $dd^*$. For the bounded exceptional cutoff scales one can instead use a cutoff with an enlarged fixed inner radius. Hence $(d\beta_f)_i=\Pi_{if}$ exactly by the Fourier symbol of the infinite projection. With the color copies understood,
$$
       \mathbb E\|r\|_2\le C m^2\eta,\qquad
     \mathbb E\|\chi(M-C_Q)\|_{\rm HS}
                        \le C m^2 B^{-1}\sqrt{\log(2m)}.            \tag{16}
$$
The logarithm comes from summing $K_2^2$ in dimension four. Both inequalities persist after orthogonal compression to any orthonormal coordinates on $X_Q$ with colors. In the first inequality one projects the rows of the vector and the residual. In the second one compresses both indices. The covariance on this space satisfies (4).

## 9. All bounded tests and the exterior

Let $u$ denote an exterior record, and $f_u$ an arbitrary measurable family of tests of modulus at most one. The support of the differentiation indices in (14) is disjoint from those links. Work in the orthonormal coordinates just described, of dimension $D_0\le C m^4$. Smooth in those coordinates by an independent centered Gaussian of standard deviation $\lambda=B^{-20}$, obtaining $f_{u,\lambda}$. Solve
$$
 \operatorname{Tr}(C_Q\nabla^2 v_u)-x\cdot\nabla v_u
            =f_{u,\lambda}(x)-\mathbb E_G f_{u,\lambda}(G),
                         \qquad G\sim N(0,C_Q).
$$
The dimension-independent bounds are $\|\nabla v_u\|_\infty\le C$, $\sup_x\|\nabla^2v_u(x)\|_{\rm HS}\le C\log(2/\lambda)$. To recall [the smoothing argument](WILSON_SPECTRAL_UPPER.md#5-from-the-force-identity-to-a-spectral-upper-bound), integrate the negative centered Ornstein–Uhlenbeck semigroup over time. The Gaussian at time $t$ has mean $e^{-t}x$ and covariance $\lambda^2 I+(1-e^{-2t})C_Q$. Differentiating its density costs $C e^{-t}(\lambda^2+1-e^{-2t})^{-1/2}$ for the gradient and $C e^{-2t}(\lambda^2+1-e^{-2t})^{-1}$ for the Hilbert–Schmidt norm of the Hessian. The latter follows by testing against any matrix of unit Hilbert–Schmidt norm and using the variance of a centered Gaussian quadratic. Integrate these bounds using (4).

Test (14) by the components of $\nabla v_u(X')$. Equation (16) proves (1) for the smoothed tests of $X'$ with weight $\chi$. No derivative in the parameter $u$ occurs, even if $f_u$ is discontinuous in that parameter. One can first use simple functions of the exterior and then disintegrate the finite-dimensional kernels. Equivalently the lifted integration by parts applies with every exterior variable held fixed.

For precision, we remove smoothing with a bound uniform in $u$ **after** taking expectation in the record. For a unit basis direction $v$ on the colored space $X_Q$, vary $a^Q$ by $H_Q v$ at the current representative. This can be realized by a raw link vector field $F$ on $Q$. On each link choose its left tangent in the current representative to be
$$
   B\left.\frac{d}{dt}\right|_{t=0}
        \exp\big((a_l^Q+t(H_Q v)_l)/B\big)\exp(-a_l^Q/B),
$$
and rotate it back by $(r_l^Q)^{-1}$ to get the coefficient of $\partial_l$. No restoring rotation is needed since $D^*H_Q v=0$. The lifted variation of $X'$ is exactly $v$. The vector has sup norm bounded by $C$ from the square-summable rows of (2), and its own-link derivatives are bounded by $C$ by (8) and smoothness of the exponential on the chart. With the cutoff included, the $L^1$ norm of $\delta(\chi F)$ is at most $C B^4$. Indeed there are at most $C R^4\le C B^2$ links, every scaled Wilson log derivative is pointwise bounded by $C B$, and cutoff derivatives have negligible integrated cost. This bound holds also when testing with an arbitrary unit bounded exterior multiplier depending on the output through a differentiable test. Thus the distributional derivative in each output direction of the joint subprobability of $(u,X')$ has variation at most $C B^4$. Integrating along translations, first on smooth tests and then by duality, the smoothing cost is at most $C D_0\lambda B^4$. The Gaussian has the same bound by (4). These errors and the removed cutoff masses are absorbed in (1).

This proves the claimed variation bound for $X'$, since the variation on the joint law with common exterior marginal is the mean conditional variation. For instance a countable determining algebra in the Euclidean output gives measurable choices approaching that supremum by simple tests. The chart for $Q$ alone depends only on its internal field and the free rotation. Discard the auxiliary cutoff of $P$ before restoring the raw links, since it need not be invariant under all desired transformations once conditioned. Gauge invariance at every vertex of $Q$ holds jointly with the exterior. Therefore applying step 3 of §1 to the recovered representative restores the joint law with that exterior up to the negligible failure probability. Variation decreases under this channel. This proves (1).

At fixed spatial sizes let even time periods tend to infinity. On every bounded slab the periodic law converges to the stationary law by the compact positive Wilson transfer with simple Perron value. Alternatively use the finite-support integration identities in the stationary law directly after this local limit. One first gets the variation bound for each finite exterior record by lower semicontinuity, then for the full exterior by increasing the records and bounded martingale convergence.


## 10. Several boxes and a spectral consequence

The same argument controls a polynomial number of disjoint enlarged patches, with one set of auxiliary fields per patch, and an exterior outside all of them. Suppose their side parameters are $m_j,R_j$ as above, with the enlarged support boxes including every differentiation index mutually disjoint. Use the full orthogonal direct sum in §8. Rectangular off-diagonal blocks of $M$ vanish identically. Compressed covariance has the same lower bound (4). The squared residual norms and the squared Hilbert–Schmidt errors add, using the entrywise $L^2$ estimates in the proof. For at most $B^A$ boxes for fixed $A$, reduce $\lambda$ to $B^{-20-2A}$ and use higher moments in the cutoff argument. In differentiating in one output direction only the local cutoffs contribute. The resulting bound against the **product** of the reference probabilities is
$$
 C_A\left(\left[\sum_j m_j^4\,\eta_j^2\right]^{1/2}
       +\frac{L}{B}\left[\sum_j m_j^4\log(2m_j)\right]^{1/2}\right).
                                                                    \tag{17}
$$
The exponents can be read either with fixed spatial sizes and long time or on growing tori under the period conditions.

On a stationary cylinder let $F$ be any complex function of the spatial cut links in a cube of side $m$, $|F|\le1$, and let $\nu_F$ be its centered spectral measure in the transfer normalized to Perron value one. The convention is that its integral against $e^{-tE}$ is the covariance at $t$ steps, with conjugation at one end. The positive transfer and the Perron transform give a positive measure, including if the reading is first gauge averaged. At an integer $t$ between $C_*R$ and $2C_* R$ the time translate is an admissible exterior reading. Thus
$$
    \nu_F([0,\theta])\le
        C e^{2 C_* R\theta}
                m^2\left(\frac{\log(2R)}{R^2}
                             +\frac{L\sqrt{\log(2m)}}B\right).       \tag{18}
$$
Indeed bound the integral from below by $e^{-t\theta}\nu_F([0,\theta])$, and bound the covariance by (1) and its unconditional version. The bound is absolute. Dividing by a variance tending to zero need not give a useful relative estimate. A state with very small overlap can still lie arbitrarily near the vacuum.


## 11. Verification and scope

The [finite replay](scripts/wilson_coulomb_box_law.py) uses open incidence matrices and a separate doubled-grid image formula at $m=1,2,3$. The one-color ranks are $17,136,513$. In these checks the projection for (4) is compressed from a larger finite periodic lattice. The largest linear identity defect was $6.11\cdot10^{-16}$ rounded. In eight nonlinear tests at $m=1,2$ and $B=16,32,64,128$, the direct log derivative and the independently re-solved gauges at positive and negative displacements agreed within $1.1\cdot10^{-8}$. The contracted moving-frame divergence times $B^2$ stayed between $2.52$ and $3.47$ in maximum entry. The [record](data/wilson_coulomb_box_law.json) includes these floats. These are consistency checks, with rounding error.

The [Lean module](UnifiedTheory/Audit/WilsonCoulombBoxLaw.lean) and [axiom report commands](scripts/CheckWilsonCoulombBoxLaw.lean) cover 18 finite implications, including the color cancellation, terminal cost comparison and row estimates. The analytic estimates and the growing-box theorem require the mathematical arguments above. In particular (1) and (18) are local estimates at a scale polynomial in the bare coefficient. The positive physical mass problem remains open.

