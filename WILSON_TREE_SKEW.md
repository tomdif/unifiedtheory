# A square sum for antisymmetric Wilson readings and a longer interior Ward identity

25 December 2026 AST · Proof for review · [Slice estimates](WILSON_SLICE_CURVATURE.md) · [Coulomb gauge and adjoints](WILSON_COULOMB_BOX_LAW.md)

## 1. The two estimates

Use the isotropic four-dimensional $SU(2)$ Wilson law with probability Haar and weight $\exp(b\sum_f\operatorname{Re}U_f)$ in unit quaternions. Put $B=\sqrt b$ and take $B$ large. We give two estimates in this law. All constants are uniform in any larger periods obeying the stated conditions. A fixed embedding or path constant can affect the constants below. In a marked interval use temporal gauge along its chosen clock axis, with the full gauge projection retained on the unmarked interval.

1. Suppose on $k$ consecutive steps of a clock of period $p$ we read antisymmetric real kernels $F_i(X_i,X_{i+1})$ of consecutive transverse slices. For $1\le k<p$,
$$
  \boxed{\displaystyle
  \mathbb E\left(\sum_{i=1}^k F_i\right)^2
       \le\left(1+\frac{p-1}{p-k}\right)\sum_{i=1}^k\mathbb E F_i^2 .}    \tag{1}
$$
   For crossing curvatures symmetrized between two coordinate transports of lengths $O(R)$ the bound on the right is at most $C\sum_{i,e}|a_{ie}|^2$ for $2k\le p$, $R\le B^{2/3}$, with the coefficients and supports of §3. Thus a four-dimensional weighted average with individual weights $O(R^{-4})$ costs $O(R^{-2})$ in $L^2$ even at $R\asymp B^{2/3}$. Only the symmetrized reading is covered by that assertion.
2. Take dyadic $R\asymp B^{2/3}$, even spatial periods at least $C_* R\log(2B)$ and time period at least $C_*R$ with $C_*$ sufficiently large. For any face $f$ at base $x$, put $Z_f=B\operatorname{Im} U_f$ in the **raw** frame at $x$. Use $\partial_{e,h}=B^{-1}\nabla_{e,h}$ for left multiplication on a raw link by direction $h$ and $\delta$ for the summed Wilson adjoint. There is a matrix field $W_f(e)$ supported, including its field dependence, within $C R$ of $f$, with
$$
 \begin{split}
 Z_f&=\delta W_f+\rho_f,\qquad
        \|\rho_f\|_2\le C B^{-4/3}\log(2B),\\
 W_f(e)&=\beta_{f,R}(e)\operatorname{Ad}(U_{x\to y})
                      + O_q(B^{-1}K_2(f,e)),\qquad
 W_f(e)=O_q(K_3(f,e)).                                              \tag{2}
 \end{split}
$$
   Here $y$ is the tail of $e$, $K_j(f,e)=(1+\operatorname{dist}_\infty(f,e))^{-j}$, and $O_q$ denotes a bound in every fixed finite $L^q$, with its own constant. Use any fixed paths in the patch of length at most $C(1+\operatorname{dist}(x,y))$. The deterministic $\beta_{f,R}$ is $d^*$ applied to the cutoff Green function on the unit two-form at $f$, as in [the compact telescope](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity). It equals the uncut row $\beta_f$ up to a fixed fraction of $R$. Its sup bound is $C K_3$. A useful feature of (2) is $\|\rho_f\|_2=o(1/B)$ even for a single unaveraged color.

The earlier [tree identity](WILSON_LONG_WARD.md#3-re-rooting-and-three-substitutions) gives $O_q(B^{-1}\log(2B))$ at its longest scale. We will use that result inside the larger patch, taking a separate root for each use. The present remainder is estimated in $L^2$. This distinction matters for products.

## 2. The sign on the finite circle

Write $U$ for the unprojected transfer, the Gaussian crossing kernel times the two transverse half weights. It is positive self-adjoint as an operator, and commutes with the orthogonal projection $P$ onto the gauge singlets. Write $Z=\operatorname{Tr}(P U^p)$. On any consecutive $p-1$ steps, Haar changes of variables put the clock links to identity. Closing the last step averages the residual twist, giving $P$ there. Thus on each of these $p-1$ steps a real bounded reading $F$ has the same second moment $D(F)$. The same formula applies to any shorter marked interval, including the common color axes. No projection is inserted between noninvariant readings.

Let $C_F(X,Y)=U(X,Y)F(X,Y)$. It is skew-adjoint for real antisymmetric $F$. At positive lag $d\le p-2$, for any two such readings the negative of their product expectation in chronological order is
$$
  Q_d(F,G)=-Z^{-1}\operatorname{Tr}
          (P U^{p-d-1} C_F U^{d-1} C_G).
$$
This is a positive semidefinite real bilinear form. It is the Hilbert–Schmidt pairing of $Z^{-1/2}U^{(d-1)/2}C_F U^{(p-d-1)/2}P$ with the same expression for $G$. In particular the distinct steps with identical readings have nonpositive correlation. Repeating $F$ for $p-1$ steps and using nonnegativity of the second moment of that sum gives
$$
      2\sum_{d=1}^{p-2}(1-d/(p-1)) Q_d(F,F)\le D(F).
$$
In the square for the $k$ varied readings use $2|Q_d(F_i,F_j)|\le Q_d(F_i,F_i)+Q_d(F_j,F_j)$. Each step has at most two partners at any given distance $1\le d\le k-1$. Removing the weight costs at most $(p-1)/(p-k)$, proving (1). The argument uses no large-volume comparison. Bounded truncations preserving antisymmetry extend it to readings with finite second moments.

## 3. Getting the one-step square sum at larger radii

Use at most $C R^3$ distinct transverse slots $e$ and a transverse tree from a common root to their tails, of depth $\le C R$. Write $L_e$ for each path product and use $u$ an imaginary coordinate unit. In the common frame put
$$
 v_e(X)=\overline{L_e(X)}\,u L_e(X)X_e,\qquad
 F(X,Y)=\tfrac B2\sum_e a_e[v_e(X)+v_e(Y)]\cdot(Y_e-X_e).
$$
This takes the average of two conjugations of $B\operatorname{Im}(Y_e\overline{X_e})$, by $L_e(X)$ and $L_e(Y)$, and then the $u$ component. It is skew. The coefficients are real deterministic. We may use a different tree on each step. We claim $D(F)\le C\|a\|_2^2$.

For derivatives in the next calculation extend the quaternions as real variables using conjugation for inversion. The [two-copy normal-ordering inequality](WILSON_SLICE_CURVATURE.md#2-a-sign-in-the-even-moments-of-a-kernel) and Cauchy give
$$
              D(F)\le \sum_{j\ge1}\frac{B^{-2j}}{j!}
                          \sum_I\mathbb E|\partial^j_{X,I} F|^2 .  \tag{3}
$$
Here $I$ is an ordered list of $j$ slot-coordinate indices and the derivatives in this equation are ordinary ambient ones. Indeed the two copies use $Y$ and $X$ derivatives and their squared norms agree by reversal. The unmarked outside positive kernel is the same one as in the single-slice inequality.

* If one of the $j$ derivatives hits the difference, fixing that position fixes the slot $e$. The other indices take at most $(C R)^{j-1}$ values per slot. Each derivative of the frame for given indices is bounded by $C^j$ by bounded multiplicity. The contribution inside (3), before its multiplier, is at most $C^j j^2 B^2 R^{j-1}\|a\|_2^2$.
* If the difference is untouched and $j\ge2$, use $\|B(Y_e-X_e)\|_2\le C$ and Cauchy over at most $C R^3$ labels, counting at most $(C R)^j$ lists per label. The cost is at most $C^j R^{j+3}\|a\|_2^2$.
* When just one derivative hits a frame, a hit on the final $X_e$ costs $C\|a\|_2^2$ in total. For a tree edge $l$ the labels whose paths use it have the same prefix $P_l$ through $l$. Write $L_e=P_l S_e$. The differentiated color $\partial_l(\overline P_l u P_l)$ for one coordinate is imaginary of norm at most two. Expand it in a real basis and pull the three bounded coefficients out of the corresponding sums over those labels. Each sum is an unsymmetrized slice reading with paths $S_e$ from the common new root. By [the one-slice estimate (2)](WILSON_SLICE_CURVATURE.md#1-two-estimates) it costs at most $C(1+R^2/B)\|a_{\{e:l\in L_e\}}\|_2$ in second-moment norm. The prefix coefficients need no independence. In summing squares over $l$ each slot occurs at most $C R$ times.

With the multipliers in (3), these bounds give
$$
           D(F)\le C\big(1+R^5/B^4+(R/B^2)(1+R^2/B)^2\big)\|a\|_2^2 .
$$
This proves the claim. In fact this part works to $R\le B^{4/5}$. Summing (1) for the three color axes gives the stated four-dimensional estimate. The use of a **common tree** on each slice is what permits the prefix estimate without a factor equal to the number of slots in the slice.

## 4. A Coulomb representative on the larger cube

From here on set $R\asymp B^{2/3}$ as in (2). Work on an open cube $P$ of side $s=C_1R$ containing all the tests around $f$ well inside it. Put $r$ equal to the largest dyadic $\le\sqrt B$, $\eta_0=r^{-2}\log(2r)$. Use also small auxiliary patches of size $C r$. We verify the following extension of [the conditions and estimates (7)–(8)](WILSON_COULOMB_BOX_LAW.md#4-a-small-coulomb-gauge-in-the-actual-law) to $P$. Except on a set of probability $O_N(B^{-N})$ for every fixed $N$, there are $g_y\in SU(2)$ such that
$$
     g_y U_{yz}g_z^{-1}=\exp(a_{yz}/B),\qquad
       D^*a=0,\quad \max_l|a_l|<B^\kappa,\quad a_l=O_q(1),
                         \qquad \kappa=1/40 .                       \tag{4}
$$
Here $D$ is the vertex gradient on $P$. We include the indicator of existence in moment estimates.

Cover $P$ by overlapping cubes of side $O(r)$ with centers $c$ on an $r$-grid, allowing extension beyond $P$. Use nonnegative partition weights $\omega_c(y)$ summing to one with bounded overlap, slope bounded by $C/r$ and supports with a one-link buffer inside the cubes. For example use products of linear hats of width $2r$ on the grid with cubes of side $4r+4$. Take the small Coulomb representatives of the cited result. To align one at $c$, set the gauge transformation there to the product $T_c$ along a fixed ordered coordinate path from the common root of $P$. This uses the free constant left rotation. On its cube, call the resulting gauge transformation at $y$ by the name $g_y^c$.

We have $g_y^c-T_y=O_q(r/B)$. Indeed on a coordinate path inside the small cube from $c$ to $y$ the represented product differs from one by $O_q(r/B)$ by the small cube link bounds. The raw path first to $c$ and then to $y$ differs from the direct coordinate path by interchanging a bounded number of coordinate legs, with cancellations of opposite steps. Each change costs $O_q(s^{1/2+1/8}/B)=O_q(r/B)$ in chord by [the rectangle estimate (11)](WILSON_LONG_STRIPS.md#7-higher-moments-of-a-rectangle-at-a-weak-boundary). Its size and period hypotheses hold since $s=O(B^{2/3})$. Use $C_*$ large enough to contain these legs. Small cube failures have arbitrarily small polynomial probability by a union bound.

Set $w_y=\sum_c\omega_c(y)g_y^c$. With the same probability convention $|w_y|>1/2$ everywhere by comparison to $T_y$. For $l=yz$,
$$
 w_y U_l-w_z=\sum_c\omega_c(y)(g_y^c U_l-g_z^c)
                  +\sum_c(\omega_c(y)-\omega_c(z))(g_z^c-T_z)
                     =O_q(1/B).
$$
Normalize $w_y$ to unit length. This preserves the bound by Lipschitz continuity and equivariance of normalization. The resulting scaled shortest logs $x_l$ are $O_q(1)$ by the global chord bound for the shortest log. In particular $\max|x_l|\le B^{\kappa/2}$ except with the same negligible probability. This construction needs no differentiation of the patching procedure.

For the final correction solve for a mean-zero vertex array $\psi$ so that rotation by $\exp(\psi_y/B)$ gives scaled log $a=x-D\psi+F(\psi)$ with $D^*a=0$. Write $J=(D^*D)^\dagger D^*$, $H=d^*\Delta_2^{-1}$ on $P$ as in [the open-cube estimates (2)–(3)](WILSON_COULOMB_BOX_LAW.md#2-open-cube-linear-estimates). Use $\psi=J(x+F(\psi))$ on $\|D\psi\|_\infty\le B^\kappa/2$. The norm of $DJ$ on sup is $O(\log(2s))$. The log error is zero at $\psi=0$ and its Lipschitz constant from this gradient norm to sup is $O(sB^{\kappa-1})$ by the same product estimate as for the small cubes. This tends to zero even with the logarithm. Thus the map preserves the ball and contracts. The bound on $\max|a_l|$ follows. The uniqueness up to constant rotation in $\max|a_l|<4B^\kappa$, by the vertex Poincaré estimate, and the inverse for its linearized equation require only $sB^{\kappa-1}=o(1)$.

For clarity, give the transformations a free uniform common left rotation, put $r_y^P=\operatorname{Ad}g_y$ and use the mean-zero lift of raw derivatives of [the moving frame calculation](WILSON_COULOMB_BOX_LAW.md#5-differentiating-moving-frames). This lift adds a Haar-divergence-free vertical derivative. For a raw color unit $h$ on $e$, set $v=r_e^P h$, with link frames always taken at tails. On the enlarged region the restoring parameter satisfies $|\zeta_y|\le C K_3(y,e)$ and
$$
    \partial_{e,h} r_y^P=B^{-1}\operatorname{ad}(\zeta_y) r_y^P .
$$
The bound follows by the weighted sup perturbation argument there with factor $Cs B^{\kappa-1}$. Use smooth conjugation-invariant link cutoffs as there from $B^\kappa$ to $2B^\kappa$, extending by zero. All first cutoff derivatives are negligible in every fixed moment by the success estimate, uniqueness and polynomial bounds. We suppress these cutoffs where harmless. The formulas for adjoints below apply in this lifted law. At the end the free rotation can be integrated out.

We now establish the moment assertion of (4), needed also for the more precise derivatives. Use the old [tree formula (9)–(10)](WILSON_LONG_WARD.md#3-re-rooting-and-three-substitutions) at radius $r$, rooted individually at the base of each face $i$ in $P$. Thus for **raw** $Z_i$ we have
$$
 Z_i=\delta V_i+O_q(\eta_0),\qquad V_i(e)=O_q(K_3(i,e)),\qquad
 V_i(e)-\beta_{i,r}(e)r_e^{T_i}
              =O_q(B^{-1}(K_2+K_{3/2})(i,e)).                     \tag{5}
$$
The parent distance plus one here is one. The frame $r_e^{T_i}$ is the adjoint of the ordered product from $i$ to the tail of $e$. Choose the path inside $P$ whenever both endpoints belong to $P$. Multiplying by $r_i^P$, moving it into the divergence and using $\sum_e K_3(i,e)^2\le C$ gives
$$
           Z_i^P=\delta\widetilde V_i+O_q(\eta_0),\qquad
                        \widetilde V_i(e)=r_i^P V_i(e).             \tag{6}
$$
Before (4)'s moment bound, the direct face derivative is bounded on four slots and the frame hit costs $C B^{-1} |Z_i| K_3(i,e)$.

For a deterministic row $|c_i|\le C K_3(l,i)$, a component $Y$ of $\sum_i c_i Z_i^P$ has all fixed moments bounded. Indeed use (6) against $Y^{2m-1}$, taking cutoffs on the sums. The total residual costs $O_q(s\eta_0)=O_q(1)$. The contraction of the weighted vectors against $\partial Y$ costs in each $L^q$ at most
$$
  C_q\sum_{i,j}K_3(l,i)K_3(l,j)
      \big[K_3(i,j)+B^{-1} K_2(i,j)\big]\le C'_q .
$$
Use $K_3*K_3\le C K_2$, then the sums of $K_2K_3$ and $B^{-1} K_2^2$ at one center. Hölder gives the assertion after division by the highest lower moment power. Since $a=H\,d a$ and $d a=Z^P+O(B^{2\kappa-1})$ pointwise on the chart, $H$ has rows of the permitted type and the last error contributes $O(sB^{2\kappa-1})=O(1)$. This proves (4).

## 5. A terminal reading in this frame

With (4), the more precise derivative estimates of the cited moving frame calculation now hold, since the Green estimates are uniform. For $e$ in $P$ they read
$$
 \begin{split}
 \zeta_y &=J(y,e)v+O_q(B^{-1}K_2(y,e)),\\
 \partial_{e,h}a_l &=(I-DJ)(l,e)v+
                      O_q(B^{-1}\log(2s)K_3(l,e)),\\
 \partial_{e,h}Z_i^P&=d(i,e)v+O_q(B^{-1}K_3(i,e)).
 \end{split}                                                       \tag{7}
$$
Also for $e$ in $P$,
$$
       \widetilde V_i(e)=\beta_{i,r}(e)r_e^P+
                         O_q(B^{-1}(K_2+K_{3/2})(i,e)).            \tag{8}
$$
Indeed comparison in (5) now uses a path starting at $i$ whose product in $P$ has distance $O_q((1+\operatorname{dist}(i,e))/B)$ from one, by (4). The bound $O_q(K_3)$ for $\widetilde V$ holds on all links. Derivatives of the $P$ frame outside $P$ vanish.

Fix an orientation with one spatial axis $\mu$ first. For deterministic weights $|w_i|\le C R^{-4}$ on this orientation in an interior cube of side $O(R)$ we claim
$$
                 \left\|\sum_i w_i Z_i^P\right\|_2
                        \le C B^{-4/3}\log(2B).                   \tag{9}
$$
Connect the root through the $\mu$ layers by straight steps. In each transverse layer take the same ordered coordinate tree. By §§2–3 the symmetrized reading from these paths costs $O(R^{-2})$ in second-moment norm. In the raw law these two paths from the common root to the face base are the one through its own layer, and the one through the next layer followed by the reverse $\mu$ step at the base. This follows by setting the consecutive $\mu$ steps to identity, including any connecting root steps. Multiplying the sum by the common root rotation of $P$ preserves its norm. Thus it suffices to estimate either difference
$$
        Y=\sum_i w_i H_i Z_i^P,\quad
       H_i=\operatorname{Ad}(\text{path to }i\text{ in }P)-I .
$$
Each path has a bounded number of straight legs. From (4) and the endpoint derivatives, writing $o$ for the root,
$$
 H_i=O_q(R/B),\qquad
 |\partial_e H_i|\le(C/B)
       ({\bf1}_{e\in\mathrm{path}(i)}+K_3(o,e)+K_3(i,e)).            \tag{10}
$$
Here and below bounded multiplicities can be included in the indicator.

There is a cancellation in differentiating the **same** $H_i$ against $\widetilde V_i$. Explicitly,
$$
 \left\|\sum_{e,h}(\partial_{e,h} H_i)\,\widetilde V_i(e) h\right\|_q
                              \le C_q R/B^2,                      \tag{11}
$$
where $h$ runs over the three color units. To see it, write the path as the raw product with the two endpoint gauges. For each raw link hit, up to sign its contribution is $B^{-1}\operatorname{ad}(A v) L$ where $A$ is the adjoint of a prefix in $P$, and $L=I+H_i$. For a reversed link use the prefix including that step. The endpoint hits are $B^{-1}\operatorname{ad}(\zeta_o)L$ and $-B^{-1} L\operatorname{ad}(\zeta_i)$. Replace every prefix and $L$ by identity, $\zeta$ by $Jv$ and $\widetilde V_i(e)h$ by $\beta_{i,r}(e)v$. All terms vanish by $[v,v]=0$. Each discarded rotation error costs $O_q(R/B)$ before the derivative factor by (4). Sum the $K_3(i,e)$ bound along the legs or against endpoint $K_3$. The $\zeta$ errors use $K_2$ against $K_3$ and those of (8) use the sum of $K_{3/2}$ along the legs or against endpoint $K_3$. These sums are bounded uniformly, proving (11). The cost $1/B$ without this cancellation would be too large.

Put $y=\|Y\|_2$ with chart cutoff. Test (6) inside the first factor in $\mathbb E|Y|^2$. Its remainder and (11) cost $C(\eta_0 R/B+R/B^2)y$. For the hits on the second factor, sum $\sum_i |w_i|K_3(i,e)\le C R^{-3}$ first. Use $\sum_e |\partial_e H_j|\le C R/B$ and the last line of (7). Consequently
$$
 y^2\le C(\eta_0 R/B+R/B^2)y+
        C\big[(R/B) R^{-2}/B+(R/B)^2(R^{-3}+R^{-2}/B)\big]+O_N(B^{-N}).
$$
The terms independent of $y$ are $O(1/(RB^2)+B^{-3})$. This proves (9). Every orientation has a spatial axis, and we can choose different paths for different orientations in this comparison.

## 6. Finishing the Ward identity

Apply the compact telescope (4)–(5) of [the boundary calculation](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity) in the interior of $P$, in its common color coordinates. In this frame the divergence and cube errors are given by [the local expansion (13)](WILSON_COULOMB_BOX_LAW.md#7-improving-the-vector-on-the-links-where-it-is-tested). To recall the ingredients, $d^* Z^P$ is the score $\delta r^P$ plus base changes of the incident faces and a frame-divergence term. The leading frame-divergence term vanishes by $[v,v]=0$ in (7). The additive cube boundary $dZ^P$ follows from the ordered product of the six faces after transporting to the same corner. To second order in imaginary inputs the quaternion product contributes cross products. Together with the moment estimates (4), this gives on each cell for $d^*Z^P-\delta r^P$ and $dZ^P$ bounded sums of $B^{-1} c A_i\times Z_i^P+O_q(B^{-2})$, where $A_i$ is a nearby $a_l$ or $Z_j^P$, with bounded offsets and bounded deterministic coefficients. The base changes themselves use only bounded paths.

Use (9) for the terminal average. Summing the first corrections over the dyadic tests gives
$$
 Z_f^P=\delta(\beta_{f,R} r^P)+
         B^{-1}\sum_i k_{fi} A_i\times Z_i^P+
                       O_2(B^{-4/3}\log(2B)),\qquad
               |k_{fi}|\le C K_3(f,i).                            \tag{12}
$$
The labels allow bounded multiplicities. The local Taylor errors cost $O_q(R/B^2)$. Insert (6) in the cross products, moving $A_i$ inside each adjoint. Its partner remainder costs $O_2(R\eta_0/B)$. For a derivative on $A_i$, (7) has leading term a scalar bounded by $C K_4(i,e)$ times $v$. Its cross product with the leading term of (8) vanishes. The error of (8) against $K_4$ sums to $O_q(1/B)$, and that of (7) against the full vector to $O_q(\log(2s)/B)$. Thus all product derivatives together cost $O_2(R\log(2s)/B^2)$. The added vector is bounded in $L^q$ by
$$
     C_q B^{-1}\sum_i K_3(f,i)K_3(i,e)\le C'_q B^{-1} K_2(f,e).
$$
In particular the vector in this frame has the desired leading part and is $O_q(K_3(f,e))$. Take $C_1$ large so all derivative indices used in (12) and the insertions are within $P$.

Finally multiply (12) after this substitution by $(r_x^P)^{-1}$. Move that rotation inside the adjoint. Its derivative gives $-B^{-1}(r_x^P)^{-1}\operatorname{ad}(\zeta_x)$ on a column. By (7) the leading term on $\beta_{f,R}(e)v$ vanishes, and the errors cost $O_2(B^{-2})$ in total by $K_2$ against $K_3$. Integrate out the common left rotation. This gives the ordinary raw adjoint identity with the cutoff on the raw $Z_f$ removable at negligible moment cost. The returned leading rotation is $(r_x^P)^{-1}r_e^P$. By (4) it differs from the raw path adjoint in (2) by $O_q((1+\operatorname{dist}(f,e))/B)$. This completes (2). The leading approximation to $W_f$ here is used **after** taking the adjoint identity, never differentiated as an error estimate.

## 7. Scope

Formula (2) controls testing against any bounded smooth function of the whole lattice, with its derivatives paid explicitly. On a fixed number of straight lines the $K_2$ error is summable. If in addition the test uses only links outside the support, the adjoint term integrates to zero against that test. This local estimate by itself supplies neither an iteration to macroscopic scales nor a lower bound on a physical transfer energy.
