# Local Gaussian domination for a word and a slow even test in a dynamical slab

25 December 2026 AST · Proof for review · [One seam](WILSON_SEAM_ISLANDS.md) · [Gaussian commutator](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives) · [Route D, Mechanism Hunt 4 §2.3](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4_NONABELIAN_STRONG_SEAM_AND_TOMBOULIS_DECIMATION.md) · [Winding infrared bound](WILSON_WINDING_INFRARED.md)

## 1. The slab and the claim

Freeze the outer spatial fields $U_0,U_h$ of a Wilson slab over a three-dimensional spatial torus, with $h\ge1$ temporal steps. **Integrate** all $h-1$ interior spatial layers $U_i$ and all temporal links $q_i(x)$ going from layer $i-1$ to layer $i$. Site gauge transformations at layers $1,\ldots,h-1$ are redundant. Write
$$
        W_x=q_1(x)\cdots q_h(x)\in S^3 .
$$
For a spatial edge $e=(x,y)$ the electric terms of the energy are
$$
      \sum_{i=1}^h b_i\left(1-q_i(x)\cdot
                 [U_{i-1}(e)q_i(y) U_i(e)^{-1}]\right).
$$
Allow arbitrary fixed positive $b_i$. Interior magnetic plaquettes have fixed nonnegative layer-dependent Wilson coefficients. The powers in the bounds below concern spatial volume $V=L^3$ at **fixed** coefficients and thickness. Use the sum of the single-link round gradient forms, or the sum of the rate-one single-link heat-bath forms. Test on functions invariant under the interior gauge group and even under $W\mapsto-W$ on the whole slice. Denote the infimum of the nonconstant Rayleigh quotients by $\gamma_+^{(h)}$.

Put
$$
       u_h=\frac14\left(\prod_{i=1}^h(1+4/b_i)-1\right),\qquad
       G_3=\int_{[-\pi,\pi]^3}\frac{d^3k}{(2\pi)^3\,2\sum_j(1-\cos k_j)} .
$$
**Theorem.** Assume $4G_3 u_h<1$. If both outer faces have an internal spatial cube of even side $R$ at the same location with
$\|1-U_0(e)\|,\|1-U_h(e)\|\le 1/R$
in quaternion chord on all its internal edges, then for all sufficiently large $R$,
$$
                        \gamma_+^{(h)}\le C/R .                         \tag{1}
$$
This allows **arbitrary** exterior links outside the cube. Thus when the exterior is drawn from any of the bounded-coefficient Wilson laws of [the one-seam result](WILSON_SEAM_ISLANDS.md#5-frequency-in-a-wilson-background), with probability tending to one,
$$
             \gamma_+^{(h)}\le C
                       \left(\frac{\log\log V}{\log V}\right)^{1/3}.     \tag{2}
$$
The constants may depend on all the fixed parameters. There is no assertion about the physical transfer gap or even the rate of a local observable at a specified position.

An equivalent version fixes all temporal links except those of one layer. Use gauge changes at the interior sites to make all the fixed temporal links identity, keeping the two boundary frames fixed. This is possible independently on the two sides of the remaining layer. Integrating those temporal links in the original formulation gives a product of normalized Haar volumes, by the change of variables in the other links. The $W$ law is the same in this gauge. In the fixed-link presentation $W$ is the remaining temporal link up to fixed left and right factors. The tests below have the same upper bound on their Dirichlet forms in either presentation. If the exterior in the latter presentation is sampled from the full law, use the two original spatial faces for the rare-cube event.

For isotropic $b_i=b$ the sufficient condition is
$$
                b>4/((1+1/G_3)^{1/h}-1).                              \tag{3}
$$
With the [rational enclosure](data/wilson_seam_islands.json), sufficient values include $1.011$ for one step, $3.262$ for two steps and $5.674$ for three steps. For the last case the two moving spatial layers are precisely the proposal $R_{\rm slab}=1$ of Route D. The proof excludes extending that particular uniform conditional gap strategy to all $b$ at this thickness. **The experiment at $b=2.30$ remains open.** The theorem also allows a larger thickness depending on $b$ to evade (3).

The main step is a word version of the projected exponential estimate in the one-seam proof. A second-moment bound on a periodic cube alone would not justify a comparison at arbitrary exterior spins with an exponential cost in its surface area.

## 2. A comparison on a single column

Write $X=(q_1,\ldots,q_h)$, $Y=(q'_1,\ldots,q'_h)$ for two columns of unit quaternions. Put
$$
       G(X,Y)=\exp(-\tfrac12\sum_i b_i |q_i-q'_i|^2),\qquad
       W(X)=\prod_i q_i .
$$
For every $\kappa>u_h$ there is a $\rho>0$ such that for every $a\in\mathbb R^4$, $|a|\le\rho$, one can find a real Hilbert space, unit vectors $v_X$ with Gram kernel $G$, and an orthogonal map $O_a$ on that space, satisfying **pointwise**
$$
       0<G(X,Y)\exp\left(a\cdot(W(X)-W(Y))-\tfrac\kappa2|a|^2\right)
                         \le\langle v_X,O_a v_Y\rangle.                \tag{4}
$$
The comparison is only needed for small sources. In particular it requires no positive definiteness assertion for the kernel obtained by dividing $G$ by a Gaussian in $W(X)-W(Y)$.

Use the real sequence space indexed by multi-indices in the $4h$ coordinates. Write $\beta_j=b_i$ for a coordinate of slot $i$. Use the unit vectors and lowering operators
$$
       v_X(\nu)=e^{-\sum_j\beta_j X_j^2/2}
                   \prod_j\frac{(\sqrt{\beta_j}X_j)^{\nu_j}}{\sqrt{\nu_j!}},
       \qquad A_j e_\nu=\sqrt{\nu_j/\beta_j}\ e_{\nu-e_j}
$$
with zero output for $\nu_j=0$. They have $\langle v_X,v_Y\rangle=G(X,Y)$, $A_j v_X=X_j v_X$ and $[A_j,A_k^*]=\delta_{jk}/\beta_j$. For nonzero $a=t z$, $t=|a|$, $|z|=1$, take the ordinary multilinear extension $B(X)=z\cdot W(X)$, $L=B(A)$, and skew matrix $D=L^*-L$. At zero take $O_0=I$. On the coherent vectors,
$$
 \begin{aligned}
     \langle v_X,D v_Y\rangle &= (B(X)-B(Y))G(X,Y),\\
     \langle v_X,D^2 v_Y\rangle
              &=\big((B(X)-B(Y))^2-J(X,Y)\big)G(X,Y),\\
     J(X,Y)&=\sum_{\alpha\ne0}
           \frac{\partial^\alpha B(X)\partial^\alpha B(Y)}
                             {\alpha!\prod_j\beta_j^{\alpha_j}} .
 \end{aligned}                                                        \tag{5}
$$
Indeed moving lowerings past raisings in $LL^*-L^*L$ gives the contracted derivatives in the [Gaussian inequality](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives). Here one can simply expand by subsets of slots. Each slot contributes either no contraction, or the pair of identical coordinate indices with factor $1/b_i$. The empty subset gives $L^*L$. In $D^2$ the commutator occurs with a minus sign. All finite products are defined on $v_X$ by the factorial tails.

For each subset $S$ of $j\ge1$ slots the sum of squares of coordinate derivatives on those slots is $4^{j-1}$. Fix any $j-1$ derivative units. The last free quaternion slot enters as a linear functional of norm one by quaternion isometry. Consequently
$$
       |J(X,Y)|\le \sum_{S\ne\varnothing}4^{|S|-1}\prod_{i\in S} b_i^{-1}
                     =u_h .                                         \tag{6}
$$

To avoid any domain issue with exponentiating $D$, project to total degree at most $m$ by $P_m$ and use the bounded finite-rank skew matrix $D_m=P_m D P_m$. For $j=1,2,3$, $D_m^j v_X\to D^j v_X$ in norm uniformly over the columns and unit $z$. Each fixed product is a finite sum over paths of length at most $3h$ in coordinate indices, moving degree by at most $3h$ and bounded by a fixed polynomial in the starting degree. Differences require starting degree at least $m-3h$. The squared norm of the degree-$n$ slice of $v_X$ is $e^{-s}s^n/n!$ with $s=\sum b_i$. This proves the uniform assertion. Choose $m=m(t)$ so that the first two matrix elements in (5) with $D_m$ differ by at most $t^2$ from their limits. As $e^{s'D_m}$ is orthogonal for all real $s'$, the Taylor remainder after degree two is bounded in norm on $v_Y$ by $t^3\|D_m^3v_Y\|/6$. It follows that $O_a=e^{tD_m}$ satisfies
$$
  \langle v_X,O_a v_Y\rangle
     =G(X,Y)\left(1+t\Delta B+\tfrac12t^2((\Delta B)^2-J(X,Y))
                             +O(t^3)\right)
$$
uniformly, since $G\ge e^{-2\sum b_i}>0$. The positive margin $\kappa-u_h$ proves (4) for small enough $\rho$. This is an existence proof for the radius. No claim of a useful numerical radius when $h$ is large is made.

## 3. Reflection in a spatial direction

For now use a spatially periodic slab of even side $R\ge4$ with both exterior spatial fields identity. Denote its expectation by $\langle\cdot\rangle_0$. Give each oriented spatial edge a source $a_{xy}$ with $a_{yx}=-a_{xy}$ and $|a_{xy}|\le\rho$. Count each edge once. We claim
$$
             \left\langle \exp\sum_{(x,y)} a_{xy}\cdot(W_x-W_y)
                       \right\rangle_0
                \le \exp\left(\tfrac\kappa2\sum_{(x,y)} |a_{xy}|^2\right).   \tag{7}
$$
Let $Z(a)$ be the left side times the reciprocal of the right side.

Reflect across two opposite spatial bond planes. At every interior layer, gauge all spatial links crossing these planes to identity. The crossing bonds are vertex-disjoint within each layer. For fixed crossing links apply gauge changes at one endpoint of each, and change the remaining integration variables by left and right multiplication. The Haar factors of the crossing links then integrate to one. No source changes, since the endpoint frames of $W$ are fixed. The same calculation holds for the two reflected fields below. The two outer faces already have identity spatial links.

In this gauge the electric crossing weights are precisely $G(X,Y)$ on each crossing column pair. Every magnetic crossing weight is a Gaussian kernel on corresponding tangential spatial links of the two halves, by the two identity links on the plaquette. These are Gram kernels. All within-half weights are nonnegative. Orient crossing edges from the first half to the second. By (4) we can bound their modified electric kernels from above by the inner products in (4), each positive pointwise. The product is an inner product of tensor vectors, with orthogonal maps only on one side. Integrate the half-vectors with their within-half weights and use Cauchy–Schwarz. In the two squared norms the orthogonal maps disappear, so the original crossing weights with **zero** crossing sources are restored. We obtain
$$
                   Z(a)^2\le Z(a_L) Z(a_R)
$$
where the new source arrays copy the left and right interiors respectively by spatial reflection, using antisymmetry when orientation reverses, and set crossing entries to zero. Reflection of a half is a symmetry of all the unsourced weights.

Maximize $Z$ on the compact product of balls and select a maximizer with the fewest nonzero edges. Both reflections also maximize. The average number of nonzero edges of the two copies is the original count minus nonzero crossing edges. Since each edge can be crossed, the selected field vanishes. This proves (7). Positivity in (4) is used before Cauchy–Schwarz, with the nonnegative Boltzmann weights of both halves.

## 4. Small sources suffice for an exponential estimate

Choose $u_h<\kappa<1/(4G_3)$. Partition the spatial cube into rectangular boxes $D$ with side lengths between $r$ and $2r$, using consecutive intervals in each direction. Let $P$ remove each separate box mean. Write $d$ for the oriented difference using only edges internal to each box, $\mathcal N=d^*d$ for the direct sum of free box Laplacians and $S=d\mathcal N^+$ with the inverse extended by zero on box constants. Then
$$
         d^* S=P,\qquad S^* S=\mathcal N^+,\qquad
         \|S\|\le Cr,\qquad \operatorname{Tr}\mathcal N^+
                                  =(4G_3+o(1))R^3 .                   \tag{8}
$$
All arrays have four components. The $o(1)$ is uniform as $r\to\infty$. For side $n$ the eigenvalues in one dimension are $2(1-\cos(\pi k/n))$, $0\le k<n$, with normalized cosine eigenvectors at the half-shifted sites. Sum these eigenvalues in three dimensions. The first positive one is bounded below by $c/r^2$. In the normalized trace the zero mode is omitted. The sum with $0<|k|\le \epsilon r$ contributes at most $C\epsilon$ by the bound $C r^2/|k|^2$ for the inverse and the shell count. The complementary Riemann sums give the octant integral, hence (8). The same eigenvectors have squared entries at most $8/|D|$. The diagonal of the scalar inverse in each box is therefore bounded by $C$. Each row of $S$ has Euclidean norm at most $Cr$ from the operator bound alone. We next use the sharper estimate
$$
                          \|\operatorname{row}_e S\|_2\le C .           \tag{9}
$$
Indeed for a normalized scalar mode $\psi_k$ with eigenvalue $\ell_k$, its edge difference has magnitude at most $C\sqrt{\ell_k/|D|}$ by subtracting consecutive cosines. Thus the row norm squared is at most $C |D|^{-1}\sum_{k\ne0}1/\ell_k\le C$.

Let $Z$ be an independent real standard Gaussian on site components and let $\mathcal A$ require $\max_e|\sqrt{2t}(SZ)_e|\le\rho$, with zero sources on all omitted edges. Take $t=\epsilon_0/r^2$, $r=\lfloor a_0\sqrt R\rfloor$ for fixed positive $\epsilon_0,a_0$ to be chosen. For every configuration of unit $W$,
$$
  \mathbb E_Z \mathbf1_{\mathcal A}
              e^{\sqrt{2t}(Z,PW)}
       = e^{t\|PW\|^2}
             \Pr\{Z+\sqrt{2t}PW\in\mathcal A\}
       \ \ge\ \tfrac12 e^{t\|PW\|^2}                                \tag{10}
$$
for large $R$. In the event on the right the source mean has magnitude at most $C t r^{3/2}=o(1)$ per edge, by (9) and the support of each row in a box. Each scalar source variance is at most $C t$. A Gaussian tail and a union bound over at most $12R^3$ components give failure at most $C R^3 e^{-c\rho^2 r^2/\epsilon_0}$. This proves (10) uniformly.

Use (7) on $\mathcal A$ with $a=\sqrt{2t}\,SZ$, and then remove the indicator from the upper bound. Equations (8)–(10) yield
$$
   \left\langle e^{t\|PW\|^2}\right\rangle_0
      \le 2\mathbb E_Z e^{\kappa t (Z,\mathcal N^+ Z)}
      \le 2\exp\left(\frac{\kappa t\operatorname{Tr}\mathcal N^+}
                          {1-2\kappa t\|\mathcal N^+\|}\right).
$$
Choose $\epsilon_0$ small and $\delta>0$ so that the last exponent is at most $(1-2\delta)tR^3$ for all sufficiently large $R$. Therefore
$$
        \Pr_0\{\|PW\|^2\ge(1-\delta)R^3\}
                                  \le 2 e^{-\delta\epsilon_0 R^3/r^2}.    \tag{11}
$$
The small source radius may depend strongly on the parameters. It enters only into the minimum size required in (10). It causes no deterioration of the sufficient threshold (3).

## 5. Return to the true slab and rotate one endpoint

Condition on all dynamical variables outside the patch, retaining its temporal links and the internal spatial links of its moving layers. To compare with the periodic reference one may first delete wrap interactions in the reference slab and integrate the auxiliary wrap links against product Haar. The number of lost terms, including magnetic terms, is $O_h(R^2)$. The number of interactions with exterior variables in the actual law is also $O_h(R^2)$. Each is bounded. Interior perturbations from the two fixed outer faces affect the adjacent electric terms by at most $(b_1+b_h)/R$ per spatial bond. Thus (11) costs at most an additional factor $\exp(C R^2)$ after normalization, uniformly in the conditioning. Choose $a_0$ sufficiently small after fixing $\delta,\epsilon_0$ so the resulting probability is exponentially small in $R^2$. As in [the one-seam proof](WILSON_SEAM_ISLANDS.md#4-arbitrary-exterior-and-an-even-test), dropping a boundary fraction $O(r/R)$ gives an interior box $D$ at distance at least $2r$ from the exterior with
$$
                    M=|D|^{-1}\sum_{x\in D} W_x,\qquad
                    \langle |M|^2\rangle\ge\delta/2 .
$$

The entries of $M M^t-|M|^2 I/4$ again give a test with variance bounded below or there is a fixed spread in $\langle M M^t\rangle$. In the second case take maximal and minimal unit eigenvectors $u,v$ as orthogonal unit quaternions. The quaternion $a=v\bar u$ is imaginary and unit. Left multiplication by $a$ takes $u$ to $v$ and $v$ to $-u$. Use $F=(u\cdot M)(v\cdot M)$ and let $X$ generate
$$
                        q_1(x)\longmapsto e^{s f_x a} q_1(x)
$$
with the cutoff of [§4 there](WILSON_SEAM_ISLANDS.md#4-arbitrary-exterior-and-an-even-test). This rotates $W_x$ on the left in the required plane. The extra action on its orthogonal complement does not change the two components in $F$. Only the first electric terms vary. On a touched edge the exterior link occurs as $e^{-s f_x a}U_0(e)e^{s f_y a}$. Its second derivative at zero has norm at most $(f_x-f_y)^2+4/R$. Thus $\langle X^2H\rangle\le C(r+r^3/R)$, and $\langle X F\rangle$ equals the eigenvalue spread. The same volume-preserving integration by parts gives $\mathrm{Var} F\ge c/r$. This argument is in the full representation with $q_1$ integrated. The obtained variance transfers unchanged to the formulation with the other temporal links fixed.

In both cases the test is even and invariant at all internal sites. Each temporal link in $D$ contributes at most $C/|D|^2$ in either form by multiplication isometry, with no spatial-link contributions. This proves (1). The conditional Haar cap argument of [the one-seam proof](WILSON_SEAM_ISLANDS.md#5-frequency-in-a-wilson-background) on the two outer faces gives (2). The choice of an interior test box is made after the outer fields have been frozen. It does not justify applying (2) to an unconditional Wilson correlation.
