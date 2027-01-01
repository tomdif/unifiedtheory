# Transporting the flat velocity estimate to an arbitrary Wilson field

27 December 2026 · Proof for review · [Flat factorization](WILSON_MATRIX_ENERGY_LIFT.md) · [Posterior velocity](WILSON_POSTERIOR_CONTINUITY.md) · [Gradient scaling](WILSON_GRADIENT_SCALING.md)

## 1. Conventions

Take $F$ empty in the [actual stack](WILSON_PINNED_ENERGY.md#1-model-and-conclusion). Use the simultaneous tree section, finest links $U^0$, final $V$, arbitrary rectangle and $N=2^J$. Include **all** finest links, even the tree links. In frames of the paths $U_e\exp(t a_e)$ a tangent transforms in the adjoint at the terminal vertex under $U_e\mapsto R_s U_e R_t^{-1}$. A fine vertex is assigned to its final cell by floor in the cover. For the purposes of the following estimates a link vector is assigned to the cell of its terminal vertex. This changes distances by at most two compared to using the initial vertices.

Use the local quantity
$$
    r_x=\sum_{f\ {\rm final\ at}\ x}|1-V_f|
               +\sum_{e\ {\rm finest\ in}\ x}|U^0_e-\bar U_e(V)|,
    \qquad
    w_x=P\sum_{z} e^{-d(x,z)/P}\, r_z.                              \tag{1}
$$
Here $\bar U_e$ denotes the canonical lift. As usual $P$ is polynomial in $N$, uniform in periods and data, and can be enlarged in $w$ each time. A convolution by another polynomial exponential envelope, or multiplication by a polynomial, is absorbed by increasing $P$. This follows by shell summation with a reduced exponential rate. Both $r,w$ are deterministically bounded by polynomials.

Let $A(V)$ be the stationary derivative of [the comparison center](WILSON_PROTECTED_STACK.md#2-coercivity-and-a-smooth-center) from $V$ to the finest level, including zero tree rows. Its value at flat identity is the filtered-lift paper's **unfiltered** tree matrix $A$. Define
$$
     (G_U\phi)_e=\phi(t_e)-\operatorname{Ad}_{(U^0_e)^{-1}}\phi(s_e).
$$
This is an infinitesimal fine gauge transformation. For the full finest gradient $h$ of any smooth gauge-invariant function of $U^0$,
$$
                               G_U^*h=0                              \tag{2}
$$
even on the section. Retaining the derivatives of the original function on tree links in $h$ is important.

## 2. Substituting parallel transports

For any real scalar convolution $K$ of [the flat analysis](WILSON_MATRIX_ENERGY_LIFT.md), including convolutions between different row types, write $K[V]$ for its following substitution. Work on the cover. Each scalar entry from a column to a row is multiplied by the adjoint of the ordered path product from the cell of the row to the cell of the column. Use a fixed coordinate order and shortest coordinate segments between those particular **cover** locations. This transports the column vector to the row. Periodize afterwards, retaining winding paths. For $D$ in the factorization, put the row for the difference in direction $i$ of a $j$ component based at $x$ at $x+\hat j$. Thus
$$
        (D[V]a)_{x,i,j}=
             \operatorname{Ad}_{V_{x+\hat j,i}}a_{x+\hat i,j}-a_{x,j}.
$$
For $C$ use the base cell of its row. Write $D_V=D[V]$. In particular $\|D_V\|^2\le16$ by unitarity of each parallel shift.

All substitutions retain polynomial exponential entry envelopes. For the finite products below the differences
$$
             K[V]^*-(K^*)[V],\qquad
             K[V]H[V]-(KH)[V]                                      \tag{3}
$$
have entries bounded in norm by $e^{-d(x,y)/P}w_x$ at row $x$ and column $y$. In (3) only the face part of (1) is needed. Indeed for given cover endpoints and an intermediate point the difference is between two paths with the same endpoints. With total length at most $l$ these differ by at most $C(1+l)^2$ elementary face moves and backtracking, all within distance $C(1+l)$ of the initial cell. This follows by putting the concatenated loop in coordinate order through successive interchanges. A single move costs at most twice the corresponding face chord in adjoint operator norm. Use part of the kernel exponential in $l$ to pay for the polynomial count and to insert the face-location exponential of (1). Another part pays for the row-to-column distance. Sum the remaining exponential over all intermediate positions and the column images, including on short periods. The adjoint calculation uses the reverse path in place of a two-part path. This proves (3). The same bound using $w_y$ follows by reducing the rate. These estimates are stable under multiplication by another exponentially bounded local kernel.

In particular if $\mathcal L=L[V]$ for the localized flat representative, (1) of [the positive matrix proof](WILSON_MATRIX_ENERGY_LIFT.md#1-why-a-positive-factor-is-needed) implies
$$
     N^{-2}\|\mathcal L a\|^2
      \le \|a\|^2-\tfrac1{2000}\|D_V a\|^2+\sum_v w_{x(v)}|a_v|^2.   \tag{4}
$$
Indeed substitute all terms in the identity and compare products by (3). Bound quadratic costs by $2|a_v||a_{v'}|\le|a_v|^2+|a_{v'}|^2$ and the two weighted row bounds. The term $\|C[V]a\|^2$ can be dropped. There is no smallness assumption on the face prices.

## 3. The actual stationary derivative

For the matrix $T$ from [the filtered representative](WILSON_FILTERED_LIFT.md#1-problem-and-result) one has
$$
          A(V)+G_U T[V]=\mathcal L+E,\qquad
             |E_{ev}|\le e^{-d(e,v)/P} w_{x(e)}.                   \tag{5}
$$
First $G_U-G[V]$ has this kind of bound. Indeed on an internal fine edge the lift is the identity and on a crossing edge it is the single crossing coarse link. Its discrepancy is controlled by the second part of (1). Thus it suffices, by (3), to compare $A(V)$ to $A[V]$ for the unfiltered flat kernel $A$.

Here is a proof keeping all winding effects. Repeat the data on a rectangular torus with all periods multiplied by an integer $m$. The unique comparison center repeats exactly. This follows from translation by the smaller periods and uniqueness of the local stationary solution in the small chart of the lift, whose equations also repeat. Differentiating in a repeated perturbation says that an entry of $A(V)$ on the original torus equals the sum of the entries on the larger torus from the repeated column copies to a single specified row copy. The local stencil and its derivatives commute with repetition, using the following convention for the data cutoffs.

**Cutoff convention.** In [the smooth comparison](WILSON_PROTECTED_STACK.md#1-data-and-comparison) take products over the cover stencil with multiplicity when cells coincide periodically. This agrees with the ordinary products on large tori. It is a permissible choice on short tori since all threshold implications there and all derivative bounds are unchanged by bounded multiplicity. With this convention the preceding repetition assertion applies even on short periods.

Fix the lifted row cell $x$, choose an expanding box about it injective in the larger torus, and choose cell rotations $R_z$ in this box to be the ordered path products from $x$ to $z$ in the definition of $A[V]$. Thus $R_x=1$. Extend these rotations arbitrarily outside, and at lower levels use the rotation of the whole final cell. This gauge preserves all tree constraints. Inside the box, the resulting $V'$ has
$$
            |1-V'_{z,i}|\le C(1+d_0(x,z))^2
                     \sum_{f:\ d_0(x,f)\le C(1+d_0(x,z))}|1-V_f|
$$
where $d_0$ is distance in the cover and both endpoints are in the box. Use the ordered path discrepancy as in §2. Outside, use the bound two.

For a fixed column copy inside the box, section gauge covariance gives $A(V')_{ev}=A(V)_{ev}\operatorname{Ad}_{R_{x(v)}}^{-1}$ on the larger torus, using those fixed rotations on both tangent frames. Compare $A(V')$ with the flat derivative by moving all final links along shortest arcs to identity, using [the second data derivative estimate](WILSON_PROTECTED_STACK.md#2-coercivity-and-a-smooth-center). In moving tangent frames the estimate also holds for derivatives of the matrix entries, since any frame derivative requires coincident indices. The difference for the chosen entry is at most
$$
                  P\sum_{z,i} e^{-\operatorname{diam}(x,x(v),z)/P}
                                               |1-V'_{z,i}|.
$$
Here distances are on the larger torus. Take the box radius at most a fixed small fraction of its shortest period. As before, summation within the box gives $e^{-d(x,x(v))/P}w_x$ with an enlarged polynomial and distances to the **individual** column copy in the cover. Terms outside the box vanish exponentially with its radius, after retaining a separate exponential for the column distance.

At identity the derivative on the large torus is the periodization of the flat convolution. For each fixed column image its entry converges to the corresponding cover entry. Sum the foregoing comparisons over column images and let $m\to\infty$. The terms with far columns have uniformly summable exponential tails since both actual and flat derivatives have the [exponential kernel estimate](WILSON_PROTECTED_STACK.md#2-coercivity-and-a-smooth-center). This proves the desired comparison with the periodized transport and hence (5). The rotations are chosen anew for each row, and no differentiation of that choice is involved.

## 4. Acting on gradients

Let $H_V=I+D_V^*D_V/2000$. For arbitrary $h$ on fine links put $u=\mathcal L^*h$, $a=H_V u$. By Cauchy and (4),
$$
 \begin{split}
 2\langle u,H_V u\rangle
    &\le N^2\|h\|^2+N^{-2}\|\mathcal L a\|^2\\
    &\le N^2\|h\|^2+\langle u,H_V u\rangle+
                                            \sum_v w_{x(v)} |a_v|^2 .
 \end{split}
$$
Use $(I+Z)^2(I-Z)\preceq I+Z$ at $Z=D_V^*D_V/2000$. By the deterministic exponential bounds on $H_V,\mathcal L$, the last weighted term is at most $\sum_e w_{x(e)}|h_e|^2$ with enlarged polynomial, by weighted Cauchy and shell summation. Replacing $\mathcal L$ by $\mathcal L+E$ in $u$ costs the same type of error by (5), also in the cross term, using the deterministic polynomial bound on $w$. If $G_U^*h=0$, (5) therefore gives
$$
       \boxed{\displaystyle
          \langle A(V)^*h,H_V A(V)^*h\rangle
           \le N^2\|h\|^2+\sum_e w_{x(e)} |h_e|^2.}                 \tag{6}
$$
This is deterministic and uses the original pure-gauge null directions at the realized field. In particular the fine links need not agree with the classical center. The next step incorporates the change in the posterior distribution and the probabilities of large local errors.
