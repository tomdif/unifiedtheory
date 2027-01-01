# Dependence of the limiting levels on real spatial lengths

26 December 2026 · Proof for review, conditional on the indicated limits · [Trace limit](WILSON_PERIODIC_TRACE_LIMIT.md) · [Dyadic separation](WILSON_RADIAL_CYLINDER.md) · [Bulk normalization](WILSON_UNIFORM_BULK_LIMIT.md)

## 1. Claim

Fix the scale parameter $u$. Assume (2) in the trace limit for all axes with its continuity and (only for the simplicity conclusions) the fixed dyadic separation. Use the nonnegative ordered entries $a_j(X)=a_j(u,X)$, $X\in(0,\infty)^3$, in the unit-cube normalization. All conclusions about ratios are independent of that choice of bulk subtraction.

1. The determinant
   $$
                      D(z,X)=\prod_{j\ge0}(1-za_j(X))                 \tag{1}
   $$
   extends locally in $X$ to a jointly holomorphic function on $\mathbb C\times U$ for a complex neighborhood $U$ of each real spatial box of lengths bounded above and away from zero. The same holds for the determinant formed with entries raised to any fixed power $s>0$. In particular **every isolated finite cluster of positive entries**, counted with multiplicity, has real analytic elementary symmetric functions locally in $X$.
2. The set $\mathcal E_u=\{X:a_0(X)=a_1(X)\}$ is closed relative to the orthant. Locally it is contained in the zero set of a nonzero real analytic function. It has Lebesgue measure zero. Away from $\mathcal E_u$ the vacuum exponent is real analytic. The gap in units of the refinement length is bounded below by a strictly positive constant on each compact subset of the complement, also on all approaching fine Wilson grids there.
3. On the cubic ray $X=(m,m,m)$ the exceptional sizes form a locally **finite** set. The same holds along any real analytic curve in the orthant on which simple tops are dense, in particular any ray of positive rational aspect ratios. At every such exceptional parameter the gap can close at most as a finite power of the distance to the parameter. The exceptional set on such a curve can be empty.

The density of the dyadic set alone would give none of the measure or finite-order conclusions. In (1) it is important to control the determinant at **all** complex $z$, including near the reciprocal of a possibly very small entry. A small-$z$ continuation of the logarithm is insufficient.

## 2. The continuation in the spatial lengths

Take $s>0$ and put $p_k(X)=\exp H_u(X,sk)$ for integers $k\ge1$. Each $p_k$ is the $k$th power sum of the list $a_j(X)^s$. On each compact real spatial rectangle and a slightly larger one it is bounded by $C^k$ for a fixed $C\ge1$, since $p_k\le p_1^k$. If one spatial length is made complex in a fixed sufficiently small ellipse and the others left real, the absolute value is bounded by the corresponding real trace with the real part of the length. This follows by using that length as the clock, with $sk$ now a spectator. The estimate therefore remains $C^k$, increasing $C$ once. As in [the trace proof §4](WILSON_PERIODIC_TRACE_LIMIT.md#4-analyticity-in-all-four-real-lengths), the Chebyshev coefficients in the three spatial variables after affine rescaling are bounded by $8C^k\rho^{-\max p_i}$ for multi-index $p$, for a common $\rho>1$. Hence the $p_k$ extend on a fixed product of smaller ellipses with bound $C_1^k$, independent of $k$ except for the exponential.

For $|z|<1/C_1$ form
$$
             \exp\left(-\sum_{k\ge1}\frac{p_k(X)}{k}z^k\right)
                            =\sum_{r\ge0}(-z)^r e_r(X).
$$
This construction is holomorphic jointly. On the product of spatial ellipses, Cauchy's estimate gives $|e_r|\le 2(2C_1)^r$. On the **real** rectangle the exponential is the product in (1) for entries raised to $s$, by absolute convergence. There
$$
                0\le e_r(X)\le\frac{p_1(X)^r}{r!}\le\frac{C^r}{r!}.
$$
Interpolate these two bounds as follows. On the same real rectangle the Chebyshev coefficients of $e_r$ are at most $8C^r/r!$. By moving a coefficient circle to a fixed ellipse contained in the complex domain they are also bounded by $16(2C_1)^r\rho_1^{-\max p_i}$ for some $\rho_1>1$. The geometric mean is a bound with $(r!)^{-1/2}$ and $\rho_1^{-\max p_i/2}$. Summing on a smaller product of ellipses of parameter $1<\rho_2<\rho_1^{1/6}$ gives
$$
                         |e_r(X)|\le C_2 C_3^r/\sqrt{r!}.             \tag{2}
$$
This proves normal convergence in $z$ on every bounded disk with a spatial neighborhood **independent of the disk**. The real product agrees everywhere by analytic continuation. The argument works uniformly for $u$ in compact intervals as far as the bounds and the choice of spatial neighborhoods are concerned. It asserts no holomorphy in $u$.

Fix an isolated cluster of positive entries at a real $X_0$. Enclose its reciprocal roots in a bounded union of small disks away from zero and all other roots. The determinant stays nonzero on their boundary for $X$ near $X_0$. For $s=1$ the integrals
$$
       \frac{1}{2\pi i}\int_{\partial\mathcal D}
                     z^{-k}\frac{\partial_z D(z,X)}{D(z,X)}\,dz
$$
give the cluster count for $k=0$ and the power sums of the cluster entries for $k\ge1$. They are holomorphic in $X$. The count is constant, and Newton's identities give the assertion about elementary symmetric functions. At real lengths this picks exactly the intended cluster by continuity of the ordered list, or by separating the reciprocal roots by the contour. This argument allows eigenvalues inside the cluster to be persistently multiple.

## 3. Top collisions even in the presence of persistent degeneracies

At a simple top use the contour argument with one root. Otherwise choose the cluster at $X_0$ to be the $N\ge2$ top entries tied there. On a small connected real neighborhood $U_0$ they remain isolated from all lower entries and bounded away from zero. Denote them by $x_1\ge\ldots\ge x_N$. Let $r$ be the largest number of distinct values in this cluster anywhere on $U_0$. For the curve assertion take $U_0$ to be a parameter interval and use this maximum on the curve. Then $r\ge2$ by density of points with simple tops. Define
$$
 B_r=\sum_{\substack{I\subset\{1,\ldots,N\}\\ |I|=r}}
               \prod_{\substack{i,j\in I\\i<j}} (x_i-x_j)^2 .          \tag{3}
$$
This symmetric polynomial is analytic by §2 and is nonzero somewhere. It would be wrong to use the full discriminant if, for instance, two excited entries coincide identically.

Where $B_r>0$, enclose each of the $r$ distinct entries separately. Their multiplicities as clusters remain locally constant, and a split of any one of them would contradict maximality of $r$. Thus the top multiplicity is locally constant there and by the same density must be one. Density in the orthant follows from [the fixed-size estimate](WILSON_RADIAL_CYLINDER.md#1-result-and-improvement-in-the-count) at dyadic triples. On rational rays one can multiply the direction by a single positive scalar to make all coordinates integral and then use dyadic parameters.

At any point with $B_r>0$ every nonzero summand uses the top and one entry equal to the second. Thus after shrinking the neighborhood to have compact closure within the region of separation,
$$
       0\le B_r\le C(x_1-x_2)^2,\qquad
       E_1=\log(x_1/x_2)\ge c\sqrt{B_r}.                             \tag{4}
$$
The inequality extends to zeros of $B_r$. The analytic zero set has measure zero. For example, on a product box expand in the last variable about an interior value. At least one coefficient is nonzero as an analytic function, or the function vanishes on an open set and hence throughout the connected neighborhood. Outside the null set of that coefficient by induction, the one-variable section has discrete zeros. Apply Fubini and a countable cover. Closedness of the exceptional set follows from continuity. Compact uniform separation follows by using the ratio $a_1/a_0$, including when it is zero, and [the sequential spectral convergence (3)](WILSON_PERIODIC_TRACE_LIMIT.md#1-consequences-of-the-balanced-limit). For a one-variable parameter the zeros of (3) are isolated and of finite even order $2l$; (4) gives $E_1\ge c'|m-m_0|^l$ locally at a collision. Covering a compact parameter interval proves the finiteness assertion.

## 4. A rank alternative requiring just one ultraviolet test

This part uses no dyadic separations. Let $R(X)$ be the number (possibly infinite) of strictly positive entries of the limiting list. Then

* either $R(X)=\infty$ at **every** spatial shape,
* or there is a common finite upper bound on $R(X)$ everywhere and on the ratios
  $$
      \frac{\exp(2H_u(X,t))}{\exp H_u(X,2t)}
               =\frac{(\sum a_j^t)^2}{\sum a_j^{2t}}\quad(X,t>0).      \tag{5}
  $$

Indeed $\lim_{t\downarrow0}\exp H_u(X,t)=R(X)$, by taking finite subsums for the lower bound and ordinary convergence in the finite case. If $R(X_*)$ is finite, the monotonicity of $H_u(X,t)/(V_X t)$ in each spatial side gives
$$
     R(Y)\le R(X_*)^{V_Y/V_{X_*}}
              \qquad (Y_i\ge X_{*,i}),\qquad V_Y=Y_1Y_2Y_3 .
$$
On the open box $X_{*,i}<Y_i<2X_{*,i}$ this implies a common integer bound $N=R(X_*)^8$. The analytic coefficient $e_{N+1}$ from §2 vanishes there. It therefore vanishes everywhere on the connected orthant. All entries are nonnegative, so $R(X)\le N$ everywhere. Cauchy–Schwarz gives (5) bounded by $N$. In particular divergence of the logarithm of (5) along **any one sequence of boxes** forces infinitely many finite levels in **every** box, even at a possible top collision. This uses the axis interchange; analyticity of each individual coefficient alone would permit rank loss at exceptional shapes.

Another sufficient test is unboundedness of $H_u(m\mathbf1)$ as $m\downarrow0$. Indeed under the finite rank alternative, for $0<m\le1$ and any other three lengths one has
$$
             H_u(X,m)\le\log N+m H_u(X,1)
$$
by bounding each entry by its sum at time one. Apply this successively on the four axes and use $H_u(\mathbf1)=0$.

Neither infinite rank nor the finite-order lower bounds at isolated sizes control $E_1$ for unbounded spatial lengths. These conclusions concern the limiting periodic traces and do not supply a representation by local continuum gauge observables.

