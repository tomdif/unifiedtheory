# Routing a matrix potential on three-dimensional slices

27 December 2026 · Proof for review · [Green comparison](WILSON_FOUR_DIMENSIONAL_GREEN.md) · [Probabilistic application](WILSON_SIGNED_BOX_PROBABILITY.md)

## 1. An identity for every connection

Let $B$ be a rectangular set of sites in three dimensions with side lengths in $[L,2L]$, $L\ge1$ an integer, and use the nearest-neighbor bonds within $B$ only. An orthogonal matrix $R_{xy}$ on a fixed real space of dimension $d$ brings a field at $y$ back to $x$, and $R_{yx}=R_{xy}^{\mathsf T}$. For an arbitrary list of real symmetric matrices $V_x$ on the sites there are linear functions $A_{xy}$ of this list on positive bonds, and $B_x'$ of the list on sites, all symmetric, such that for **every** test vector field $f$
$$
 \sum_{x\in B} f_x^{\mathsf T} V_x f_x
   =\sum_{xy}\left(f_x^{\mathsf T} A_{xy} f_x
                 -(R_{xy} f_y)^{\mathsf T} A_{xy} R_{xy} f_y\right)
                +L^{-1}\sum_{x\in B} f_x^{\mathsf T} B_x' f_x .       \tag{1}
$$
For either output, with $x$ the base of a positive bond or the output site, the linear map from $V_z$ to that output has Hilbert–Schmidt space operator norm at most
$$
                           C(1+|x-z|)^{-2}.                          \tag{2}
$$
Distances in this proof are inside the lifted rectangular box. The constant is uniform in the orthogonal connection. No comparison of the connection with a flat one is required.

## 2. Construction

At a source $z$ choose a uniform destination $y$ in $B$. If $y\ne z$, let $m=|y-z|_\infty$. Join the rounded positions
$$
                   z+\operatorname{round}\big(j(y-z)/m\big),
                               \qquad 0\le j\le m ,
$$
in order by changing coordinates successively in a fixed order. Use a translation-invariant rounding convention, for instance $\lfloor t+1/2\rfloor$. The paths are coordinatewise monotone and stay inside $B$. Consecutive rounded positions differ by at most one in each coordinate. Every traversed edge stays within a fixed distance of the Euclidean segment. If $y=z$ use the zero-length path.

Carry $V_z$ from site to site by orthogonal conjugation, starting with the original value. At a step $x\to x'$ the carried matrix becomes $R_{xx'}^{\mathsf T} V R_{xx'}$ at $x'$. Add $V$ to the bond coefficient if traversing a positive bond, and add the negative of the transported matrix at $x'$ if traversing in reverse. Add $L$ times the final matrix to the destination output. Telescope the resulting differences of the quadratic readings along the path. Average over $y$ and add all sources. This proves (1).

Each destination matrix from a fixed source uses coefficient norm at most $L/|B|\le L^{-2}$. For an edge based at $x$ at distance $s=|x-z|\ge10$ from $z$, every nonempty segment contributing to that edge has direction in a cap of angular radius $C/s$ about $(x-z)/s$, because it passes at bounded distance from $x$. Thus the possible destinations lie in a cylinder of length $C L$ and radius $C L/s$ with axis in that direction. Cover each lattice point by its unit cube. Since $s\le C L$, the enlarged cylinder has volume at most $C L^3/s^2$. Each monotone path uses the edge at most once. Division by $|B|\ge L^3$ and the norm-one isometry of conjugation give (2). Use probability at most one when $s<10$.

## 3. Reducing to a nonnegative potential

Define
$$
       Q_x=|B_x'|_{\rm HS}^2+\sum_{\text{bonds incident to }x}
                                            |A_{\text{bond}}|_{\rm HS}^2 .
$$
Then for $0<\delta\le1$,
$$
  \left|\sum_x f_x^{\mathsf T}V_x f_x\right|
       \le \delta(\mathcal D_R(f)+L^{-2}\|f\|^2)
                                  + C\delta^{-1}\sum_x Q_x |f_x|^2,  \tag{3}
$$
where $\mathcal D_R$ is the sum of squared transported differences on the internal bonds. Indeed each difference of quadratic forms in (1) is the bilinear product of the difference and sum of the two transported vectors against $A$. Use Young's inequality on each term and on the residual. The constant in (2) also bounds the maps contributing to $Q_x$ from incident bonds based at neighboring sites, after a numerical enlargement.

## 4. The weighted operator estimate

Write $V_z=\sum_{i=1}^{d_0} M_{zi}\eta_{zi}$ where the sum denotes any list of fixed bounded length and the matrices have bounded Hilbert–Schmidt norms. Write $\mathcal K\eta$ for the list of outputs used in $Q$, repeating the incident bond entries where needed. Thus $Q_x=|(\mathcal K\eta)_x|^2$. Constants can now depend on the fixed dimensions and coefficient bounds. For any nonnegative weight $g_x\le C_0(1+|x-a|)^{-2}$ with any fixed lattice point $a$ and $D_g$ diagonal multiplication on the output groups,
$$
  \boxed{\displaystyle
        \|\mathcal K^*D_g\mathcal K\|_{\rm op}\le C,\qquad
        \operatorname{Tr}(\mathcal K^*D_g\mathcal K)
                                           \le C\sum_x g_x .}        \tag{4}
$$
The trace bound follows by the uniform squared row sums of (2) in three dimensions. For the first it suffices by (2) to bound on scalar $\ell^2(\mathbb Z^3)$ the nonnegative kernel
$$
                (1+|x-a|)^{-1}(1+|x-z|)^{-2} .
$$
Use Schur weights $(1+|x-a|)^{-3/2}$ for rows and the same function for columns. Indeed for $1<s<3$,
$$
       \sum_z (1+|x-z|)^{-2}(1+|z-a|)^{-s}
                        \le C_s(1+|x-a|)^{1-s}.
$$
For distance $r=|x-a|\ge2$, sum first within $r/2$ of either center using one bounded factor and the shell sum for the other. In the rest up to $2r$ use $C r^{-2-s}$ per site, and farther out sum the dyadic ranges with powers $1-s<0$. At bounded distance use direct summability. The row estimate uses $s=3/2$ and the column estimate $s=5/2$. This proves (4) without any kernel regularity assumption on the connection.
