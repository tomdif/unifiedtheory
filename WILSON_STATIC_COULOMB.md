# Matching bounds for the static Coulomb energy in the actual Wilson law

25 December 2026 AST · Proof for review · [Static transfer setup in the companion project](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/rectangular/flux_gap/static.md#2-the-two-transfers) · [Spin moments on one tick](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor) · [Growing rectangles](WILSON_PERIMETER_HEAT.md)

## 1. Result and normalizations

Use ordinary isotropic four-dimensional $SU(2)$ Wilson theory, unit quaternions with probability Haar and weight $\exp(b\sum_f \operatorname{Re}U_f)$. There is no twist. Let $D_j$ have highest weight $j=1,2,\ldots$, dimension $d_j=j+1$, character $\chi_j$ and positive Casimir $c_j=j(j+2)$ in the orthonormal imaginary quaternion axes. Use the norm squared $\operatorname{Tr}(A^*A)/d_j$ on matrices. In three transverse dimensions let
$$
 G(z)=\int_{[-\pi,\pi]^3}
           \frac{\cos(k\cdot z)}{4\sum_{a=1}^3\sin^2(k_a/2)}
                                  \frac{d^3 k}{(2\pi)^3},\qquad
          D(z)=G(0)-G(z),\qquad D(\infty)=G(0).                     \tag{1}
$$
In particular $D(e_1)=1/6$. Define $V_j(x,y)$ as minus the log of the ratio of the top transfer eigenvalue with the charge at $x$ and conjugate charge at $y$ to the vacuum eigenvalue, with no subtraction of self energy. A tick has lattice length one.

For $b\to\infty$ with all spatial periods going to infinity and fixed $z=y-x\ne0$,
$$
       \boxed{\displaystyle b V_j(x,y)\longrightarrow c_j D(z).}  \tag{2}
$$
The lower limit is at least $c_j G(0)$ if the torus separation tends to infinity. The [path construction in the next note](WILSON_PERIMETER_HEAT.md) gives the matching upper limit also for growing axial separations through order $b$ with the box margins there.

There is a Wilson loop version on **finite** periods, without taking time to infinity first. Join $x$ to $y$ by any fixed path in a bounded box, take two copies at times $0,n$ and close with the straight temporal lines. Write $U_{\mathcal C}$ for the holonomy. For $1\le n<p$ with time period $p$ and $n/b\to t\in[0,\infty)$,
$$
      \boxed{\displaystyle
           \mathbb E\,\chi_j(U_{\mathcal C})/d_j
                       \longrightarrow \exp(-c_j D(z)t).}         \tag{3}
$$
This holds also in the stationary vacuum. In particular at separation one the fundamental and adjoint limits are $e^{-t/2}$ and $e^{-4t/3}$. The law of the group element converges to the central heat kernel with these Fourier multipliers for all $j$. At time zero this means the point mass at identity. The arguments do not bound the gap above the vacuum in the space **without** external charges.

## 2. A conditional spin estimate with the sharp constant

Condition on the two spatial fields $X,Y$ adjoining a tick. Its temporal links $q_i$ have conditional density proportional to
$$
      \exp\left(b\sum_{l=ik}\operatorname{Re}
                         (q_i Y_l q_k^{-1}X_l^{-1})\right).
$$
Different ticks are conditionally independent given all spatial fields. Write $M(X,Y)$ for the conditional mean of the unitary action $\mathcal D(q) A=D_j(q_x) A D_j(q_y)^{-1}$.

Let $S$ be a fixed set of spatial vertices containing the two sources, with all edges touching it embedded as in the cubic grid. It can be the disjoint union of two fixed cubes about the respective sources when their distance diverges. Write $L$ for the Dirichlet graph Laplacian on $S$ (diagonal six), $K=L^{-1}$, and
$$
               d_S=K_{xx}+K_{yy}-2K_{xy}.
$$
Suppose in a gauge of $X$ the chords $|1-X_l|$ of the edges touching $S$ are at most $\varepsilon$, and that on the same edges $\mathbb E_{q\mid X,Y}|1-q_iY_lq_k^{-1}X_l^{-1}|\le\varepsilon$. We claim
$$
       \|M(X,Y)\|_{\rm op}\le
       \left(1+\frac{c_j d_S}{b(1+C_S\varepsilon)}\right)^{-1/2}. \tag{4}
$$
Changing gauge on $X$ multiplies the action on the left by a unitary, so the norm condition is intrinsic.

Use the score for simultaneous left variations $q_i\mapsto e^{s h_i}q_i$ with imaginary $h_i$ on $S$, zero off it. Its second moment is the expected negative second derivative of log density, by Haar integration by parts. If $X_l=1$, the negative second derivative per edge divided by $b$ is
$$
           -\left.\frac{d^2}{ds^2}\right|_0
              \operatorname{Re}(e^{s h_i} Q e^{-s h_k})
   = |h_i-h_k|^2\operatorname{Re}Q
                     -2\operatorname{Re}\big([h_i\times h_k]Q\big)
                     \quad(Q=q_iY_l q_k^{-1}) .
$$
In this formula the cross is the usual imaginary quaternion cross product. The mixed-color term requires care. For variations in a **single** color axis $h_i=f_i u$, it vanishes and the quadratic score bound is $b(1+C_S\varepsilon) f^* L f$. In general the three axes cannot be summed by treating their scores as orthogonal. We handle this below.

By the two assumptions on the links, in that gauge the conditional expectation of $|1-Q|$ is at most $2\varepsilon$. Restoring $X_l^{-1}$ in the derivative changes it by at most $C\varepsilon (|h_i|^2+|h_k|^2)$. The full score covariance is therefore bounded as a real matrix by
$$
                 b(1+C_S\varepsilon)(L\otimes I_3).
$$
Here $\sum |h_i|^2\le\|K\|_{\rm op}\sum_{ik}|h_i-h_k|^2$. No symmetry of the conditional law between colors has been assumed.

For any unit $A$, take $F=\mathcal D(q) A$. Pair $F-\mathbb E F$ with the scores. Integration by parts gives the negatives of the derivatives on $M A$ by the two endpoint Lie algebra actions $T_{x,a},T_{y,a}$, zero at all other vertices. To see the matrix inequality directly, if the vector of scores $\sigma$ has $\mathbb E\,\sigma\sigma^\top\preceq B_0$ with $B_0>0$, then the real functions forming $B_0^{-1/2}\sigma$ have Gram matrix bounded by identity. Bessel's inequality applies componentwise, also on a complex target. Consequently
$$
 \begin{split}
   1-\|M A\|^2
   &\ge \frac{1}{b(1+C_S\varepsilon)}
           \sum_{u,v\in\{x,y\}} K_{uv}
             \sum_{a=1}^3 \operatorname{Re}
                     \langle T_{u,a} M A,T_{v,a} M A\rangle\\
   &\ge \frac{c_j d_S}{b(1+C_S\varepsilon)}\|M A\|^2.
 \end{split}
$$
Each of the two sums of three squared norms is $c_j\|M A\|^2$, and $K_{xy}\ge0$ by the killed-walk expansion. Cauchy gives the second line. This proves (4).

For fixed $z$, use increasing cubes with both points in the interior. Then $d_S\to 2D(z)$. Indeed the entries of $K$ are the series of killed nearest-neighbor walk kernels with factor $1/6$. By monotone convergence the series on increasing cubes gives (1), as can also be seen by inserting an Abel parameter in the Fourier series and using integrability in three dimensions. For diverging separation use two disjoint cubes, then take their radii to infinity, obtaining $2G(0)$.

## 3. A one-tick comparison and an eigenvector estimate

For fixed $S$, take $\varepsilon=b^{-1/4}$ in (4). Under the ordinary periodic law the failure probability tends to zero, uniformly in the time period and all large enough spatial periods. Indeed the [one-cut Gaussian estimate (4)](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor) gives $\mathbb E|1-U_f|^2\le 4/b$ on each plaquette. The second condition follows by conditional Jensen. In any fixed cube the first follows by going to coordinate tree gauge. Each remaining edge is a bounded product of transported elementary faces. This applies to each component separately when their separation grows. It also holds in the stationary vacuum by the infinite-time limit.

To obtain an assertion about a top charged eigenvalue we need a version under an eigenvector tilt. Write $U$ for the positive unprojected transfer (one crossing Gaussian with spatial half weights on both sides) and $P$ for the site gauge projection. Put $T=P U$ and $\lambda=\|T\|=\|U\|$, the latter equality by strict kernel positivity and invariance of the top state. All operators here are on finite spatial tori. For charged states use matrix fields $\Phi$ satisfying $\Phi(gX)=\mathcal D(g)\Phi(X)$. On them $U$ acts entrywise, or equivalently by $T(X,Y)M(X,Y)$, as is seen by averaging the integration field over its vertex gauges. Denote the resulting transfer by $S_j$. The same kernel on all matrix fields gives its extension by zero on the orthogonal complement of the equivariant fields. Indeed the combined Haar projection commutes with the entrywise $U$. This gives positivity and $0\preceq S_j\preceq \lambda I$.

For any unit charged eigenfunction with eigenvalue $\lambda r$ put $a(X)=\|\Phi(X)\|$. Then $a$ is invariant, $\|a\|_{L^2}=1$ and $Ta\ge\lambda r a$ pointwise. We use the positive measure
$$
       d\nu(X,Y)=\lambda^{-1} a(X)T(X,Y)a(Y)\,dX\,dY
$$
of mass between $r$ and one. The assertion we need is that the bad event of (4) has $\nu$-mass $o(1)$ uniformly for $r\ge1/2$.

First, a single temporal crossing satisfies
$$
        \int \mathbb E_{q\mid X,Y} e^{\theta b |1-U_f|^2}\, d\nu
                               \le (1-2\theta)^{-2},
                        \qquad 0<\theta<1/2 .                     \tag{5}
$$
In temporal gauge on the tick the inserted kernel simply changes one crossing Gaussian from precision $b$ to $(1-2\theta)b$. The Fourier density on four real coordinates is bounded by $(1-2\theta)^{-2}$ times the original density. Restrict the kernel to unit spheres, take the product with the other positive definite factors and sandwich by the static weights. This proves the bound by positive operator comparison, since $a$ is invariant.

For a specified spatial face use $J(X)=\theta b |1-U_f(X)|^2$. We claim
$$
                     \|e^{J/2} T e^{J/2}\|\le (1-2\theta)^{-2}\lambda .
                                                                    \tag{6}
$$
In the period-$m$ trace the ratio to the ordinary trace is the expectation of $\exp(\sum_{i=1}^m J(X_i))$. Cut along a **spatial axis of this face**. All $m$ translated faces are distinct slots crossing the same tick on this cut. In the [joint moment generating bound](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor) integrate the linear tests against independent real four-dimensional normals with coordinate variance $2\theta b$. This gives at most $(1-2\theta)^{-2m}$. Take $m$th roots and $m\to\infty$, proving (6).

By symmetry and positivity, (6) bounds the $\nu$ integral of $\exp((J(X)+J(Y))/2)$ by the same constant. Thus both spatial and crossing face chords have uniformly bounded scaled second moments in this measure, including the conditional averaging in (5). This proves the asserted bad-event estimate. In fact (5)–(6) do not need $r\ge1/2$ as estimates on $\nu$. The lower bound on $r$ also gives the corresponding estimate on $a^2\,dX$ since the marginal is at least $r a^2\,dX$.

For a top eigenfunction, $r\le\int\|M\|_{\rm op}\,d\nu$. Apply (4) off the bad event and one on it. Thus
$$
              r\le1-\frac{c_j d_S}{2b}+o_S(1/b).
$$
Here one can use directly $r\le m_b\nu(1)+(1-m_b)\nu(\mathrm{bad})$ with $m_b$ the right side of (4). Taking the limit for fixed $S$ and then increasing $S$ proves the lower limit of (2), including the diverging separation variant.

## 4. The finite-time upper estimate

For an equivariant matrix reading $A(X)$ write
$$
 w_l(A)=\mathbb E\,\langle A(X_0),
                      \mathcal D(q_0\cdots q_{l-1}) A(X_l)\rangle ,
       \qquad w_0(A)=\mathbb E\|A\|^2 .
$$
The products of the $q$ fields are pointwise in the vertices. Use $0\le l\le p$ on a period-$p$ ring, with $p\ge2$. For an actual path reading $D_j(U_{\rm path})$, $w_l$ gives the normalized character expectation of the closed loop. All $w_l$ are real and nonnegative as shown in §5. For any such $A$ bounded in norm by one, conditioning every tick gives, if $l/b\to t<\infty$,
$$
           w_l(A)\ \le\ e^{-c_j D(z)t} w_0(A)+o(1).                \tag{7}
$$
This applies to $b$-dependent $A$ and with $D(\infty)$ at diverging separation. Indeed the norm of the conditional product is at most $m_b^{l-N}$ where $N$ counts bad ticks in §3. The difference from $m_b^l$ is at most $(1-m_b)N$. Its expectation is $o_S(1)$ as $\mathbb E N=l\,o_S(1)$. Apply Cauchy to the product of endpoint norms in the remaining term. Finally let $S$ increase. The argument needs no independence or concentration for $N$.

## 5. Paths approximating the optimal current

Let $A$ be a finite positive average of the matrices $D_j(U_{\rm path})$. Write $B_A$ for multiplication by $A$ from the invariant scalar Hilbert space into the charged space. Then
$$
       w_l(A)=\frac{\operatorname{Tr} B_A^* S_j^l B_A T^{p-l}}
                              {\operatorname{Tr} T^p}
                    =\int s^l\,d\mu_A(s),\qquad 0\le l\le p .      \tag{8}
$$
For $l=p$ use the invariant scalar space for $T^0$. In this trace the closing field is integrated with a gauge at the cut. With no outside tick, the ordinary loop with both endpoints at one slice uses ordinary equality of the slice fields. These agree because $B_A^* S_j^p B_A$ is already invariant in both scalar arguments by equivariance. In eigenbases the measure puts weights $|\langle u_k,B_A v_m\rangle|^2\lambda_m^p/\operatorname{Tr}T^p$ at $s=\sigma_k/\lambda_m$, with $\sigma_k$ charged and $\lambda_m$ scalar eigenvalues. The scalar eigenvalues on the invariant space are strictly positive by the positive Fourier coefficients of the crossing convolution and the invertible half weights. In the stationary law keep only the vacuum input. In particular,
$$
       w_l(A)\ge w_0(A)\big(w_1(A)/w_0(A)\big)^l,\qquad
       e^{-V_j}\ge w_1(A)/w_0(A)\quad\text{in the vacuum}.          \tag{9}
$$
On a ring $s$ is allowed to exceed one.

In temporal gauge on one tick, $2(w_0(A)-w_1(A))=\mathbb E\|A(X)-A(Y)\|^2$. Apply the [coherent Gaussian inequality (4)](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives) in the ambient coordinates, using the polynomial extension
$$
         U_l \longmapsto ((3-|U_l|^2)/2)\,U_l                     \tag{10}
$$
in each path, with conjugation for inverses and the symmetric $j$th tensor power for $D_j$. This extension agrees on unit spheres and kills the radial derivative there. For a fixed set of paths with signed mean edge current $i_l$ we obtain
$$
              2b(w_0(A)-w_1(A))\le c_j\sum_l i_l^2+o(1),
                \qquad w_0(A)=1+o(1).                            \tag{11}
$$
Indeed one can gauge the finite patch so all its links tend to identity in mean square by §3. The squared ambient derivative norms are gauge invariant. At identity the first derivative at $l$ in direction $a$ is $i_l\,dD_j(u_a)$ for its three tangent coordinates, and zero for the radial coordinate. The higher derivatives in this fixed polynomial are bounded and carry at least one extra inverse power of $b$. The average and the matrix of any one fixed path differ by $o(1)$ in mean-square norm.

The infimum of $\sum i_l^2$ over such unit currents is $2D(z)$. Here are details identifying the boundary condition. On a finite free cube containing $x,y$, minimize the squared norm under divergence $\delta_x-\delta_y$. The minimizing current is the gradient of a potential up to sign, by orthogonality to divergence-free currents. Its positive flow has no directed cycles, so successively removing paths carrying the smallest remaining edge flow on them yields a probability mixture. In infinite lattice Fourier variables the least squared norm for this divergence is $2D(z)$ by pointwise Cauchy and the gradient solution. The finite free energies decrease and are bounded below by this number. Extend the finite minimizers by zero. Every weak limit in $\ell^2$ has the same divergence and zero curl, since every fixed elementary square is eventually interior. Fourier variables give just the unique gradient solution since an $\ell^2$ field cannot be supported at zero frequency. To see convergence of **energies**, evaluate each potential drop by summing the current on one fixed path between the two points. This equals the finite energy and converges to the infinite potential drop $2D(z)$.

Take the paths for one fixed cube first in (11), then increase that cube in (9). This proves the upper limit in (2). For (3) one can replace $A$ by the requested fixed path at the two endpoints with error $o(1)$ in $w_n$ uniformly in $n$ by Cauchy and unitarity. Equations (7), (9) and (11) give the result. The distribution claim follows from gauge invariance at the base point and the density of character polynomials in continuous class functions.

## 6. What the coefficient measures

The fixed source energy here includes both local self energies. It has order $1/b$ for a nonzero fixed separation. The first excitation energy in the physical singlet transfer and the potential after subtracting the self energies at growing physical distance are separate questions. The equal leading coefficient for all diverging separations covered in the companion argument leaves room for smaller terms on much longer scales.

## 7. Finite checks

[The independent calculation](scripts/wilson_static_coulomb.py) evaluates the Green function by scaled Bessel integration and by angular Fourier quadrature. It brackets $D(z)$ between the wired and free quadratic variational values in 22 finite cubes and checks the mixed-color Hessian in 256 tests. In a separate two-site example with five fixed identity neighbors per site it compares a singlet matrix element from direct quadrature to the score and Dirichlet bounds for four representations at six couplings. The [record](data/wilson_static_coulomb.json) has $G(0)=0.252731009858663$ and the two-site fundamental effective coefficient $0.42859705$ at $b=2048$ against its two-site limit $3/7$. These are numerical checks. The two-site boundary conditions differ from the infinite cubic grid.
