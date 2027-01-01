# A local pressure inequality for the holonomy of a short circle

25 December 2026 AST · Proof for review · [Integer determinants and numerical checks](scripts/wilson_column_pressure.py) · [Data](data/wilson_column_pressure.json) · [Earlier infrared estimate](WILSON_WINDING_INFRARED.md) · [Domain argument](WILSON_COLUMN_DOMAINS.md)

## 1. Scope and statement

Use ordinary homogeneous four-dimensional $SU(2)$ Wilson probability with weight $\exp[-b\sum_p(1-\Re U_p)]$ and probability Haar, writing $\Re$ for half the fundamental trace. One direction is periodic of length $m$. The other three axes form a periodic lattice $\Lambda$. At each $x\in\Lambda$ let $W_x$ wind straight once around the short circle, and let $\theta_x=\arccos\Re W_x\in[0,\pi]$. The proof below uses free spatial boxes, an exact Gaussian determinant and bond reflection in the three long axes. It does not assume the many-step renormalization estimates.

Take
$$
       b\longrightarrow\infty,\qquad
       2\le m\le b^{1/100},\qquad n=\lceil b^{1/20}\rceil .                  \tag{1}
$$
Assume each period of $\Lambda$ is an even multiple of $n$. There is no upper bound on them. The powers in (1) are conservative. Put
$$
 \begin{split}
    \omega(k)&=2\operatorname{arsinh}
                      \left(\sum_{i=1}^3\sin^2(k_i/2)\right)^{1/2},\\
    V_m(t)&=2\int_{[0,\pi]^3}
           \log\left(1+\frac{\sin^2 t}{\sinh^2(m\omega(k)/2)}\right)
                                               \frac{d^3 k}{\pi^3},\\
    A_m&=\int_0^\pi\sqrt{V_m(t)}\,dt,\qquad
    \tau_m=\sqrt{2b/m}\,A_m,\qquad
    H_m(t)=A_m^{-1}\int_0^t\sqrt{V_m(s)}\,ds .
 \end{split}                                                            \tag{2}
$$
Here $\operatorname{arsinh}$ is applied to the square root. The scale $\tau_m$ will enter bounds on a change between the two center signs. No equality with the actual interface tension is assumed.

Let $F$ be a class function $U\mapsto F(\arccos\Re U)$ of bounded $C^{1,1}$ norm on the sphere, with uniform bounds if it depends on $m$. Allow real $a_x$ and $J_x\in\mathbb R^3$ satisfying
$$
               |a_x|\le C_0,\qquad |J_x|\le C_0\sqrt b/m^2 .
$$
Write $S$ for the sites with any nonzero coefficient together with endpoints of used edges, and $S^+$ for the sites within sup distance $2n$ of $S$. Use the three forward differences at $x$. Then, with $\epsilon_b\to0$ uniformly in (1), in the volume, and in coefficients with these bounds,
$$
 \boxed{\begin{aligned}
  \log\mathbb E\exp\left(\sum_x a_x V_m(\theta_x)
                      +\sum_x J_x\cdot\nabla F(\theta)_x\right)
   \ \le\ &\frac{\epsilon_b}{m^3}|S^+|\\
      &+\sum_{x\in S}\sup_{0\le t\le\pi}
         \left\{(a_x-1)V_m(t)
           +\frac{m |J_x|^2}{2b(1-1/n)^2}\,F'(t)^2\right\}.
 \end{aligned}}                                                        \tag{3}
$$
Thus the error is **local**, even for an arbitrarily large surrounding lattice. Three consequences are
$$
 \begin{split}
   \log\mathbb E e^{\sum_{x\in S} V_m(\theta_x)}
        &\le \epsilon_b |S^+|/m^3,\\
   \log\mathbb E e^{\sum_x J_x\cdot\nabla\cos(\theta)_x}
        &\le \epsilon_b |S^+|/m^3+\frac{m}{2b(1-1/n)^2}\sum_x |J_x|^2,\\
   \log\mathbb E e^{(1-1/n)\tau_m\sum_x f_x\cdot\nabla H_m(\theta)_x}
        &\le \epsilon_b |S^+|/m^3,\qquad |f_x|\le1 .
 \end{split}                                                          \tag{4}
$$
The last line follows from cancellation pointwise in $t$ inside (3). Any deterministic pattern of signs and directions of $f_x$ is allowed.

## 2. A free spatial cell and its tree variables

Take a cube $Q$ of $n^3$ spatial sites with **free** spatial boundary and the periodic circle of length $m$ at each site. Write $E$ for the number of spatial edges in $Q$, $o$ for its low corner, $M=mn^3$, and
$$
                    c_b=(2\pi/b)^{3/2}/(2\pi^2).
$$
Set a tree to identity by independent gauge changes with the root frame fixed. Use all the first $m-1$ temporal links per column and a spatial tree on layer zero that reaches every vertex in coordinate order. The remaining raw variables have product Haar. This follows by solving for the gauges along the tree and translating all other variables, using Haar invariance at each step. The removed site gauges can also be restored as independent Haar variables, leaving the tree-gauge fields independent of them.

Keep the last temporal link at $o$ equal to $g$ as an integration variable. At the other sites write the closing link as $e^{h_x}g$ with $h_o=0$, and the spatial links as $e^{B_j(e)}$, $0\le j<m$. Here Lie vectors are imaginary quaternions and $B_0$ vanishes on the spatial tree. Apart from $g$ there are exactly $mE$ quaternion variables. The flat field has $B=h=0$. Let $d$ be the spatial forward gradient with $h_o=0$, $D$ the spatial curl, and $R=\operatorname{Ad}g$. With one consistent orientation the quadratic energy divided by $b/2$ is
$$
 Q_g=\sum_{j=0}^{m-1}\|D B_j\|^2+
       \sum_{j=0}^{m-2}\|B_{j+1}-B_j\|^2
                    +\|B_{m-1}-R B_0+d h\|^2 .                          \tag{5}
$$
For example the wrap plaquette is the product $e^{h_x}g e^{B_0(e)}g^{-1}e^{-h_y}e^{-B_{m-1}(e)}$ up to a cyclic shift or inversion. Its linear term is the negative of the wrap row in (5).

## 3. Cancellation and the exact integral

For $k_i=\pi j_i/n$, $0\le j_i<n$, let $a_k=(\#\{i:j_i\ne0\}-1)_+$. Define
$$
 \begin{split}
  D_k(\varphi)&=2(\cosh(m\omega(k))-\cos\varphi),\\
  F_Q(g)&=\prod_{k:a_k>0}D_k(0)^{-a_k/2}D_k(2t)^{-a_k},
                     \qquad t=\arccos\Re g .
 \end{split}                                                           \tag{6}
$$
The integral of $e^{-b Q_g/2}$ on the independent real variables in (5), with the constant density $(2\pi^2)^{-1}$ per vector, is **exactly** $c_b^{mE}F_Q(g)$. In particular
$$
       \log\frac{F_Q(1)}{F_Q(g)}
            =\sum_k a_k\log(1+\sin^2 t/\sinh^2(m\omega(k)/2))
            =n^3 V_m(t)+o(n^3/m^3).                                   \tag{7}
$$
Zero multiplicities are omitted.

To prove (6), split the spatial edges orthogonally into gradients and their complement. For $B_0$ the independent variables are the nontree edges. Changing to its orthogonal transverse projection contributes the volume factor $(\det d^*d)^{1/2}$ per real color, with $d$ the rooted gradient. Indeed the full edge variables can be parametrized by a rooted gradient plus a vector vanishing on the tree, with determinant one since the tree incidence minor has determinant $\pm1$. In orthogonal coordinates the gradient volume factor alone is $(\det d^*d)^{1/2}$. The nontree volume therefore equals this factor times transverse volume. The gradient part of $B_0$ is fixed by its transverse part.

Next integrate $h$ in the gradient part of the last electric difference, paying exactly $(\det d^*d)^{-1/2}$ per color in addition to the ordinary Gaussian constants. The remaining longitudinal differences are successive increments with the initial value prescribed, of determinant one. Their integrations are unrestricted. This proves cancellation. It also shows positive definiteness, since only transverse modes remain and they have positive spatial energy.

For completeness the transverse spatial eigenvalues are $4\sum_i\sin^2(k_i/2)$ with multiplicities $a_k$. Use the singular bases of the forward difference on each path of $n$ vertices. The site basis has cosine frequencies $j=0,\ldots,n-1$, with shift one half in the site coordinate. The edge basis consists of normalized differences of its positive modes, with singular values $2\sin(\pi j/(2n))$. Take tensor products, using the edge basis on each edge direction of a form and the site basis otherwise. At frequency $k$ the available components correspond to the nonzero indices and curl acts by exterior multiplication by the singular-value vector. On its orthogonal complement to gradients the squared norm multiplier is the stated eigenvalue. This also proves that the free box has no harmonic edges.

On a transverse component, the temporal difference has twist eigenphases $0,\pm 2t$. For a spatial eigenvalue $\lambda=2\cosh\omega-2$, the product over the temporal frequencies of $\lambda+2-2\cos((2\pi j+\varphi)/m)$ equals $D_k(\varphi)$ by factoring $z^m-e^{i\varphi}$ at $e^{\pm\omega}$. This proves (6). It also applies at $m=2$ with both oriented temporal layers counted.

A covariance fact will be useful. For any fixed unit color $u$ left fixed by $R$, the field $u\cdot h$ in the normalized Gaussian has covariance
$$
                        \frac m b (d^*d)^{-1}.                         \tag{8}
$$
Indeed the longitudinal increment variables including the wrap row are independent centered Gaussians on the gradient space with covariance $I/b$. Signed summation in this color cancels the spatial fields, leaving $d(u\cdot h)$. Consequently the covariance of its gradient is at most $(m/b)I$. At a noncentral $g$, the derivative of a smooth class function $F(e^h g)$ at $h=0$ equals $F'(t)u\cdot h$ with $u=\Im g/|\Im g|$, precisely such a color. At a center the derivative vanishes.

## 4. Uniform estimates on the potential

Constants here are absolute for $m\ge2$. For $s=\sin^2 t$ the integrand without factor two in (2) is nonnegative, radial up to fixed bounds in the sense that $\omega(k)\asymp |k|$ on the octant. It is at most $s/\sinh^2(c m |k|)$, integrable with integral at most $C s/m^3$. Restriction to $1\le m|k|\le2$ gives a lower bound $c s/m^3$ after integration. The first derivative of the integral as a function of $s$ is bounded above by $C/m^3$ by the same majorant. In particular
$$
         c\,m^{-3}\sin^2 t\le V_m(t)\le C\,m^{-3}\sin^2 t,\qquad
                  |\partial_t V_m(t)|\le C\,m^{-3}\sin t .
$$
The square root has Lipschitz constant at most $C m^{-3/2}$, including at the endpoints by continuity. Thus $H_m$ has uniformly Lipschitz derivative bounded by $C\sin t$. As a class function it is uniformly $C^{1,1}$ on the sphere. In polar coordinates the two Hessian coefficients away from the poles are $H_m''$ and $\cot(t)H_m'$, both bounded, and the gradient tends to zero at the poles.

For the Riemann comparison in (7) rescale $k$ by $m$. In these coordinates the mesh is $\pi m/n\to0$. Uniformly, the summands without the multiplicity are bounded by $C/|m k|^2$ near zero and by $C e^{-c m|k|}$ at infinity. Lattice shells of the rescaled mesh give the same small-ball and large-radius tail bounds as the integrals up to fixed factors, omitting the zero point. On any intermediate annulus the Lipschitz constants are uniformly bounded, and the coordinate faces with multiplicity different from two have vanishing weighted count. This proves the uniform error in (7).

## 5. Uniform Gaussian comparison on a cell

Let $B_Q$ stand for the source sum in (3) with all its edges internal to $Q$. Let $Z_Q(B_Q)$ be the free integral before probability normalization. Below, $\sigma_x$ denotes the supremum in (3) with denominator factor $(1-1/n)^2$ replaced by one. The argument also allows a fixed enlargement of $C_0$. We claim
$$
           Z_Q(B_Q)\le c_b^{mE}F_Q(1)
                   \exp\big(\sum_{x\in Q}\sigma_x+o(n^3/m^3)\big).       \tag{9}
$$
Missing forward edges have zero coefficient.

Write $S_Q$ for the Wilson action without $b$, and $\ell=\log(2+b)$. Telescoping across the $m$ plaquettes of each spatial bond compares $W_x$ with a conjugate of $W_y$ in chord norm by the sum of the $m$ plaquette chords. Since $F$ is Lipschitz and conjugation invariant, this gives
$$
          \sum_{(x,y)\subset Q}|F(\theta_x)-F(\theta_y)|^2
                        \le C m S_Q .
$$
The source is therefore bounded above by $b S_Q/2+C n^3/m^3$ by Cauchy–Schwarz and (2). The region $b S_Q>M\ell^2$ is negligible in (9), since $|\log(c_b^{mE}F_Q(1))|\le C M\ell$. The latter follows from (6) using $\omega\le C$ and the positive spatial frequencies at least $c/n$. Also each $\sigma_x\ge0$ by choosing $t=0$.

On the remaining region all independent logs in the tree chart satisfy
$$
                 |B_j(e)|,\ |h_x|\le r_b=C n\sqrt{M/b}\,\ell .            \tag{10}
$$
For a spatial link on slice zero, compare the two coordinate-ordered root paths by commuting the extra step past the later directions. The resulting strips have at most $C n^2$ plaquettes with bounded multiplicity. The group distance is bounded by the sum of their angles. For a link at another layer add at most $m-1$ electric plaquettes by the vertical tree. For $h_x$, transport the winding from $o$ along the spatial tree using at most $3nm$ electric plaquettes and use the identity tree links. In each comparison the angle is bounded by Cauchy–Schwarz, since squared angles are at most a constant times $1-\Re U_p$. This gives (10). The identical linear telescopes at $g=1$ give $\max(|B|,|h|)\le C n \sqrt{Q_1}$ for arbitrary linear variables.

The change from $bS_Q$ to $bQ_g/2$ has absolute cost at most $C b M r_b^3$ by Taylor expansion on each face. The Haar density relative to the constant density $(2\pi^2)^{-1}$ is $\operatorname{sinc}^2$ of each log length and its logarithmic cost is at most $CM r_b^2$. In $B_Q$ replace $V_m(\theta_x)$ by $V_m(t)$ and $F(\theta_x)$ by its affine approximation in $h_x$. The total error is at most $C n^3(m^{-3} r_b+\sqrt b\,m^{-2}r_b^2)$. All these errors are $o(n^3/m^3)$, since
$$
       M\le C b^{0.16},\quad r_b\le C b^{-0.37}\ell,\quad
       b m^4 r_b^3+\sqrt b\,m r_b^2+m^4 r_b^2\longrightarrow0 .
$$
The estimates hold for all $g$ and the full source range.

Extend the resulting positive integrand to all real linear variables at fixed $g$. The Gaussian moment from (8) is at most $\exp[(m/(2b))F'(t)^2\sum_x |J_x|^2]$. Now apply (7) and absorb the common potential into the sum, taking the supremum in $t$ separately at each site. Finally integrate $g$ against probability Haar. This proves (9).

## 6. The gluing cost of a lower bound

Let $q=|\Lambda|/n^3$ and $Z$ be the full unnormalized Wilson integral. Then
$$
                  Z\ge (c_b^{mE}F_Q(1))^q\exp[-o(q n^3/m^3)].           \tag{11}
$$
Use a disjoint tiling into cubes. In each cell take the Gaussian of (5) at $g=1$, and require $b Q_1\le C M$ and all boundary spatial and closing-link logs to have sizes at most $b^{-1/2}$. Boundary means sites with at least one extreme spatial coordinate of the cube, and we may include all spatial links incident to such sites. This costs at most $C m n^2\ell$ in negative log probability.

Here is a direct justification. Pass to standard Gaussian coordinates $z$ by a linear map with $bQ_1=\|z\|^2$. The map to any rescaled component $\sqrt b\,B$ or $\sqrt b\, h$ has norm at most $Cn$ by the linear bound after (10). The span of all boundary component functionals has dimension at most $C m n^2$. Constrain its projection to a ball of radius $c/n$, paying at most $C m n^2\ell$ by putting a coordinate cube inside the ball. Independently require the remaining squared norm at most $C M$, which has probability at least one half by its mean. This proves the assertion. All variables then satisfy (10), permitting the lower Taylor and Haar comparison. Choose the root $g$ within chord $b^{-3}$ of identity, at logarithmic cost $O(\ell)$. Comparing directly to $g=1$ changes the energy by at most $C b M b^{-3}$. All these estimates integrate a subset where the real chart is injective for each fixed $g$.

Restore the site gauges. Restrict the boundary gauges to within chord $b^{-1/2}$ of identity, also at cost $O(m n^2\ell)$ per cell. The raw boundary links are now within $C b^{-1/2}$ of identity. Require the same bound for the additional links joining cells by Haar caps. Each added face has cost at most a constant in $b S$, and there are $O(q m n^2)$ such faces. The total loss per cell from these boundary conditions is negligible because $m^4\ell/n\to0$. This proves (11). No conditional lower bound at arbitrary prescribed exterior links has been used.

## 7. Keeping the error local

First put arbitrary sources on some cubes of a fixed tiling, with no edge joining two cubes used. Let the nonnegative insertion $Y_Q$ on a cube be the exponential of its sources. Reflection across a pair of opposite spatial bond planes splits the Wilson integral into halves. Gauge the crossing links to identity. They are vertex-disjoint and the insertions are gauge invariant. The crossing plaquettes now give positive Gaussian kernels on corresponding tangential links of the two halves. Tensoring these kernels and using Cauchy–Schwarz gives the usual reflection inequality.

In detail let $\mathfrak d(Y)$ be the expectation of the product of all $q$ reflected copies of a single cube insertion, raised to power $1/q$. Copies use alternating orientations in each axis, which is consistent by the even counts. Transport all insertions to the same reference orientation and divide each by its $\mathfrak d$. Include the constant insertion. Over assignments from this finite list, select one maximizing the product expectation, with fewest adjacent disagreements of labels. If two neighboring cubes differ, reflect at their common plane and the opposite plane. Both repeated halves must maximize by Cauchy–Schwarz. The average number of disagreements drops since the crossing ones disappear and the others are counted twice in one or the other copy. This is impossible. A uniform assignment has expectation one by normalization. Thus
$$
                            \mathbb E\prod_Q Y_Q\le\prod_Q\mathfrak d(Y_Q).
$$
The insertions are strictly positive. To bound one disseminated product delete the positive-action faces between cells in its numerator, integrate unused links and use (9) in the original cube orientation by reflection symmetry. Use (11) in the denominator. This gives
$\log\mathfrak d(Y_Q)\le\sum_{x\in Q}\sigma_x+o(n^3/m^3)$.
Use $\mathfrak d(1)=1$ exactly on every empty cube.

Finally average over all $n^3$ shifts of the tiling. On each shift retain only internal source edges and multiply their coefficients by $(1-1/n)^{-1}$, leaving all site sources unchanged. Every edge is internal on the fraction $1-1/n$ of shifts, so convexity of the log moment bounds the original by the average of these shifted estimates. In the supremum on each shift restore all missing nonnegative squares, which gives the supremum in (3). Every used cube is contained in $S^+$. This proves (3).

## 8. Continuum value of the coefficient and checks

As $m\to\infty$,
$$
   m^3 V_m(t)\ \longrightarrow\
      \frac4{\pi^2}\sum_{j\ge1}\frac{1-\cos(2jt)}{j^4}
      =\frac4{3\pi^2}t^2(\pi-t)^2,\qquad
      \frac{m^2}{\sqrt b}\tau_m\ \longrightarrow\
                      \frac{\pi^2}{3}\sqrt{\frac23}.                    \tag{12}
$$
Rescale the frequency in (2) by $m$. The bounds of §4 give dominated convergence and $m\omega(k/m)\to |k|$. Expand the logarithm as $2\sum_{j\ge1}(1-\cos(2jt))e^{-j|k|}/j$ and use the radial integral in three dimensions. The polynomial identity follows by integrating the cosine series of the quadratic Bernoulli polynomial twice, or directly computing the Fourier coefficients of $t^2(\pi-t)^2$ on $[0,\pi]$. Integration of the square root gives (12). The limit concerns the explicit coefficient in the inequality.

[Replay](scripts/wilson_column_pressure.py) · [Record](data/wilson_column_pressure.json). On the free cubes of sides two and three the unreduced integer curl with phases $+1,-1$ gives 12 exact determinant agreements with the transverse answer through a separate integer polynomial recurrence. All 2,175 entries of the six untwisted height covariance matrices agree rationally with (8) at unit normalization. Nine complex phase checks include side four and have maximum log determinant discrepancy $1.14\cdot10^{-13}$. Separate quadrature gives scaled coefficients $3.8232,3.1435,2.7716,2.6874$ at lengths $2,4,8,64$ respectively. These last tests are floating diagnostics. The proofs of (3) and (12) do not rely on quadrature.
