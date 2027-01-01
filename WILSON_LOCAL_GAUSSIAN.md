# Local Wilson curvature on the ordinary and tilted tori

[Two geometries](WILSON_ORIENTATION_CURVATURE.md) · [Marked moments](WILSON_MARKED_RECTANGLES.md) · [Ordinary mean](WILSON_VACUUM_LEADING.md)

At fixed separations in lattice units the rescaled plaquette prices converge in all joint moments to the quadratic energies of three independent lattice Maxwell fields. The same conclusion holds in several fixed windows whose mutual distances tend to infinity in the **actual quotient**, with independent fields in different windows. It applies to the tilted torus used for diagonal reflection. Its six orientation means need no symmetry assumption.

The [microscopic Ward argument](external/yang_mills/NeutralPlaquetteMicroscopicWardLimit.txt) supplies the underlying local method. We use the sum over all orientations to exhaust the possible residual variance, as in [the boundary comparison, §2](external/yang_mills/BoundaryUniformMesoscopicWilsonPlaquettes.txt). We give the argument for moving windows and the precise Fourier normalization here.

## 1. Hypotheses and conclusion

Let $4\mid n$, $V=n^4$, and let $\Lambda$ be $\Lambda_0=n\mathbb Z^4$ or $\Lambda_1$ obtained by replacing $n e_i,n e_j$ by $(n/2)(e_i+e_j),n(e_i-e_j)$ for two distinct directions. Write $\mathbb E_\Lambda$ for **probability** expectation, with Haar density proportional to
$$
 e^{-bS},\qquad S=\sum_{x,\alpha}(1-W_\alpha(x)),\qquad
 W_\alpha(x)=\tfrac12\operatorname{Tr} U_\alpha(x).
$$
Here $\alpha=\mu\nu$ with $\mu<\nu$ and the oriented loop goes first along $\mu$, then $\nu$, based at $x$. Set $X_\alpha(x)=b(1-W_\alpha(x))$ and $r_\Lambda=Z_\Lambda/Z_0$.

Take $b,n\to\infty$, $b^2/n\to0$. Assume the following inputs on the sequence.

* The ordinary mean law $t\,\mathbb E_0^t S/V=9/2+o(1)$ holds uniformly on $[b-c,b+c]$ for some fixed $c>0$. At the prescribed coefficient $b=t_N$ take $c=c_p/2$ from [Vacuum leading (1)](WILSON_VACUUM_LEADING.md#1-result), under that result's hypotheses. The superscript $t$ changes the coefficient at the same mesh. [A direct finite-box proof](WILSON_MEAN_DIRECT.md) also supplies this input. For ordinary cubes [a proof via the box coupling](WILSON_SPARSE_LINKS.md#6-fixed-windows-without-any-pressure-assumption) gives the weak limit without any pressure hypothesis when $n\ge b$.
* Use bounded $H$ as in [the orientation estimate (1)](WILSON_ORIENTATION_CURVATURE.md#1-exact-setting) and [the moment estimate (4)](WILSON_MARKED_RECTANGLES.md#3-transporting-a-moment-across-a-shift) at $b$. Take $r_\Lambda$ bounded below by a positive constant, in particular on any subsequence with $r_\Lambda\to z>0$. In the diagonal transfer setting of [the two clocks, §3](WILSON_ORIENTATION_CURVATURE.md#3-comparing-the-shifted-and-unshifted-diagonal-clocks) one has $Z_0=\operatorname{Tr}(U K^{n/2})\le\operatorname{Tr}K^{n/2}=Z_1$ and $Z_1\le H Z_0$.

Fix finitely many centers $o_j=o_j(n)$ with
$$
 \min_{\lambda\in\Lambda}\|o_j-o_k+\lambda\|_\infty\longrightarrow\infty
 \quad (j\ne k).
$$
In each window use fixed offsets $x\in\mathbb Z^4$. Identify $SU(2)$ with unit quaternions with real coordinate $W$, and transport each plaquette to its own window center along a fixed path in local coordinates. Write $B_{j,\alpha}(x)$ for $\sqrt b$ times its transported imaginary part. Then jointly in law and polynomial moments,
$$
 \left(B_{j,\alpha}(x),\,X_\alpha(o_j+x)\right)
 \quad\longrightarrow\quad
 \left(G_{j,\alpha}(x),\,Y_{j,\alpha}(x)\right),
 \qquad Y_{j,\alpha}(x)=\tfrac12|G_{j,\alpha}(x)|^2.                 \tag{1}
$$
For each window and each of the three colors take independent centered Gaussian fields with covariance the orthogonal projection $P$ onto the closure of finite curls in $\ell^2$ of real lattice two-forms. Here and below an independent field is chosen once per window and color, with all face types in that window sharing the field.

Thus an integral divided by $Z_0$ has the corresponding moment limit multiplied by $z$ when $r_\Lambda\to z$. A fixed translate of a nonzero class in $(n/2)\mathbb Z^4/\Lambda$ is at distance at least $n/2-O(1)$ from the origin. It uses an independent window. A translate of the zero class uses the original window.

## 2. The mean on the tilted torus

Put $f_\Lambda(t)=V^{-1}\log Z_\Lambda(t)$. Both lattices lie in $(n/2)\mathbb Z^4$ with index 16 inside that lattice. Each quotient partitions into 16 equal boxes of side $n/2$. Remove every face crossing a box boundary. The remaining partition function is the same product of 16 open-box integrals for either geometry, with the unused links integrating to one. There are $O(n^3)$ removed faces and each price is in $[0,2]$. Hence
$$
 |f_1(t)-f_0(t)|\le C t/n .
$$
For either geometry, convexity gives
$$
 \frac{b}{c}\big(f_\Lambda(b)-f_\Lambda(b+c)\big)
 \ \le\ b\,\mathbb E_\Lambda S/V
 \ \le\ \frac{b}{c}\big(f_\Lambda(b-c)-f_\Lambda(b)\big).
$$
Replacing both secants by their ordinary counterparts costs $O_c(b^2/n)$. Integrate the ordinary mean law over each fixed interval to see that both tend to $9/2$. Translation invariance now gives
$$
 \sum_\alpha \mathbb E_\Lambda X_\alpha(x)=9/2+o(1).               \tag{2}
$$
Only the mean is transferred by this comparison. It gives no control of the second derivative of the tilted pressure.

For every fixed integer $k\ge1$, the marked moments imply
$\mathbb E_\Lambda X_\alpha(x)^k\le C_k(H/r_\Lambda)(1+(\log b)/n)^k$.
Since $|B|^2=2X-X^2/b$ exactly, the fields are tight on every finite collection, with every polynomial uniformly integrable. In particular, at each base point of each window,
$$
 \sum_{\alpha,a}\mathbb E_\Lambda |B^a_{j,\alpha}(x)|^2=9+o(1),
 \qquad X-\tfrac12|B|^2\longrightarrow 0
 \quad\text{in every fixed finite }L^q.                          \tag{3}
$$

## 3. One Ward identity for all windows

Every fixed local box embeds for large $n$ and the required boxes in distinct windows become disjoint. A fixed local plaquette has angular distance from the identity $O_{L^q}(b^{-1/2})$ for each fixed finite $q$, since its squared angle is at most $C(1-W)$. A fixed contractible loop obeys the same estimate. In a coordinate box one can sort its steps by adjacent interchanges and cancel backtracks, expressing the holonomy as a finite product of conjugated plaquettes or inverses. Bi-invariance and the triangle inequality give the estimate. Changing a transport path by such a loop changes a scaled curvature coordinate by $o_{L^q}(1)$ by Hölder. No comparison of frames between different windows is required.

Pass to a subsequential joint limit $B_*$ on the countable union of the windows, taking a diagonal subsequence over finite sets. Let $d$ be the usual forward coboundary on each copy of the lattice and color, with
$$
 (d\eta)_{\mu\nu}(x)=\eta_\nu(x+e_\mu)-\eta_\nu(x)
                    -\eta_\mu(x+e_\nu)+\eta_\mu(x).
$$
For every finite one-form $\eta$ on this direct sum and smooth bounded cylinder function $F$ with bounded derivative,
$$
 \mathbb E D_{d\eta}F(B_*)=\mathbb E\big[F(B_*)B_*(d\eta)\big].     \tag{4}
$$
Here $B_*(g)$ denotes the finite real pairing against $g$.

To verify (4) vary one positive edge $e$ and one color $a$ in a chosen window. Use paths avoiding $e$ for the test, the incident faces and the path from the root to the tail of $e$. Such fixed paths exist by a one-plaquette detour. Transport the unit imaginary color back to that tail, obtaining $\xi$, and left multiply $U_e$ by $\exp(t\xi/\sqrt b)$. The axis depends only on the other links, so the variation has zero Haar divergence. Every other window's coordinates are constant in this variation.

For an incident face, moving the insertion around the product to its base point gives the infinitesimal left rotation by a signed unit axis divided by $\sqrt b$. For a reversed occurrence, differentiating the inverse contributes a minus sign. In the root frame each axis differs from the prescribed signed color by a fixed loop rotation tending to identity. For a unit quaternion $q$ the derivative of its imaginary part under left multiplication by $\exp(t\xi)$ at zero is $(\operatorname{Re}q)\xi+\xi\times\operatorname{Im}q$, and that of its real part is $-\xi\cdot\operatorname{Im}q$. Thus the derivatives of the scaled test components tend to the entries of the signed curl of that unit edge and color. They are uniformly bounded. The derivative of $bS$ equals the corresponding signed pairing with the six incident scaled imaginary parts up to $o_{L^1}(1)$, by the loop estimate and the bounded moments. Nonincident test faces have zero derivative. Differentiating the Haar integral gives (4) after taking the limit. Path independence permits a different detour for each single-edge identity. Add them to obtain the general variation.

## 4. Exhausting the variance

Write $\mathcal H$ for the closed span of finite curls on the direct sum over windows and colors, $\Pi$ for the projection onto it. For $u=d\eta$ of finite support, apply (4) to $\exp(it B_*(u))$. The characteristic function has derivative $-t\|u\|^2$ times itself. Thus the variables $B_*(u)$ on finite curls are jointly centered Gaussian, with covariance the real inner product by linearity. They extend by $L^2$ isometry to a Gaussian family $T(u)$ on $\mathcal H$.

For every individual coordinate vector $\delta$, (4) applied to $F(B_*)=B_*(\delta)$ gives
$\mathbb E[B_*(\delta)T(u)]=\langle\delta,u\rangle$
first on finite curls and then by continuity. The linear test follows by smooth truncation with bounded first derivatives and the finite second moments. Consequently
$$
 \mathbb E|B_*(\delta)-T(\Pi\delta)|^2
       =\mathbb E|B_*(\delta)|^2-\|\Pi\delta\|^2.                  \tag{5}
$$
Each squared projection norm is $1/2$ by §5. Sum (5) over the six face types and three colors at a single offset. By (3) the right side is $9-18/2=0$. Each nonnegative error vanishes separately. This eliminates every possible extra component, including a random constant curvature. The projection is a direct sum, so the Gaussian fields in the different windows are independent. Every subsequential limit is the same, proving (1) and all moment statements by uniform integrability.

## 5. Fourier kernel and integrated covariance

Use $\widehat f(p)=\sum_x e^{-ip\cdot x}f(x)$ on the four-dimensional Brillouin zone $[-\pi,\pi]^4$ with measure $dm=dp/(2\pi)^4$. Put $D_\mu=e^{ip_\mu}-1$, $L=\sum_\mu |D_\mu|^2$. The curl has symbol $D\wedge$ and its adjoint contracts the first index of an antisymmetric tensor with $\overline D$. For $L>0$ the projection is
$$
 P_{\mu\nu,\rho\sigma}(p)=
 \frac{D_\mu\overline D_\rho\,\delta_{\nu\sigma}
       -D_\mu\overline D_\sigma\,\delta_{\nu\rho}
       -D_\nu\overline D_\rho\,\delta_{\mu\sigma}
       +D_\nu\overline D_\sigma\,\delta_{\mu\rho}}{L}.
$$
Indeed $dd^*/L$ acts as identity on the range of $D\wedge$ and vanishes on its orthogonal complement. This is the projection onto the closed range span on the lattice since the orthogonal complement of finite curls is $\ker d^*$ under Fourier transform. The multiplier value at the single zero of $L$ is immaterial. Define
$$
 K_{\alpha\beta}(z)=\int e^{ip\cdot z}P_{\alpha\beta}(p)\,dm(p).
$$
It is real. In one window the curvature covariance is $\delta_{ac}K_{\alpha\beta}(x-y)$ for colors $a,c$. In particular $K_{\alpha\alpha}(0)=\int (|D_\mu|^2+|D_\nu|^2)/L\,dm=1/2$, proving the projection norm used above.

For the quadratic prices, Wick pairing gives
$$
 \mathbb E Y_\alpha(x)=3/4,\qquad
 C_{\alpha\beta}(z)=\operatorname{Cov}(Y_\alpha(z),Y_\beta(0))
                   =\tfrac32 K_{\alpha\beta}(z)^2 .              \tag{6}
$$
Parseval and $P^2=P=P^*$ yield
$$
 \sum_{\beta,z}|C_{\alpha\beta}(z)|
   =\tfrac32\int\sum_\beta|P_{\alpha\beta}(p)|^2\,dm(p)
   =\tfrac34,\qquad
 \sum_{\alpha,\beta,z}C_{\alpha\beta}(z)=\tfrac92.               \tag{7}
$$
In particular the infinite covariance has a continuous Fourier transform with entries $\tfrac32\int P_{\alpha\beta}(q)P_{\alpha\beta}(p-q)\,dm(q)$. Its value at zero has entry zero for disjoint planes, entry $c_*=\tfrac32\int |D_1|^2 |D_2|^2/L^2\,dm$ for distinct planes sharing an axis, and diagonal $3/4-4c_*$. The same absolute summability holds for fixed finite linear combinations of translates by the triangle inequality.

As a consequence, if $\widetilde x$ denotes any shortest representative of $x$ in the quotient sup norm, then
$$
 \sup_{x\bmod\Lambda}
 \left|\operatorname{Cov}_\Lambda(X_\alpha(x),X_\beta(0))
                          -C_{\alpha\beta}(\widetilde x)\right|
 \longrightarrow 0.                                               \tag{8}
$$
Indeed, along any sequence of displacements we can pass to a subsequence where the shortest representative is fixed or its norm diverges. In the first case use one window in (1). In the second use two independent windows and the decay of the limiting covariance from (7).

Equations (6)–(7) refer to the infinite lattice limit. Even (8) does not justify summing the finite-torus errors over a growing number of sites. The [operator norm argument](WILSON_PLAQUETTE_LIMIT.md) uses a second input to pass to collective sums. A gap in physical energy requires further estimates.
