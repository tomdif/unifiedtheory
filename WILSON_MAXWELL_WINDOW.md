# A rotationally covariant Maxwell limit and its neutral spectrum in growing Wilson windows

25 December 2026 AST · Proof for review · [Coulomb box comparison](WILSON_COULOMB_BOX_LAW.md) · [Earlier fixed-window limit](WILSON_LOCAL_GAUSSIAN.md) · [Density at a stopping scale](WILSON_TERMINAL_DENSITY.md)

## 1. The field measured in the original law

Use the periodic or stationary four-dimensional $SU(2)$ Wilson law of [the growing-box proof](WILSON_COULOMB_BOX_LAW.md#1-the-result-and-the-comparison-measure), including its period conditions. Let $B=\sqrt b$, $R\le\sqrt B$ be dyadic and put $\eta=\log(2R)/R^2$. Take a scale $n$ in lattice steps with
$$
                     n\longrightarrow\infty,\qquad n^2\eta\to0 .      \tag{1}
$$
For instance $n=o(b^{1/4}/\sqrt{\log b})$ works at the largest dyadic. Use a fixed coordinate origin. Transport each face to this origin along coordinate paths $P_x$ within the same cube as the observations. One may choose any bounded number of straight segments of length $O(n)$ on fixed compact sets in the rescaled variables. Define the three-color distribution on test two-forms by
$$
    {\cal F}_n(f)=n^{-2}\sum_{x,\mu<\nu} f_{\mu\nu}(x/n)\,
            B\,\operatorname{Im}
          (U_{P_x}U_{x,\mu\nu}U_{P_x}^{-1}).                         \tag{2}
$$
The orientation of the positive square is $\mu$ then $\nu$. The normalization gives variance of order one for a test with nonzero projection on exact forms. We let the box grow in the rescaled coordinates if necessary to cover all fixed compact sets.

For smooth compactly supported tests the joint limit in law and in all polynomial moments consists of three independent centered Maxwell field strengths, with covariance in one color
$$
   C(f,g)=\int_{\mathbb R^4}
          \frac{\overline{\iota_p\widehat f(p)}\cdot
                      \iota_p\widehat g(p)}{|p|^2}\,
                                  \frac{d^4p}{(2\pi)^4}.             \tag{3}
$$
Here $\iota_p$ contracts the first antisymmetric index and the transform uses $\exp(-ipx)$. The convergence in law holds on local negative Sobolev spaces $H^{-s}_{\rm loc}$ for $s>2$. Equation (3) is covariant for the full orthogonal group in four dimensions. Contractions invariant under the common rotation of the three colors are actual gauge-invariant observables. In particular one may use separate roots in separate neutral polynomials, or in bounded continuous functions invariant at each root.

There are two scales in this statement. The support grows in lattice units. On a refinement with lattice spacing exponentially small in $b$ it still shrinks to a point in physical units. The theorem does not require any conjectural estimate on that refinement.

## 2. An $L^k$ version of the box identities

Use the notation of [§§3–8 of the box proof](WILSON_COULOMB_BOX_LAW.md#3-the-tree-identity-and-a-bounded-linear-potential). The smoothed estimate (9) there holds in every fixed finite moment. In the proof test by $Y^{2l-1}$ for a real component, using a cutoff $\chi^{2l}$ on the chart. The undifferentiated costs have a factor $y^{2l-1}$ and the partner derivatives have $y^{2l-2}$, where $y=\|\chi Y\|_{2l}$. Indeed use Hölder on the remaining factors with larger fixed moments as needed. All summations are unchanged and cutoff derivatives still cost $O_N(B^{-N})$. Thus
$$
  y^{2l}\le C_l(\eta y^{2l-1}+\eta^2 y^{2l-2})+O_N(B^{-N}),
$$
which gives $y\le C'_l\eta$ by division when $y\ge\eta$. This upgrades (10)–(16) there to all fixed moments by the same products and sums, allowing nested cutoffs. In particular the residual per face in (14) has norm at most $C_k\eta$.

Let $Q$ have side $m$ with $m^2\eta\le1$, $m\le R/16$. Use any real colored row $w$ of Euclidean norm at most one on its faces. Set $Y=w\cdot d a^Q$ on the local Coulomb chart, zero on failure. Quantities on a region removed by the cutoffs can be set to zero with negligible error in every fixed moment since the scaled charts are polynomially bounded. For any fixed number of such rows the following Gaussian recursion holds:
$$
 \mathbb E\!\left[A\prod_{j=1}^k Y_j\right]
      =\sum_{l=2}^k w_1 C_Q w_l^\top
             \mathbb E\!\left[A\prod_{j\ne 1,l}Y_j\right]
                  +O_k(m^2\eta),                                   \tag{4}
$$
where $|A|\le1$ is any exterior reading as in the box proof. The covariance is the restricted infinite curl projection repeated on colors. The error is uniform in the rows. There is no logarithmic cost from smoothing bounded tests in (4).

To check it, $\sum|w_i|\le C m^2$ gives an $O_k(m^2\eta)$ residual. The error in contracting a partner's derivative is bounded by
$$
          (C_k/B)\sum_{f,i}|w_{1,f}| K_2(f,i)|w_{l,i}|
                               \le C'_k m^2/B
$$
by the row and column sums in four dimensions and (15) of the box proof. With repeated identical rows and $A=1$, integration against the odd powers bounds the $2l$-th moment by $C_l(1+y^{2l-1}+y^{2l-2})$ for $y=\|Y\|_{2l}$, using the cutoff as above. Hence $y\le C_l'$. The same integration with different rows now gives (4) by Hölder. Iterating gives the Wick moment plus $O_k(m^2\eta)$, in conditional $L^1$ after taking the supremum over $A$. The preceding statements concern deterministic rows, with no restriction on their concentration.


## 3. Keeping the actual transport paths

We show that on the $Q$ chart the change from $d a^Q$ to (2) in the same global frame tends to zero in all moments, uniformly on the unit rows. Its first part, replacing $d a^Q$ by $Z^Q$, costs $C_k m^2/B$ by the expansion on the four edges. Write $H_i$ for the rotation along a chosen path to face $i$ in the $Q$ representative, minus identity. By [the moving-frame formula (8)](WILSON_COULOMB_BOX_LAW.md#5-differentiating-moving-frames), with $o$ the root,
$$
 \|H_i\|_k\le C_k m/B,\qquad
   |\partial_e H_i|\le C B^{-1}
        ({\bf1}_{e\in P_i}+K_3(i,e)+K_3(o,e)).
$$
Indeed a variation of a product in the moving gauge has the two endpoint terms and the variation in the raw product. Path multiplicity is uniformly bounded. We may use $Y=\sum_i w_i H_i X'_i$ for $X'=d a^Q$, absorbing the change on the four edges once more.

Test (14) of the box proof in $\mathbb E Y^{2l}$ with the additional coefficient $w_i H_i$, as in §2. We list the costs for the terms multiplying $y^{2l-1}$ and $y^{2l-2}$, $y=\|Y\|_{2l}$ with cutoff. All are bounds up to a factor $C_l$.

* The residual and the derivative of $H_i$ at the same index cost $m^3\eta/B+m^2/B$. Use the bounded segment sum of $K_3$ for the latter.
* A partner derivative hitting $X'_j$ costs at most $(m/B)^2(\log(2m)+m^2/B)$. Indeed the incidence contribution in (15) is the projection kernel, bounded by $C K_4(i,j)$ by two differences of the lattice Green function. Its absolute row sums are at most $C\log(2m)$.
* A derivative hitting $H_j$ at the partner costs at most $m^{7/2}/B^2$. For a fixed path, (3) of the box proof gives
  $$
     \sum_i\left(\sum_{e\in P_j} K_3(i,e)\right)^2
           \le C\sum_{e,e'\in P_j} K_2(e,e')\le C' m .
  $$
  At fixed $e$ the sum on each of the bounded number of straight segments is bounded, including for transverse segments. The endpoint convolutions have norm at most $C\sqrt{\log(2m)}$ in $i$. Use Cauchy with $w_i$ and pay $C m^2$ for the absolute sum of $w_j$. The first rotation difference costs $C_l m/B$ in Hölder and the derivative $C/B$.

These bounds imply $\|Y\|_{2l}\to0$ under (1) for $m$ of order $n$ by the polynomial inequality of §2. Thus path changes of the above kind have no effect in the limit. For the original frame at a common root, the true array is invariant in law under every common conjugation, even jointly with the exterior. The new choice of the common frame in the chart adds a free Haar rotation at that root. Equivalently average the joint test over constant rotations before comparing. This gives the same law. For separate neutral readings, first use the common frame and attach a shared path to the local root of each reading. These paths cancel by conjugation invariance. Their use is only for estimating the law, so a reading can still be localized on its original side of a reflection.

## 4. The limit and its topology

For any fixed finite collection of test functions use a box of side $m=O(n)$, large enough for the paths. Their rows $w_{\mu\nu}(x)=n^{-2}f_{\mu\nu}(x/n)$ have bounded $\ell^2$ norms. For $G$ with covariance $\Pi$ change variables $p=n k$ in the lattice Fourier integral. The row transform divided by $n^2$ tends to $\widehat f(p)$ and on $[-\pi n,\pi n]^4$ it is bounded by $C_N(1+|p|)^{-N}$ for every fixed $N$ by discrete differences of the smooth samples. The projection symbol is exterior multiplication by $D(k)=(e^{ik_i}-1)_i$ times its adjoint, divided by $|D(k)|^2$. Its norm is at most one and at $p\ne0$ it approaches the orthogonal projection onto $p\wedge\mathbb C^4$. The Jacobian cancels the row factors exactly. Dominated convergence proves (3). Equations (4) and §3 give convergence of all the moments and hence convergence in law by Gaussian determinacy. For example bounded even moments give subsequential tightness and uniform integrability at each lower order, and the Gaussian even moments bound the exponential series of every one-dimensional projection of a subsequential limit.

For local distributional convergence multiply the atomic fields by a smooth compactly supported function and enclose its support strictly inside a fixed continuum torus. At every Fourier frequency the coefficient is a row of uniformly bounded lattice $\ell^2$ norm. The squared expectations are bounded by §§2–3 simultaneously in the frequency, so the expected squared $H^{-s'}$ norm is bounded for any $2<s'<s$. Compactness into $H^{-s}$ follows by cutting off the Fourier series and bounding the tail there. An increasing sequence of cutoffs gives local tightness. All limits are fixed by the test functions. For any increasing lattice chart used in this statement take paths consistent on each fixed compact region and with length $O(n)$ there. Equation (3) gives $O(4)$ covariance by changing variables in the momentum integral. It also gives $d{\cal F}=0$ as a distribution by the image of the projection.


## 5. A positive joint energy and momentum measure

Now take infinite time at each finite spatial size. Use a real smooth $f\ge0$ of integral one supported in $a\le t\le c$ for fixed $0<a<c<\infty$ and compact spatial support, on face 12 only. Set
$$
             A_n=|{\cal F}_n(f)|^2-\mathbb E|{\cal F}_n(f)|^2.
$$
Choose all paths in the positive-time box of the reading, moving the common root into it. Their contraction makes this a gauge-invariant neutral reading, since the paths and squares lie in a contractible box. For the reflection $\theta$ in the zero time slice there is a positive measure $\mu_n$ on energy and three-momentum such that
$$
     \mathbb E[(\theta A_n)\tau_{k,l} A_n]
        =\int e^{-(k/n)E+i(l/n)\cdot p}\,d\mu_n(E,p),
     \quad k\in\mathbb Z_{\ge0},\quad l\in\mathbb Z^3.                \tag{5}
$$
Here $E$ is $n$ times the transfer energy, and $p$ is $n$ times momentum chosen in $[-\pi,\pi)^3$. In fact the conditional mean of $A_n$ on the time-zero slice is a centered vector in the stationary gauge-invariant space. Conditional independence at a slice and the Markov property of the gauge transfer give (5) by the commuting translations and the positive self-adjoint transfer. A plane shift uses the same conditional vector. Equivalently integrate the two outer slab weights against the stationary chain of the intervening cuts. There is no zero-transfer eigenvector on the gauge-invariant space at finite positive $b$, since on each link all Wilson convolution eigenvalues are positive and the spatial multipliers are invertible on a fixed finite lattice. Center twists on any spatial axis can be represented away from this local support, so the vector is in the ordinary neutral sector.

Define
$$
   F(p)=\int e^{i p\cdot x-|p| t}f(t,x)\,dt\,d^3x,\qquad
   d\omega_f(E,p)=
        \delta_{|p|}(dE)\frac{p_1^2+p_2^2}{2|p|}\,
                                     |F(p)|^2\,\frac{d^3p}{(2\pi)^3}.
$$
In the scaling (1) the entire finite measures have the weak limit
$$
                        \boxed{\quad \mu_n\ \Longrightarrow\
                                         6\,\omega_f*\omega_f .\quad} \tag{6}
$$
Indeed for $k/n\to t\ge0,\ l/n\to x$, §§2–4 apply jointly including the shifted readings and reflected paths. Moving the finite mesh shifts by $o(n)$ only changes the smooth rows by $o(1)$ in Euclidean norm after the common-frame comparison. The continuum time Fourier integral of $(p_1^2+p_2^2)/(p_4^2+|p|^2)$ between separated positive and reflected times is $(p_1^2+p_2^2)e^{-|p|(t+s+s')}/(2|p|)$. This follows by the one-dimensional Green function for $-\partial_t^2+|p|^2$. The one-color covariance is the transform of $\omega_f$. Centering removes within-reading contractions, leaving two pairings for each of three colors. This gives the transform of (6), including total mass at zero separation of the planes.

For completeness, tightness in energy follows from the mass and (5) with $k=\lceil n t\rceil$, $l=0$, then $t\downarrow0$. On $E\ge1/t$ this loss from the total mass bounds $(1-e^{-1})$ times the tail. For momentum average the real part at $k=0$ over $|l_i|\le\lfloor n\delta\rfloor$. Each one-dimensional average has absolute value at most one and at most $C/(\delta|p_i|)$ by the geometric sum in the chosen Brillouin zone. Thus outside $|p|_\infty\le C'/\delta$ the average is at most $1/2$. The loss tends to zero on sending $\delta\downarrow0$ after taking the limit, by the continuous limiting transform. Convergence on compact sets of rescaled shifts is uniform because it holds along every converging sequence there. This proves tightness. On any subsequential limit the Fourier and Laplace transforms now agree everywhere with the proposed ones. Uniqueness follows by Fourier uniqueness and polynomial approximation in $e^{-E}$ on $[0,1]$.

## 6. Density inside the cone

Put $s=E^2-|p|^2$ and $z=p_1^2+p_2^2$. The limiting measure in (6) is absolutely continuous, supported on $E\ge|p|$, with **no mass on the light cone**. Its density relative to $dE\,d^3p$ at low energy, uniformly for $|p|<E$, is
$$
       \boxed{\displaystyle
       \rho_f(E,p)=\frac{s^2+s z+z^2}{640\pi^5}\,(1+O_f(E)).}        \tag{7}
$$
The energy marginal at zero has expansion
$$
                \frac{d\mu_\infty}{dE}
                          =\frac{E^7}{840\pi^4}(1+O_f(E)).          \tag{8}
$$
The interior of every nonempty open subset of $0<E<E_0,\ |p|<E$ has positive weight for sufficiently small fixed $E_0$. This is a positive spectral statement about the chosen neutral reading. The one-color measures on the light cone are intermediate covariances.

Here are explicit constants. For $q+q'=p,\ |q|+|q'|=E$ and $M=\sqrt s>0$ write
$$
    q=\tfrac12(p+u'),\qquad q'=\tfrac12(p-u'),\qquad
     u'=M u+\frac{(p\cdot u)p}{E+M},\qquad u\in S^2 .
$$
Then $|q|=(E+p\cdot u)/2$. The coarea measure
$d^3q\,\delta(E-|q|-|p-q|)/(|q|\,|p-q|)$ is $d\Omega(u)/2$. For $p\ne0$ choose the polar axis along $p$ and integrate the delta function in the cosine of the angle of $q$. The derivative has modulus $|p||q|/|p-q|$, giving $d|q|\,d\phi/|p|=d\Omega/2$. The parallel component and the perpendicular magnitude of the displayed parametrization follow from the two lengths. For $p=0$ integrate $\delta(E-2|q|)$ directly. Equality on the cone requires parallel momenta of the same sign or a zero momentum, a null set in the two original integrals.

Use the projection onto components 1 and 2 indicated by a subscript $\perp$. The mean over $u$ of $|q_\perp|^2|q'_\perp|^2$ is
$$
  \frac1{16}\left[z^2+\frac{2z(2s+z)}3+
             \frac{8s^2+8sz+3z^2}{15}-\frac{4(sz+z^2)}3\right]
                         =\frac{s^2+sz+z^2}{30}.
$$
Indeed the two rows of $u\mapsto u'_\perp$ have Gram matrix $sI_2+p_\perp p_\perp^\top$. Use the spherical second and fourth moments, with the latter equal to the three delta pairings divided by 15, obtained by integrating the fourth power of one coordinate and polarizing. Both factors $|F|^2$ are $1+O_f(E)$ uniformly by compact support and normalization. Multiplying by $6(2\pi)/(4(2\pi)^6)$ proves (7).

Integrating (7) uses the angular averages $2/3$ and $8/15$ of the squared and fourth transverse fractions and
$$
       \int_0^1 r^2(1-\tfrac43 r^2+\tfrac{13}{15}r^4)\,dr
                            =\frac4{21}.
$$
Independently the energy marginal of $\omega_f$ is $E^3(1+O_f(E))/(6\pi^2)$, giving (8) by convolution and $\int_0^1 r^3(1-r)^3 dr=1/140$.

It follows that for every fixed open subwindow of the indicated interior, the finite-lattice spectral projection of the cutoff vector has norm bounded away from zero eventually, with a bound depending on that subwindow. The result resolves energy and momentum jointly. Neither a real-axis density at a finite cutoff nor an excitation below any fixed positive **physical** energy follows. In physical units the scale of a fixed positive rescaled energy here is $1/(n a_{\rm lat})$.


## 7. Checks

The [replay](scripts/wilson_maxwell_window.py) verifies the two length identities, angular polynomial and both integrals for (8) symbolically. A separate angular quadrature at five total momenta, including $|p|/E=0.99999999$, agreed with the polynomial within $4.2\cdot10^{-17}$. The [record](data/wilson_maxwell_window.json) includes a finite periodic mixed-orientation test of the Fourier multiplier at seven resolutions. The numerical tests do not verify the Wilson identities.

