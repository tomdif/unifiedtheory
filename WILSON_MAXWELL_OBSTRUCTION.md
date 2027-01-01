# A rectangular pressure obstruction from compact Maxwell theory

[Dyadic test](WILSON_DYADIC_TEST.md) · [Improved criteria](WILSON_DYADIC_TRANSPORT.md) · [Scalar comparison](WILSON_ODD_PRESSURE_TEST.md) · [Checks](scripts/wilson_maxwell_obstruction.py) · [Record](data/wilson_maxwell_obstruction.json)

## 1. What geometry alone leaves possible

Consider a four-dimensional compact $U(1)$ gauge field with a closed integer plaquette field. The action and regulator are given below. At fixed stiffness the continuum rectangular partitions have positive transfer spectra with integer multiplicities in each axis, are symmetric under permutations and are unchanged under a common rescaling of the lengths. In particular the bulk-subtracted trace on cubes is bounded at **every** physical size. The leading level has multiplicity one. At physical cube side $L$ the first excitation above it has energy
$$
                \frac1L\min\{2\pi,\ 1/(2\beta),\ 2\pi^2\beta\}.
$$
This is a finite-spatial-volume spectrum with $\beta>0$ fixed.

For three spatial lengths $X=(x_1,x_2,x_3)$ let $V=x_1x_2x_3$, $R=V^{1/3}$, and $h(X)=\lim_{t\to\infty}t^{-1}\log Z(t,X)$. Then
$$
 \boxed{\displaystyle
          R h(X)\ge c_*=\frac1{\pi^2}
             \sum_{n\in\mathbb Z^3\setminus\{0\}}\frac1{|n|^4}
                       \simeq 1.67507382.}                         \tag{1}
$$
Equality holds exactly at the cube. The cube also minimizes $Z(t,X)$ for fixed $V,t$. For **any** pair of nondecreasing positive clock multiples $m'\ge m$, the bulk-canceling difference for exact spatial doubling satisfies
$$
 \boxed{\displaystyle
 \frac{\log Z(mR,X)}{m}
       -\frac{\log Z(2m'R,2X)}{16m'}
                    \ge\frac{15}{16}c_* \simeq 1.57038171.}        \tag{2}
$$
The infimum is approached on cubes as $m=m'\to\infty$. Even allowing a fresh aspect ratio at each scale cannot give differences tending to zero if every physical period tends to infinity, as shown in §5.

These facts rule out deriving the size tests just from the displayed pressure, transfer and geometric properties, including bounded equal-side trace. This comparison uses a different gauge group and action from isotropic $SU(2)$ Wilson theory. It supplies no positive or negative estimate of the Wilson mass gap. We make no identification of the finite-box levels with a reconstructed Wilson field.

## 2. Lattice measure and exact unfolding

On the periodic rectangular cell complex with lengths $L_0,\ldots,L_3$ in ticks write $N=\prod_i L_i$. Count positively oriented cells once. Use real link representatives $A_e\in[0,2\pi)$ with measure $dA_e/(2\pi)$ and integer face variables $n_f$ with counting measure. The cochain differential $d$ is oriented summation on cell boundaries, with $d^2=0$. Write $\|\cdot\|$ for the Euclidean norm in these cell coordinates. The raw integral is
$$
         Z^{\rm raw}=\int\sum_{dn=0}
              \exp[-\tfrac\beta2\|dA+2\pi n\|^2]\,\prod_e\frac{dA_e}{2\pi}.
                                                                    \tag{3}
$$
The constraint is imposed on every elementary three-cube. Changing link lifts by integer multiples $2\pi m$ and compensating $n$ by $-dm$ preserves (3). The same holds for a vertex gauge change after reducing the new lifts. One $\beta>0$ is used on every lattice, including as the resolution increases.

Write $\mathcal Z^1_{\mathbb Z}$ for the lattice of closed integer one-cochains. Let $s_i$ be one on the positive seam links in direction $i$ and zero elsewhere. Closed integer one-cochains modulo integer gradients have the four generators $s_i$. Closed integer two-cochains modulo integer curls have six generators $s_{ij}$, one on the $ij$ faces crossing both corresponding seams and zero elsewhere. Here is a direct verification. On a one-dimensional cycle the integer site module splits as constants and functions zero at the root. The edge module splits as multiples of the seam and the zero-sum edge module. The difference maps the rooted functions bijectively onto the zero-sum edges by telescoping. Take the graded tensor product of the four cycle complexes, with the usual alternating signs giving the cubical differential. Each summand containing a bijective two-term factor is contractible by the inverse difference on that factor with its tensor sign. Only products of constants and seams contribute to cohomology. The same argument works in three dimensions and over the reals.

For each integer vector $w=(w_{ij})$ write $n=n^w+dm$ with $n^w=\sum_{i<j}w_{ij}s_{ij}$. The class of $m$ modulo $\mathcal Z^1_{\mathbb Z}$ is unique. Summing $m$ unfolds the link integration to the real edge space modulo $2\pi\mathcal Z^1_{\mathbb Z}$, by the substitution $A\mapsto A+2\pi m$. In the real two-cohomology class $n^w$ the constant $ij$ component is $w_{ij}/(L_i L_j)$. Indeed integration on the coordinate two-torus gives $w_{ij}$ for both representatives. Their difference is an exact real curl, removable by translating the unfolded links. The constant is orthogonal to all curls by telescoping.

Let $\Delta=d_0^*d_0$ be the scalar lattice Laplacian and $\det{}'$ the product of its nonzero eigenvalues. The closed real one-cochains have dimension $N-1+4$. The integer gradients of the nonroot vertex basis have Gram determinant $\det{}'\Delta/N$ by the cofactor identity for a constant null vector. After orthogonal projection off the gradients the four seams become constant fields, of respective norms $\sqrt N/L_i$ and mutually orthogonal. They give volume factor $N^2/\prod L_i=N$. Thus the covolume of $\mathcal Z^1_{\mathbb Z}$ inside its span is $\sqrt{N\det{}'\Delta}$.

In the orthogonal complement of the closed one-cochains, $d_1^*d_1$ has determinant $(\det{}'\Delta)^3$. At every nonzero lattice frequency $p$, the differential is exterior multiplication by $(e^{ip_i}-1)_i$, giving the scalar eigenvalue $4\sum_i\sin^2(p_i/2)$ on three perpendicular link directions. There are $3(N-1)$ real variables in this Gaussian. Including the link normalization, the integral over the closed subspace contributes just its integer covolume. Hence, with $\Theta(s)=\sum_{a\in\mathbb Z}e^{-s a^2}$,
$$
       Z^{\rm raw}=(2\pi\beta)^{-3(N-1)/2}
            \frac{\sqrt N}{\det{}'\Delta}
           \prod_{i<j}\Theta\!\left(\frac{2\pi^2\beta N}{L_i^2 L_j^2}\right).
                                                                    \tag{4}
$$

## 3. The transfer and cancellation at the zero mode

Choose any axis as time. A cut records the spatial link angles $A$ and closed spatial integer faces $n$. With $d_s$ the spatial differential, the two half weights $e^{-\beta\|d_s A+2\pi n\|^2/4}$ surround the kinetic kernel
$$
   \sum_{m:\ d_s m=n'-n}
    \int \exp[-\tfrac\beta2\|A'-A-d_s a+2\pi m\|^2]\,da ,          \tag{5}
$$
where $a$ is the temporal link angle at every spatial vertex with product normalized measure and $m$ is the integer on each temporal face. This is the strip decomposition of (3), since the mixed three-cubes give exactly $d_s m=n'-n$.

Distinct magnetic classes do not mix. Within each class unfold as in §2 using $n=n^w+d_s m_n$. The solutions in (5) differ from $m_{n'}-m_n$ by closed spatial integer one-cochains. In the unfolded coordinates the kernel is a Gaussian convolution periodized by that closed lattice, averaged over translations by vertex gradients. The convolution is positive by the Euclidean Gaussian Fourier transform on the noncompact directions and its Fourier coefficients on the torus. The gradient average is a commuting orthogonal projection. Multiplication on both sides by the same half weight preserves positivity. This proves ordinary coordinate reflection positivity by cutting into reflected strips. The kernel is Hilbert–Schmidt since its squared integral is the finite two-tick partition. The two-tick cell complex here retains both oriented positive links at distinct starting sites. For clock lengths at least two, tracing powers reproduces (3).

The bulk log per lattice site is
$$
  f_\beta=-\tfrac32\log(2\pi\beta)-I_4,\qquad
  I_4=\int_{[-\pi,\pi]^4}\log\!\left(4\sum_i\sin^2(p_i/2)\right)
                       \frac{d^4p}{(2\pi)^4}.
$$
Indeed the fraction of nonzero modes of square-root eigenvalue at most $0<r<1$ is bounded by $N^{-1}[\prod_i(1+C L_i r)-1]\le C' r$. This gives uniform integrability of the log singularity for the Riemann sums. The six flux factors have log $O_\beta(1+\log N)$ by $\Theta(s)\le1+\sqrt{\pi/s}$. Thus (4) gives the claimed bulk when all lengths tend to infinity.

Let $D$ be the ticks per physical unit, $M=L_0$, $N_s=\prod_{i=1}^3L_i$, $t=M/D$, $x_i=L_i/D$. For the spatial Laplacian eigenvalues $\lambda$ put $\omega_\lambda=2\operatorname{arsinh}(\sqrt\lambda/2)$. The product over temporal frequencies of $\lambda+4\sin^2(\pi k/M)$ is $e^{M\omega_\lambda}(1-e^{-M\omega_\lambda})^2$ for $\lambda>0$, by factoring over the $M$th roots of unity. At $\lambda=0$ the product omitting zero is $M^2$.

In $Z_D=e^{-N f_\beta}Z^{\rm raw}$ this leaves a prefactor $(2\pi\beta)^{3/2}\sqrt{MN_s}/M^2$. Poisson summation on the three time-space flux factors gives the additional prefactor
$$
           \prod_{i=1}^3\left(L_i\sqrt{\frac{M}{2\pi\beta N_s}}\right)
           =N_s\big[M/(2\pi\beta N_s)\big]^{3/2}.
$$
The two factors cancel exactly. The spatial pair complementary to $i$ gives the magnetic theta factor below. The resulting identity is
$$
 \begin{aligned}
 Z_D(t,X)&=e^{t h_D(X)}
     \prod_{i=1}^3\left[\Theta\!\left(\frac{t x_i^2}{2\beta V}\right)
                   \Theta\!\left(\frac{2\pi^2\beta t x_i^2}{V}\right)\right]
     \prod_{\lambda>0}(1-e^{-M\omega_\lambda})^{-2},\\
 h_D(X)&=D\left(N_s I_4-\sum_\lambda \omega_\lambda\right).
 \end{aligned}                                                      \tag{6}
$$
In particular no normalization depending on the shape or the clock has been introduced. The two powers per nonconstant spatial mode in (6) result from the link integral and its closed subspace.

## 4. Fixed physical sizes and the continuum trace

Let the physical lengths tend to positive values as $D\to\infty$. Then
$$
                 h_D(X)\longrightarrow
      h(X)=\frac{V}{\pi^2}\sum_{n\in\mathbb Z^3\setminus\{0\}}
                       \frac{1}{(\sum_i x_i^2 n_i^2)^2}.          \tag{7}
$$
This is twice [the scalar determinant calculation, §4](WILSON_ODD_PRESSURE_TEST.md#4-uniform-reference-pressure). Here are the details of convergence. With $p_s(k)$ the one-dimensional heat kernel of the nearest-neighbor lattice Laplacian and $H_s=\sum_\lambda e^{-s\lambda}$, integrate the temporal frequency in $I_4$ first. The integral of $\log(\lambda+2-2\cos\theta)$ against normalized angle is $\omega_\lambda$, by factoring out $e^{\omega_\lambda}$ and averaging $\log|1-e^{-\omega_\lambda+i\theta}|^2$. At $\lambda=0$ use integrability at zero. The heat integral for the difference of logarithms gives
$$
          h_D=D\int_0^\infty p_s(0)
                   [H_s-N_s p_s(0)^3]\,\frac{ds}{s}.
$$
The bracket is $N_s\sum_{n\ne0}\prod_i p_s(n_iL_i)$ by periodizing the heat kernel. For $s=D^2u$ with $u>0$ fixed, $D p_s(0)\to(4\pi u)^{-1/2}$ and the bracket tends to
$$
                \frac{V}{(4\pi u)^{3/2}}\sum_{n\ne0}
                            e^{-\sum_i x_i^2 n_i^2/(4u)}.
$$
For the limits use Fourier integration for $p_s(0)$ and Gaussian Poisson summation on the limit of $H_s$. The principal spatial frequencies satisfy $D^2\lambda_n\ge c|n|^2$ on compact shape sets. For $u\ge1$ the bracket stays bounded and $D p_s(0)\le C/\sqrt u$. For $s\ge1$, $u<1$, shifting the one-dimensional Fourier contour by imaginary distance $\min(1,|k|/(4s))$ in the decaying direction gives
$$
             p_s(k)\le C s^{-1/2}
                         e^{-c\min(k^2/s,|k|)} .
$$
Indeed the cost before the Gaussian integral is $e^{2s(\cosh\eta-1)-\eta|k|}$ for this shift $\eta$. Then $D\ge1/\sqrt u$ bounds the bracket by $C u^{-3/2}e^{-c'/\sqrt u}$ after summing. For $s<1$ a nonzero period requires at least $l=\min_i L_i$ spatial jumps. The bracket is bounded by $N_s(6es/l)^l$ by the Poisson tail at rate six, so this part tends to zero. These bounds also justify the heat subtraction. Finally $\int_0^\infty u^{-3}e^{-r^2/(4u)}du=16/r^4$, giving (7).

The oscillator frequencies in (6) satisfy $D\omega_{\lambda_n}\ge c |n|$ on principal indices for compact positive lengths, and converge at fixed $n$ to $\Omega_n=2\pi(\sum_i n_i^2/x_i^2)^{1/2}$. Thus
$$
 Z(t,X)=e^{t h(X)}
   \prod_{i=1}^3\left[\Theta\!\left(\frac{t x_i^2}{2\beta V}\right)
                      \Theta\!\left(\frac{2\pi^2\beta t x_i^2}{V}\right)\right]
   \prod_{n\in\mathbb Z^3\setminus\{0\}} (1-e^{-t\Omega_n})^{-2}.    \tag{8}
$$
Convergence holds for any sequence tending to a fixed positive rectangle. This gives bounded reference pressure on compact sets of lengths. The limit retains the four-axis symmetry of (4). Every factor in (8) is invariant under common rescaling, including $t h(X)$ in the exponential.

Expand the theta sums and the two geometric series at each nonzero momentum. Absolute convergence gives a discrete positive trace with integer multiplicities. Relative to the largest exponent $h(X)$, the energies are sums of electric and magnetic squares with coefficients $x_i^2/(2\beta V)$ and $2\pi^2\beta x_i^2/V$, and oscillator energies $\Omega_n$ with two independent occupations at each $n$. Only finitely many states occur below each energy bound, and exactly one has relative energy zero. This proves the finite-box energy assertion in §1. The analogous expansion of (6) also gives the nonzero spectrum of the bulk-normalized lattice transfer. Indeed its powers agree with the expanded trace for all integer clocks $M\ge2$. Positive eigenvalues with finite sum of squares are determined with multiplicities by these powers, by taking the largest root limit, removing that term and iterating.

## 5. Optimization over all rectangular shapes and clocks

First $\log\Theta(e^u)$ is strictly convex on the real line. Set $s=e^u$ and give $a\in\mathbb Z$ weights proportional to $e^{-s a^2}$. With $\mu=\mathbb E a^2$ the second derivative is $s^2\operatorname{Var}(a^2)-s\mu$. For $s\ge\pi$, $\operatorname{Var}(a^2)\ge\mu(1-\mu)$ and
$$
       0<\mu\le2\sum_{j\ge1}j^2 e^{-s j}
                   =\frac{2q(1+q)}{(1-q)^3}<\frac14,\qquad q=e^{-s}<1/20 .
$$
Hence $s(1-\mu)>1$. For $s<\pi$ use $\Theta(s)=\sqrt{\pi/s}\,\Theta(\pi^2/s)$, which adds an affine function in $u$ and reflects the argument.

The representation of the vacuum correction in (7) gives
$$
             \frac{h(X)}{V}=\frac1{\pi^2}\int_0^\infty s
                     \left[\prod_i\Theta(s x_i^2)-1\right]\,ds .
$$
By strict convexity in the log argument, for fixed $V$ the product is minimized at $x_1=x_2=x_3=R$. This proves (1). The same comparison applies separately to each of the two products of theta factors in (8). For the oscillator product, expand its logarithm as $2\sum_{k\ge1}k^{-1}\sum_{n\ne0}e^{-kt\Omega_n}$. The identity
$$
       e^{-a\sqrt v}=\frac a{2\sqrt\pi}
             \int_0^\infty s^{-3/2}e^{-a^2/(4s)-sv}\,ds
                 \qquad(a>0,\ v\ge0)
$$
follows from the Gaussian integral. Taking $a=2\pi kt$ and $v=\sum_i n_i^2/x_i^2$ gives a positive integral of $\prod_i\Theta(s/x_i^2)-1$. The same convexity therefore proves the finite-clock minimization.

By scale invariance $Z(2m'R,2X)=Z(m'R,X)$. The function $B(m,X)=m^{-1}\log Z(mR,X)$ is nonincreasing in $m$ by positive power sums and decreases to $Rh(X)$. Therefore the left side of (2) is at least $(15/16)B(m,X)$, proving (2) and its stated infimum.

Even for shapes $X_j$ chosen anew at each scale, suppose $R_j=2^j R_0$ and every period of $(m_j R_j,X_j)$ tends to infinity. Put $B_j=B(m_j,X_j)$. The normalized pressure $B_j/R_j^4$ is bounded above by $\log Z(1,1,1,1)$ divided by the shortest period to the fourth power, by separate power-sum monotonicity and scale invariance. Thus $B_j/16^j\to0$. If $\Delta_j=B_j-B_{j+1}/16$ had $\limsup\Delta_j<(15/16)c_*$, telescoping from any sufficiently late index would give $B_j<c_*$, contrary to (1). No sign of the individual differences is needed for this assertion.

## 6. A version with strictly positive finite kernels

In (3) the distinct magnetic sectors give a reducible transfer. One can replace the hard constraint by a penalty $\lambda\|dn\|^2$ in the action and sum over all integer faces. Use $\lambda=D^8$ at resolution $D$. This variant has strictly positive kernel entries at finite cutoff and the same limiting rectangular partitions. Positivity as an operator here means positive semidefiniteness, allowing gauge null vectors.

On a spatial cut include all integer faces and add the half weights $e^{-\lambda\|d_s n\|^2/2}$. In (5) sum over all $m$ with the extra factor $e^{-\lambda\|n'-n-d_s m\|^2}$. This kinetic term is again a positive convolution followed by the commuting gauge average. More explicitly take the group of real spatial links and integer spatial faces modulo
$$
                       (2\pi m,-d_s m),\quad m\text{ integral}.
$$
The kinetic convolution is the periodization of the product Gaussian on this group before gauge averaging. Its Fourier multipliers are nonnegative. Indeed the Euclidean Gaussian transform is positive and the Fourier series of the discrete Gaussian is a positive periodic Gaussian by Poisson summation. Integration of the periodization against a quotient character unfolds to those transforms on the covering group. The gauge average acts by translations of the link coordinates by gradients, with angle periods well-defined on the quotient. The angular fundamental domain times all integer faces gives the cut measure. All terms of the periodized kernel are positive, including between different magnetic sectors.

Write $Z_\lambda^{\rm raw}$ for this modified integral. For each attainable integer defect $k=dn$, choose any $n^0$ with that defect. The sum in this sector uses $n=n^0+n^w+dm$ as in §2. Unfold the same way and translate away the curl component of $n^0$. The component perpendicular to both curls and constants supplies a factor at most one. The constant part only shifts the six integer Gaussian sums. For any $u>0$ and real shift $a$,
$$
                \sum_{j\in\mathbb Z}e^{-u(j+a)^2}\le\Theta(u)
$$
by the nonnegative Poisson coefficients. Thus the integral at fixed $k$ before its penalty is at most $Z^{\rm raw}$. Summing even over all integer three-cochains and retaining the zero defect for the lower bound gives
$$
               1\le Z_\lambda^{\rm raw}/Z^{\rm raw}
                               \le\Theta(\lambda)^{4N}.            \tag{9}
$$

The infinite-volume log per site also exists for fixed $\beta,\lambda>0$. To see this, the lower bound from $n=0$ is $e^{-C_\beta N}$. The bound $\|dA+2\pi n\|^2\ge2\pi^2\|n\|^2-\|dA\|^2$ gives an upper bound $e^{C_\beta N}$ even after inserting $e^{c_\beta\|n\|^2}$ for sufficiently small $c_\beta>0$. Jensen and translations thus give a bounded second moment at each face, uniformly in the periods. Compare a large periodic torus to independent periodic copies of a smaller rectangle that tiles it, using the same site labels for all link and face variables. Only $O(N\sum_i L_i^{-1})$ local terms change, where $L_i$ are the smaller periods. Each changed term has bounded absolute expectation in either law by the moment bound. Applying Jensen in both directions to the density ratios bounds the log-per-site difference by $C_{\beta,\lambda}\sum_i L_i^{-1}$. Compare any two rectangles through coordinatewise common multiples to get the limit.

By (9) the bulk log differs from $f_\beta$ by a number between zero and $4\log\Theta(\lambda)$. The subtracted logs therefore differ by at most $4N\log\Theta(\lambda)$ in absolute value. This tends to zero on any fixed positive physical rectangle at $\lambda=D^8$, since $N=O(D^4)$. The same estimate applies at any fixed reference. This proves convergence to (8) in the ordered limits. It asserts no uniform approximation at arbitrarily large volume before removing the mesh.

## 7. Reproduction and limitations

Run the [arithmetic checks](scripts/wilson_maxwell_obstruction.py) to reproduce the [JSON record](data/wilson_maxwell_obstruction.json). They test the integer covolume and mode counts on a small cell complex, the cancellation in (6) using every time axis on a nonsymmetric grid, the theta convexity constants, and numerical examples of (1)–(2). The determinant and pressure results use the arguments above. Numerical values do not establish the large-volume bounds.

This comparison concerns ordinary rectangular periods. It does not claim an obstruction to every possible use of nonrectangular periods, to additional nonabelian identities, or to estimates that use the prescribed Wilson trajectory. In particular no conclusion about the actual value of the Wilson dyadic differences follows.
