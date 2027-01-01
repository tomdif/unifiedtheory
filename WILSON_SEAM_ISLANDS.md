# A rare cube forces the frozen Wilson seam gap down

25 December 2026 AST · Proof for review · [Route D, Wave 50](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE50_FRUSTRATED_SEAM_AND_COUPLED_ECOVER.md) · [Route F, Wave 51](mass_gap_swarm_20261221/route_f_formal_comp/WAVE51_MECHANISM_DISCOVERY_LAB.md) · [Adjoint comparison and averaged inverse](WILSON_ADJOINT_ISLANDS.md)

## 1. A bound on the actual conditional spin measure

On a three-dimensional spatial torus of side $L$ and volume $V=L^3$ let $\sigma_x\in S^3$ be the temporal links on one cut. Freeze the spatial links on the two faces, with the orientation chosen so that the seam has energy
$$
         H=g\sum_{e=(x,y)}(1-\sigma_x\cdot O_e\sigma_y),
             \qquad O_e q=U_0(e)\, q\, U_1(e)^{-1}.
$$
Unit quaternions have the unit Euclidean round metric. Use density proportional to $e^{-H}$ against product uniform sphere measure, and count each unoriented edge once. No restriction to small fields is made on the spins. Write $\langle\cdot\rangle$ for this conditional law and
$$
       \gamma_+=\inf_{F(-\sigma)=F(\sigma),\ \mathrm{Var} F>0}
                  \frac{\sum_x\langle|\nabla_x F|^2\rangle}{\mathrm{Var} F}.
$$
The sign reversal is simultaneous. This is the gradient gap on the global sign quotient. The test functions may use the frozen links. No invariance under independent changes of sign at individual sites is asserted.

Consider the marginal of these two spatial fields under the Wilson measure at fixed finite coefficient $b$, with seam coefficient $g$ also fixed. All arguments about the random background only use a uniform finite bound on the individual plaquette coefficients and nondegenerate cells. In particular they work for the ordinary isotropic choice $b=g$ and for positive weakened seam coefficients. Define
$$
       G_3=\int_{[-\pi,\pi]^3}\frac{d^3k}{(2\pi)^3}
                    \frac{1}{2\sum_{j=1}^3 (1-\cos k_j)} .
$$

**Theorem.** If $g>4G_3$ then with probability tending to one as $L\to\infty$,
$$
       \boxed{\displaystyle
                  \gamma_+\le C_{b,g}
                          \left(\frac{\log\log V}{\log V}\right)^{1/3}.}     \tag{1}
$$
The same bound holds for the even gap of the sum of the one-site heat-bath generators, at rate one per site. Also, for every $g>0$, with probability tending to one, **every** minimizing seam configuration obeys
$$
          \lambda_{\min}(\mathrm{Hess}\,H)
             \le C_{b,g}\left(\frac{\log\log V}{\log V}\right)^{2/3}.        \tag{2}
$$
In (2) the Hessian uses the product round metric on the seam itself.

The [integer and rational calculation](scripts/wilson_seam_islands.py) in §6 gives
$1.010916526284<4G_3<1.010933925940$. This is a sufficient threshold for the argument. It makes no assertion about the exact critical point of a spin system. In particular (1) applies at $1.05,1.20,1.50$ and $2.30$. It rules out a positive lower bound uniform in spatial volume with high probability for this frozen Poincaré criterion, including in the globally even sector. It also rules out the corresponding uniform logarithmic Sobolev inequality by linearizing at a constant.

Neither (1) nor (2) is a statement of a vanishing physical mass. The slow test is allowed to seek a rare location after freezing the background. There is no conclusion here about a local observable at a prescribed site, a coupled update of the background, or the Wilson time transfer. The limit $b\to\infty$ with $\log V$ proportional to $b$ is also distinct.

## 2. Two deterministic consequences of one nearly flat patch

Suppose that on **internal** edges of a cube of even side $R$,
$$
                              \|O_e-I\|\le R^{-2}.                        \tag{3}
$$
The estimates below are uniform over every other transport. For the Hessian use a fixed real skew orthogonal $4$ by $4$ matrix $A$ with $A^2=-I$. Choose $0\le f_x\le1$ supported a positive fraction of $R$ inside the cube, one on a central subcube and with edge differences bounded by $C/R$. The curve $\sigma_x(t)=\exp(t f_x A)\sigma_x$ is geodesic with squared speed $\sum f_x^2\ge cR^3$. On a flat edge the second derivative of the energy is bounded above by $g(f_x-f_y)^2$. On a perturbed edge the additional second derivative has absolute value at most $g\|O_e-I\|(|f_x|+|f_y|)^2$, by twice differentiating the two factors. Only internal edges of the patch contribute. The Rayleigh quotient is at most $Cg/R^2$ at every configuration. At a minimum the Hessian is nonnegative, proving the deterministic bound for (2).

For the **positive temperature** result it suffices to assume $\|O_e-I\|\le R^{-1}$ internally. We prove the following for $g>4G_3$ and all sufficiently large $R$.

* There is an interior rectangular box $D$ of side lengths between $r$ and $2r$, where $r=\lfloor a_g\sqrt R\rfloor$ with fixed $a_g>0$, at distance at least $2r$ from the exterior, such that
$$
        M=|D|^{-1}\sum_{x\in D}\sigma_x,\qquad
                         \langle |M|^2\rangle\ge c_g>0 .                 \tag{4}
$$
* Even if exterior spins fix a preferred axis for $M$, an even quadratic function of $M$ has gap quotient at most $C_g/r^2$.

The first step uses a periodic reference measure only for the estimate inside the cube. The second uses integration by parts in the actual full conditional spin measure.

## 3. A projected infrared estimate with an exponential tail

Temporarily give the cube its own periodic boundary and set all its transports to identity. Denote this law by $\langle\cdot\rangle_0$, and its scalar graph Laplacian by $\mathcal L$. Put $N=R^3$. For real vector arrays $h$ consider
$$
       Z(h)=\int \exp\!\left(-\tfrac g2\sum_{(x,y)}
                     |(\sigma_x-h_x)-(\sigma_y-h_y)|^2\right)d\sigma .
$$
Here $d\sigma$ is product probability. Then $Z(h)\le Z(0)$. For completeness fix the mean of $h$ to zero. A maximum exists by continuity and vanishing at infinity on this finite-dimensional space. Among all maximizers take one with the fewest edges with unequal endpoint values. Reflect across two opposite parallel bond planes, splitting the even torus into equal halves. Each crossing kernel $e^{-g|a-b|^2/2}$ is positive definite on shifted vectors by its Gaussian Fourier representation. Integrating the two halves and applying Cauchy–Schwarz for the tensor product of crossing kernels gives
$Z(h)^2\le Z(h_L)Z(h_R)$, where the new fields repeat the left or right half by reflection. Both must also maximize, with recentering if necessary. The average number of unequal edges in these two fields is the original count minus the unequal crossing edges, since reflected copies agree across the planes. Any unequal edge could be crossed. Hence the minimum count is zero.

Expanding the square and solving $g\mathcal L h=v$ on mean-zero arrays gives
$$
         \langle e^{(v,\sigma)}\rangle_0
                     \le \exp((v,\mathcal L^+ v)/(2g)),\qquad \sum_x v_x=0.   \tag{5}
$$
Here $+$ denotes the inverse on the orthogonal complement of constants, extended by zero. All site matrices act on each of the four components. Partition the cube into rectangular boxes of side lengths between $r$ and $2r$ by partitioning each axis. Let $P$ subtract the mean separately in each box. Then
$$
       K=P\mathcal L^+P/g,\qquad
       \operatorname{Tr}K\le 4NG_R/g,\qquad \|K\|\le C r^2/g,\qquad
       G_R=N^{-1}\sum_{k\ne0}\frac1{2\sum_j(1-\cos k_j)} .                 \tag{6}
$$
The momenta are those of the periodic cube. The trace bound follows from the projection. The norm bound follows from $\|P f\|^2\le C r^2(f,\mathcal L f)$ by the ordinary box Poincaré bound (telescope on each axis and decompose variance). Apply this to $(\mathcal L^+)^{1/2}f$ and square the operator norm. Also $G_R\to G_3$. The contribution from $0<|k|\le h$ is at most $C h$ uniformly by the quadratic lower bound on the symbol and counting lattice shells, and the complementary Riemann sums converge.

Linearize the square with an independent standard Gaussian vector $Z$ using the source $\sqrt{2t}\,PZ$ in (5). For $2t\|K\|<1$,
$$
    \langle e^{t\|P\sigma\|^2}\rangle_0
       \le\det(I-2tK)^{-1/2}
       \le \exp\left(\frac{t\operatorname{Tr}K}{1-2t\|K\|}\right).
$$
Since $4G_3/g<1$, choose $\delta>0$ and then $\epsilon>0$ so that for $t=\epsilon g/r^2$ the last exponent is at most $tN(1-2\delta)$ for all sufficiently large $R$. Consequently
$$
           \Pr_0\{\|P\sigma\|^2\ge (1-\delta)N\}
                          \le e^{-c_g R^3/r^2}.                         \tag{7}
$$
The box projection in this argument is important. Removing only the constant on the full cube would incur $R^2$ in the norm bound, too costly for arbitrary boundary conditions.

## 4. Arbitrary exterior and an even test

Condition on arbitrary spins outside the cube. The internal change of energy from the reference costs at most $3gR^3/R$, and both the deleted wrap bonds and the added exterior bonds cost at most $C gR^2$. Thus the normalized conditional probability of any event in the cube is at most $e^{C gR^2}$ times its reference probability. Choose $a_g>0$ small enough that (7) after comparison is bounded by $e^{-c'_g R^2}$. This bound persists on integrating the exterior. As the spins have length one,
$$
              N-\|P\sigma\|^2=\sum_D |D|\,|\bar\sigma_D|^2 .
$$
The boxes within $2r$ of the patch boundary occupy at most $C rR^2$ sites. Dropping them in expectation and averaging the rest proves (4), for example with $c_g=\delta/2$. The chosen box depends only on the frozen data, not on the sampled spins.

Write $Q=M M^t-|M|^2 I/4$. It is even and
$\langle\|Q\|_F^2\rangle=\tfrac34\langle |M|^4\rangle\ge 3c_g^2/4$.
Each entry has sum of squared site gradients at most $C/|D|$. If the sum of the entry variances is at least $3c_g^2/8$, one entry gives a quotient at most $C_g/r^3$.

Otherwise $\|\langle Q\rangle\|_F^2\ge 3c_g^2/8$. By tracelessness, the largest and smallest eigenvalues of $\langle M M^t\rangle$ differ by at least a positive constant depending only on $g$. Let $u,v$ be corresponding orthonormal eigenvectors and put
$$
              F=(u\cdot M)(v\cdot M),\qquad A=v u^t-u v^t .
$$
This $A$ is skew with norm one. Let $f$ be one on $D$, decrease to zero within distance $r$ with differences at most $C/r$, and vanish elsewhere. Write $X$ for the derivative under $\sigma_x\mapsto e^{t f_x A}\sigma_x$. It preserves product Haar volume. Now
$$
       \langle X F\rangle
           =\langle(u\cdot M)^2-(v\cdot M)^2\rangle\ge c'_g>0 .
$$
By integration by parts, $\langle XH\rangle=0$,
$\langle X F\rangle=\operatorname{Cov}(F,XH)$, and
$\langle(XH)^2\rangle=\langle X^2H\rangle$.
The relative rotation on a flat edge again depends only on $f_x-f_y$. The second derivative error on each touched edge is at most $4g/R$. All touched edges are internal and number at most $C r^3$. Thus
$$
       \langle(XH)^2\rangle\le Cg (r+r^3/R)\le C_g r .
$$
The derivative along this flow, rather than a geodesic Hessian, is used in this step. Cauchy–Schwarz now gives $\operatorname{Var} F\ge c''_g/r$, while $\sum_x |\nabla_x F|^2\le C/|D|$. This proves the quotient bound $C_g/r^2\le C'_g/R$. For the heat-bath form, in both cases the oscillation at each site in $D$ is at most $C/|D|$, zero elsewhere. The sum of the expected one-site conditional variances obeys the same upper bound as the gradient form.

## 5. Frequency in a Wilson background

A unit quaternion has probability at least $c\,u^3$ to lie within chord $u\le1$ of identity under normalized Haar. Given all other links, each Wilson link density is bounded below by $e^{-12\max(b,g)}$ times Haar in the stated setup, from its six incident plaquette terms. Other bounded coefficients can be included in the maximum. Force the links on both spatial faces of the cube to lie within chord $1/(2R^2)$ of identity on internal edges. This implies (3) by the triangle inequality and isometries of multiplication. There are at most $6R^3$ such links. Successive conditioning, still in the full Wilson law, gives a conditional lower bound
$$
          p_R=\exp(-C R^3(1+\max(b,g)+\log R))
$$
uniform outside these links. Integrating out any omitted variables keeps the bound. There are at least $c V/R^3$ cubes with disjoint tested links. The probability that none works is at most $\exp(-c V p_R/R^3)$ by successive conditioning without independence. Take the largest even $R$ below $a(\log V/\log\log V)^{1/3}$ with $a>0$ small. At fixed $b,g$ the failure probability tends to zero. This proves (1) and (2) on the same event.

## 6. A rational enclosure for the sufficient threshold

Let $\phi(k)=\sum_j\cos(k_j)/3$. By the symmetry taking $\phi$ to $-\phi$, and monotone convergence for even powers,
$$
      4G_3=\tfrac23\sum_{n\ge0}p_{2n},\qquad
      p_{2n}=\int\phi(k)^{2n}\frac{d^3k}{(2\pi)^3}
            =\frac{\binom{2n}{n}}{36^n}
                  \sum_{i=0}^n\binom ni^2\binom{2i}i .
$$
For the last equality count the walks with equal positive and negative steps on each axis, combining two axes by Vandermonde. For $A=3\sqrt3/(4\pi^{3/2})$ and $n\ge2$,
$$
       A n^{-3/2}(1-2/n)\le p_{2n}
            \le A n^{-3/2}(1+2/n)+2(7/8)^{2n}.                        \tag{8}
$$
Indeed double the integral on $\phi\ge0$. For $s=|k|$ and $s^2\le3$, $\phi\ge 1-s^2/6$. Using $\log(1-x)\ge -x-x^2$ up to $x=1/2$ gives the lower integrand
$e^{-ns^2/3}(1-ns^4/18)$, nonpositive outside that ball for $n\ge2$. Integrate this over all of $\mathbb R^3$ with the doubled normalization. For $s\le1$, Taylor gives
$\log\phi\le -s^2/6+s^4/72$.
Hence on that ball
$$
           \phi^{2n}\le e^{-ns^2/3}
                         +(ns^4/36)e^{-11ns^2/36}.
$$
For $s>1$ in the positive half, $\sum(1-\cos k_j)\ge 11/24$ by the fourth-order bound if all $|k_j|\le1$, or by a single component otherwise. Thus $\phi<7/8$. The doubled full-space Gaussian integral of $e^{-ns^2/3}$ is $A n^{-3/2}$, with normalized fourth radial moment $135/(4n^2)$. The two relative corrections have coefficients $135/72$ and $(135/144)(12/11)^{7/2}$, both below two. This proves (8).

The [replay](scripts/wilson_seam_islands.py) sums exactly through $n=1024$. For $n>N$ use the integral bounds $2/\sqrt{N+1}$ and $2/\sqrt N$ on the sum of $n^{-3/2}$, the upper bound $2/(3N^{3/2})$ on the sum of $n^{-5/2}$, and the geometric remainder. Square roots use integer enclosures and $\pi$ uses alternating arctangent bounds in Machin's identity. The [outward-rounded results](data/wilson_seam_islands.json) check the interval in §1.

## 7. Scope of a replacement argument

An averaged estimate for propagation between prescribed sites could tolerate the exceptional cubes. In particular the proof does not obstruct the [averaged linear inverse](WILSON_ADJOINT_ISLANDS.md). A transfer from that estimate to spin covariance would have to control the signed nonlinear terms. An argument comparing a volume-wide seam gap to the minimum mode of a typical small cell would miss the tests above.
