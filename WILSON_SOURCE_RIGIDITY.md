# The borderline source response and the scalar Wilson signal

[Two source integrals](WILSON_SOURCE_UPPER.md) · [Band rigidity](WILSON_BAND_RIGIDITY.md) · [Momentum estimate](WILSON_MOMENTUM_UPPER.md) · [Exact checks](scripts/wilson_source_rigidity.py) · [Record](data/wilson_source_rigidity.json)

The [source test](WILSON_SOURCE_UPPER.md#3-which-source-responses-exclude-the-signal) leaves open a response comparable to $|h|^{4/3}$ with a large finite prefactor. Here the same four transfers that give the scalar scaling limit exclude **every finite prefactor** if the scalar coefficient is positive. It suffices to use one growing sequence of even-sided cubes. The method uses higher moments of block sums. It does not estimate the source response of the interacting Wilson measure from above.

## 1. Result

Use the ordinary isotropic Wilson setting and the ordered limits of the [band bound](WILSON_BAND_UPPER.md). Center a real uniformly bounded reading $F$ in a cube of physical side $a$, even under the four midplane reflections. Fix one common limiting extraction. Put $b=2a$, $Y_z=\tau_{bz}F$ on $\mathbb Z^4$, with matching integer spacings at each cutoff. Take a further extraction for the joint laws on this countable grid. This is possible by boundedness. In the rest of the proof expectations are in this limiting stationary law. For $L\ge1$ an integer write
$$
 W_L=\sum_{z\in\{0,\ldots,L-1\}^4}Y_z,\qquad
 p_L(h)=L^{-4}\log(\mathbb E e^{h W_L}\,\mathbb E e^{-h W_L}).
$$
An ordered upper limit at fixed $L,h$ along the original extraction is also an upper bound on this expression. Throughout the argument these fixed tests precede the growing-block limit.

With $C$ as in (1) of [band rigidity](WILSON_BAND_RIGIDITY.md), put
$$
 d=\frac{C}{4\pi^2 b^2},\qquad Q=[0,1)^4,\qquad
 \kappa=\int_{Q\times Q}\frac{d^4x\,d^4y}{|x-y|_2^2}.
$$
For every real sequence $\lambda_N\to\lambda$,
$$
 \boxed{\displaystyle
 \liminf_{\substack{N\to\infty\\ N\ \mathrm{even}}}
       N^4 p_N(\lambda_N N^{-3})\ \ge\ d\kappa\lambda^2 .}         \tag{1a}
$$
Consequently for any $h\to0$ and even $L=L(h)$ with $L^3|h|\to\infty$,
$$
 \boxed{\displaystyle
 C>0\quad\Longrightarrow\quad
        \lim_{h\to0}\frac{p_L(h)}{|h|^{4/3}}=+\infty.}            \tag{1b}
$$
The same holds for any common envelope, including the thermodynamic one under the [tiling hypotheses](WILSON_SOURCE_UPPER.md#2-two-source-integrals). These conclusions apply to the all-even part of an arbitrary real bounded reading, which has the same quadratic coefficient as the original one. The geometric constant satisfies $\kappa>13/5$ by the finite check in §6.

**Controlling smaller cubes.** For either choice of source sign and a fixed cross section, let $A(l)$ be the log expectation of the exponential for a rectangular grid block of length $l$ in the remaining direction. Then $A(0)=0$, $A(l)\ge0$ by centering, and reflection Cauchy–Schwarz gives
$$
              2A(m+n)\le A(2m)+A(2n)
                \quad(m,n\text{ nonnegative integers}).
$$
Reflect in the seam between the first $m$ layers and the remaining $n$. The reflected mark is unchanged by its parity. For example, round the supporting side to an even tick count $a_D$ and use step $2a_D$. With centers on tick planes, the seam midway between centers is a tick plane at least $a_D/2$ ticks away from each support. Take the ambient period large enough that the opposite reflection plane misses the fixed blocks. The ordinary positive Wilson transfer gives the two reflected squares at this seam, with the orientation reversals on links. This works also for the empty factor when $m$ or $n$ is zero. This argument is on fixed finite blocks in the limiting grid law and needs no tiling of the ambient torus. Taking $m=k-1,n=k+1$ gives convexity on the even integers. Taking $m=k,n=k+1$ puts odd lengths below the neighboring chord. Thus $A(l)\le(l/N) A(N)$ for every even $N$ and $0\le l\le N$. Apply in all four coordinates to get
$$
          p_l(h)\le p_N(h)\quad(1\le l\le N,\ N\text{ even}).      \tag{2}
$$

**A sequence with bounded response.** It suffices for (1a) to consider $\lambda\ne0$ and a subsequence $N=N_j$ on which $N^4p_N(\lambda_N N^{-3})\le K$. Otherwise use nonnegativity or an infinite lower limit. Put $h_j=\lambda_N N^{-3}$. Both individual log expectations are nonnegative, so on every subcube of side $l\le N$,
$$
             \mathbb E e^{\pm h_j W_l}\le \exp(K(l/N)^4).
$$
In particular $\mathbb E W_N^2=O(N^6)$. A static mass $m$ contributes $m N^8+o(N^8)$ to this variance, since $\mathbb E[Y_0Y_z]\to m$ at infinity by the four transfer representations. Hence $m=0$.

Define the smeared variables for smooth compactly supported tests in grid coordinates by
$$
                  X_j(f)=N_j^{-3}\sum_z f(z/N_j)Y_z .
$$
The two-point result of [band rigidity, §5](WILSON_BAND_RIGIDITY.md#5-returning-to-positive-energy) gives
$$
 \mathbb E X_j(f)X_j(g)\ \longrightarrow\
 d\,K_0(f,g),\quad
 K_0(f,g)=\int \frac{f(x)g(y)}{|x-y|_2^2}\,d^4x\,d^4y .           \tag{3}
$$
Indeed $N^2\mathbb E[Y_0Y_z]$ at $z/N\to x\ne0$ tends to $d/|x|_2^2$, and $|\mathbb E[Y_0Y_z]|\lesssim(1+|z|_2)^{-2}$ by the quadratic band estimate. The diagonal region of relative radius $\delta$ therefore costs $O(\delta^2+N^{-2})$ in the sums.

## 2. From cube sums to smooth tests

The response estimate at this one source magnitude gives all fixed moments on bounded sets. Write $X_j(D)=N^{-3}\sum_{z\in D}Y_z$ for a finite grid rectangle $D$. For sides at most $N$, applying the chord estimate before (2) in each direction gives
$$
        \mathbb E e^{\pm\lambda_N X_j(D)}
                  \le\exp(K\,\#D/N^4).
$$
Thus $\|X_j(D)\|_p$ is uniformly bounded for each $1\le p<\infty$, since $|\lambda_N|$ is bounded below for large $j$. For sides up to $B N$ partition into at most $\lceil B\rceil^4$ such rectangles and use the triangle inequality. There is no dependence on the location of $D$.

For a smooth test $f$ supported in any cube of radius $0<r\le B$, it follows that
$$
 \|X_j(f)\|_p\le C_{B,p}\,r^4\|\partial_1\partial_2\partial_3\partial_4 f\|_\infty.       \tag{4}
$$
Indeed, take a grid box $D$ enclosing the support with at most $(2B+3)N$ sites per side. Put $D_w=\{z\in D:z_i\le w_i\text{ for all }i\}$. Summation by parts in the four coordinates gives
$$
 X_j(f)=\sum_{w\in D} X_j(D_w)
          \int_{w/N+[0,1/N]^4}\partial_1\partial_2\partial_3\partial_4 f(x)\,d^4x .   \tag{5}
$$
To check the identity, fix $z$ and sum over $w\ge z$. Integrating the derivative towards the upper faces in all four variables returns $f(z/N)$, since the test vanishes beyond those faces. The cells have disjoint interiors, so the sum of the absolute coefficients is bounded by the $L^1$ norm of the mixed derivative. This proves (4). Constants can depend on $K$ and $\lambda$.

By the covariance bound, for tests supported in cubes of radius $1/N\le r\le1$ with $\max_{0\le l\le4}r^l\|\nabla^l f\|_\infty\le1$,
$$
       \|X_j(f)\|_2\lesssim r^3,\qquad
       \|X_j(f)\|_{9/4}\lesssim r^{13/5}.                        \tag{6}
$$
The first estimate sums $(1+|z|_2)^{-2}$ through radius $O(rN)$ in four dimensions. For the second interpolate the first with (4) at $p=12$, with weight $13/15$ on $L^2$.

Within the chosen sequence of even sides, extract a single further subsequence on which every fixed joint moment of smooth compactly supported tests converges. All subsequent statements about these moments use this same subsequence. Denote the resulting symmetric distributions by $M_n$. For clarity, Hölder and (4) give a uniform product bound by the order-four seminorms on each fixed compact. Use countable dense tests on an exhaustion by compact cubes and diagonalize over all finite tuples and all orders. Multilinearity and the product bounds then give convergence on all products, including tests varying with the index and converging in the order-four seminorm on a common compact. These functionals define distributions on the product space. One can expand a compactly supported smooth function inside a larger product cube in its rapidly decreasing Fourier series and multiply the factors by smooth cutoffs equal to one on the original support. The product bounds justify summation and continuity. In particular, (6) gives the useful bound
$$
 |M_n(f_1,\ldots,f_n)|\lesssim r^{26/5}                          \tag{7}
$$
when two tests are normalized as in (6) on cubes of radius $r\le1$ and the other tests have fixed bounded seminorms and supports. Use Hölder with $9/4$ for each small test, leaving $1/9$ for the others. Take $j\to\infty$ at each fixed $r$.

## 3. Harmonicity away from collisions

We show $\Delta_{x_i} M_n=0$ wherever all $n$ points are distinct, for every $i$. The two ingredients are ordinary reflection positivity and transverse translations of two separated groups. We include the continuation step because a specified point can be inside the box spanned by all the others.

**An extreme point.** First suppose a test $f_i$ is separated from all the others by a coordinate plane. Reflect in a grid plane near it, with strict separation. By reflection Cauchy–Schwarz, the mixed moment having $X_j(\Delta f_i)$ at this point is bounded in absolute value by
$$
  \left(\mathbb E[(\theta X_j(\Delta f_i))X_j(\Delta f_i)]\right)^{1/2}
                  \left\|\prod_{k\ne i}X_j(f_k)\right\|_2 .
$$
Grid reflections act as reflections of the sites of $Y$ by the assumed parities. The second factor is bounded by (4). The first tends to zero by (3), since the kernel $|x-y|_2^{-2}$ is harmonic in either variable off the diagonal. The grid plane can approach a fixed separating plane since (4) also controls tests translated by vanishing distances.

**Moving groups.** Suppose two groups of test supports are separated along one axis with gap $\delta>0$. Translate one entire group along a different axis by a real distance $s$. The limiting joint moment is real analytic in $s$. The same is true with $\Delta f_i$ in any one position.

Here are the transfer details. For each fixed $j$ the two group products $A,B$ are bounded local grid readings. The bound on their sup norms may depend on $j$. In the separating direction enclose the two groups in rows of equal width by padding on the outer sides. Their free gap $g_j$ in physical units is at least $bN_j\delta-O(1)$. Use the reflected first mark to prepare the vector for an ordinary product. The cross spectral measure at zero gap has total variation at most $\|A\|_2\|B\|_2$ on finite energies, by Cauchy–Schwarz on matrix entries with the common outer thermal weight. The same comparison on every spectral set gives support in $E\ge |p|$ for the chosen transverse momentum $p$ by the [momentum estimate](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes) for both self measures. The ordered limits for these readings are taken at fixed $j$. One can refine the extraction for them without changing any grid moments. Positive free gap removes the high tail, as in [the band proof](WILSON_BAND_UPPER.md#2-a-filter-with-two-transfer-readings).

Thus the correlations at $N_j s\in\mathbb Z$ admit interpolation by integrating $e^{-g_j E+i bN_j s p}$ against this cross measure. The interpolation is holomorphic and bounded by $\|A\|_2\|B\|_2$ on $|\Im s|<\delta/2$ for large $j$. The norm bound is uniform by (4) and Hölder. Take a normal family limit. On the real line it agrees with the translated limiting moment by taking nearest grid shifts, using (4) for the error in the smooth tests. This proves the asserted analyticity. In particular, an identity on any open interval of shifts extends to every real shift.

**A general point.** Work with small test neighborhoods of a fixed configuration. First suppose the $i$th point has first coordinate distinct from every other first coordinate. The points to its left form one group and those to its right another. Each of these groups is separated in the first coordinate from its complement. Translate each nonempty group far down the second coordinate. The $i$th point is now extreme, so the moment with $\Delta f_i$ vanishes on an open range of both shifts. Continue back one shift at a time. Separation in the first coordinate persists throughout.

To remove ties in the first coordinate, use small translations in that coordinate of groups separated in coordinates two, three or four. For each such separating coordinate take the groups strictly above and strictly below the $i$th value, omitting empty groups. For small enough test neighborhoods each group is separated from its complement in that coordinate, even if several points have identical values. Each point tied with $i$ in the first coordinate belongs to at least one of the translated groups. Hence generic small shifts break all ties with $i$, on an open box of parameters after shrinking the neighborhoods. All separating coordinates are unchanged. Apply the previous conclusion there and continue each shift back to zero. This proves the distributional assertion locally by product tests. Summing the Laplacians gives elliptic regularity, so $M_n$ is a smooth function off the pair diagonals, harmonic separately in every point.

## 4. The possible singularities and the full moments

Two consequences of (3), (4) and (7) are useful.

* With the other points in fixed separated compact neighborhoods, the function is $O(r^{-14/5})$ as the distance $r$ between two points away from those neighborhoods tends to zero. In fact use smooth radial probability averages in disjoint balls of radius $r/4$ at these two points and fixed small balls at the rest. Each average reproduces the value by harmonicity. Normalizing the two small tests costs $O(r^{-8})$, while (7) saves $r^{26/5}$.
* In any one variable tending to infinity the function tends to zero, locally uniformly in the other distinct points. Average that variable in a ball of radius $R$ proportional to its distance from the origin, keeping the other averaging balls fixed and disjoint. In the limit its normalized average has $L^2$ norm $O(R^{-1})$ by (3) and scaling. The product of the other averages has bounded $L^2$ norm by (4). Apply Cauchy–Schwarz.

Fix $x_2,\ldots,x_n$ distinct. A harmonic function in four dimensions near an isolated point with growth $O(r^{-14/5})$ has only a possible multiple of $r^{-2}$ in its singular part. Indeed, for a spherical harmonic of degree $l$, the radial solutions are $r^l,r^{-2-l}$. The bound rules out every negative power for $l\ge1$. After subtracting the degree-zero singularity, the harmonic extension from a surrounding sphere has the same spherical coefficients on every smaller sphere. Subtract all such singular terms in the first variable. The remaining entire harmonic function vanishes at infinity, so
$$
 M_n(x_1,\ldots,x_n)
       =\sum_{k=2}^n |x_1-x_k|_2^{-2} A_k(x_2,\ldots,x_n).         \tag{8}
$$
The coefficient $A_k$ is smooth. Locally one may obtain it by subtracting the averages of $M_n$ in $x_1$ on two concentric spheres centered at $x_k$ isolating that singularity and dividing by the difference of their inverse squared radii.

Apply $\Delta_{x_k}$ to (8) as $x_1$ approaches $x_k$. The term involving $\nabla_{x_k} A_k$ has order $|x_1-x_k|_2^{-3}$ with directional coefficient proportional to the corresponding component of the gradient. Every other term is $O(|x_1-x_k|_2^{-2})$ or bounded. Hence $\nabla_{x_k}A_k=0$. Connectedness of the punctured space shows this coefficient depends only on the other $n-2$ points. It inherits separate harmonicity, the same pair singularity bound and one-variable decay there. To see all three properties, fix the eliminated center away from the other points and use the two sphere averages just described. For a collision choose the center away from the collision region. For a point tending to infinity keep the center fixed.

Iterate (8). One remaining variable gives zero by harmonicity and decay. For even order the coefficients are constants, equal for every pairing by symmetry and uniqueness of the successive singular coefficients. Off the diagonals we therefore have
$$
 M_{2m}=a_{2m}\sum_{\text{pairings }\pi}
                \prod_{\{i,k\}\in\pi}|x_i-x_k|_2^{-2},
 \qquad M_{2m+1}=0,\qquad a_2=d.                                  \tag{9}
$$
The right sides define locally integrable functions because each variable is in only one pair.

**Contact terms.** Equality holds as distributions on the entire product space. For the difference, (7) still holds. Indeed on its right-hand model two small tests paired together cost $O(r^6)$ by (3), and small tests paired separately cost at most $O(r^3)$ each by kernel Cauchy–Schwarz. Induct downwards on the number of distinct points at a configuration where the difference could be supported. It already vanishes when all are distinct. Near a configuration with $k<n$ distinct points take disjoint neighborhoods of these $k$ clusters. On this product of neighborhoods the support can only have coincidences within each whole cluster, since splitting any cluster would give more than $k$ distinct points. In particular it is contained in $x_i=x_l$ for some pair in a nonsingleton cluster.

Test on a product of fixed smooth functions there. Insert the multiplier $\sum_\alpha \chi_\alpha(x_i)\psi_\alpha(x_l)$, equal to one near this diagonal on the support of the test. Here $\chi_\alpha$ form a smooth partition at scale $r$ in a bounded region, and $\psi_\alpha$ are one on slightly enlarged supports, still of size $O(r)$. Both have derivatives of order $j$ bounded by $O_j(r^{-j})$. There are $O(r^{-4})$ terms. By (7) the total is $O(r^{6/5})$ and tends to zero. This proves the induction, including at the full diagonal.

## 5. Positivity and the source lower bound

No ergodicity assumption for the higher moments is required. In fact
$$
                              a_{2m}\ge d^m.                      \tag{10}
$$
Take $l$ real smooth compactly supported tests orthonormal under $K_0$. They exist for every $l$, since this kernel has strictly positive Fourier density proportional to $|k|_2^{-2}$. Apply Jensen to the $m$th moment of $l^{-1}\sum_{i=1}^l X_j(f_i)^2$, then take $j\to\infty$. Its first moment tends to $d$. In the expansion of its $m$th moment the tuples of distinct indices each give $a_{2m}$ by (9). The other tuples have relative frequency $O_m(1/l)$ and bounded contribution for fixed $m$, since every paired inner product is zero or one. Sending $l$ to infinity proves (10).

Take smooth compactly supported probability densities $\rho_\delta$ supported within distance $\delta$ of zero and let $f_\delta=\rho_\delta*\mathbf1_Q$. The variable $X_j(f_\delta)$ is an average over translates of cube sums of side $N_j$ multiplied by $N_j^{-3}$. The half-open convention counts exactly that number of grid sites along each edge. Jensen gives
$$
            \mathbb E e^{\pm h_j W_N}
               \ge\mathbb E e^{\pm\lambda_N X_j(f_\delta)}.
$$
For real $x$ each odd-degree Taylor polynomial of $e^x$ at zero is a lower bound. Take expectations for each fixed polynomial and then let $j\to\infty$. The odd terms vanish by (9). Increasing the degree and using (10) gives
$$
 \begin{aligned}
 \liminf_j\mathbb E e^{\pm h_j W_N}
 &\ge\sum_{m\ge0}\frac{(2m-1)!!}{(2m)!}
                     \lambda^{2m}d^m K_0(f_\delta,f_\delta)^m\\
 &=\exp\!\left(\tfrac12 d\lambda^2 K_0(f_\delta,f_\delta)\right).
 \end{aligned}
$$
The zeroth term is one. Send $\delta\downarrow0$ using local integrability of the kernel, so $K_0(f_\delta,f_\delta)\to\kappa$. Multiplying the two bounds proves (1a) since the initial sequence could realize any finite lower limit of the log product.

Finally fix any $\lambda>0$ and choose an even $N$ nearest $(\lambda/|h|)^{1/3}$. For small $|h|$ we have $N\le L(h)$ and $|h|N^3\to\lambda$. By (2) and (1a),
$$
 \liminf_{h\to0}\frac{p_L(h)}{|h|^{4/3}}\ge d\kappa\lambda^{2/3}.
$$
Let $\lambda$ increase without bound to get (1b). Thus a bounded ratio along even one such sequence forces $C=0$. It also forces $m=0$ by the same reduction at $\lambda=1$ and the variance argument in §1.

## 6. Finite checks and scope

For $\kappa$, let $X=|x-y|_2^2$ for independent uniform points in $Q$. Use $1/X\ge2P(X)-XP(X)^2$, by completing a square. Take the polynomial $100P$ with coefficients in ascending order
$$
 (2728,-23036,89888,-191704,243037,-190525,92951,-27396,4454,-306).
$$
Each of the four independent squared coordinate differences has moment of order $j$ equal to $2/((2j+1)(2j+2))$ by direct integration. Convolving these moment lists by the binomial theorem through degree 19 gives
$$
 \mathbb E[2P(X)-XP(X)^2]
    =\frac{359429003296415153946773}{137403082998342098437500}
    >\frac{13}5 .
$$
The [replay](scripts/wilson_source_rigidity.py) also checks finite convexity identities, four-dimensional summation by parts, the collision exponents and the orthogonal pairing counts. It does not certify the transfer and analytic limit arguments.

For a surviving quadratic term the opposite-source response must exceed **every** constant multiple of $|h|^{4/3}$ at sufficiently weak source, with the threshold allowed to depend on the multiple. The result allows an arbitrarily slow divergence of the ratio. It gives no general upper bound on that response. Even eliminating this scalar coefficient for every local reading would still allow a smaller positive spectral tail reaching zero. A mass gap needs an interval with no such weight for a generating family.
