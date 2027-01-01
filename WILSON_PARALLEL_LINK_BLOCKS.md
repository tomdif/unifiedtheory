# Conditional relaxation of up to seven parallel Wilson links

30 December 2026 (New York) · Analytic proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Physical response question](WILSON_SHRINKING_BALL.md) · [Face bound](WILSON_FACE_LAPLACE_ORDER.md)

## 1. Results

Take an ordinary four-dimensional periodic $SU(2)$ Wilson torus of periods at least eight, with half-trace coefficient $b\ge0$. Free one positive link and $m$ of its six parallel translates by one transverse step, $1\le m\le6$. Call these the center and the leaves. Hold every other link fixed. Write $\omega$ for this exterior, $P_i$ for conditional averaging in one free link, $Q_i=1-P_i$. Define the gap $\lambda(\omega)$ by
$$
    \lambda(\omega)=\inf_{\operatorname{Var}_\omega h>0}
        \frac{\sum_i\|Q_i h\|_{2,\omega}^2}{\operatorname{Var}_\omega h},
      \qquad M(\omega)=1/\lambda(\omega).
$$
The infimum is over all square-integrable readings. There is no gauge or regularity restriction. This is a gap for single-link conditional updates in a fixed block.

The proposed results are as follows.

* For $m\le2$, **every** exterior satisfies $M\le C(1+b)$. At $m=1$ one may use $2(1+64b)$.
* For $m=3$ there are actual fixed Wilson exteriors with $\lambda\le C b^6 e^{-3b/25}$ for $b\ge1$. Thus a uniform polynomial comparison already fails for four free links in this family.
* Under the actual marginal of the exterior, uniformly in the periods and placement, for $q>0$,
$$
    \boxed{\displaystyle
      \sup_{b\ge0}\mathbb E M^q<\infty,\qquad
      \lim_{b\to\infty}\mathbb E
         \left|M-\frac1{1-\sqrt m/6}\right|^q=0,
      \qquad
      \begin{cases}
         q<\infty & (m=1,2),\\
         q<24/(m-2) & (3\le m\le6).
      \end{cases}}                                                   \tag{1}
$$
In particular all orders below six are available for the full seven-link block. No optimality of the moment range is claimed. These assertions need no continuum assumptions. The probability estimate uses the earlier simultaneous face bound. The [path and network extension](WILSON_CONNECTED_LINK_CHAINS.md) uses the three-link result below. The [full shrinking-ball test](WILSON_SHRINKING_BALL.md#3-a-sufficient-test-with-equal-mean-link-energies) remains open.

In unit-quaternion coordinates the conditional density is proportional to $\exp(bF)$, where
$$
       F=A\cdot U+\sum_{j=1}^m (B_j+U)\cdot V_j,\qquad
       U,V_j\in S^3,\qquad |A|\le6-m,\quad |B_j|\le5 .               \tag{2}
$$
Indeed each common plaquette couples the center to one leaf by an orthogonal map on the leaf, which can be absorbed into its coordinates. No two leaves are cofacial. All other terms are linear. Let
$$
      P=6+5m-\max F .
$$
This is exactly the minimum sum of the $6+5m$ incident plaquette prices $1-\operatorname{Re}U_f$ given $\omega$. In particular $P\ge0$. All those plaquettes contain the same link direction. The [common-direction Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) therefore gives
$$
              \mathbb E e^{t b P}\le(1-t)^{-3(6+5m)/2}
                                  \qquad(0<t<1).                     \tag{3}
$$

## 2. A weighted inequality on the sphere

Let $Z_k(r)$ be the probability-Haar integral of $e^{r x_1}$ on $S^{k-1}$. For $k=2,4$, $s\mapsto\log Z_k(\sqrt s)$ is increasing and concave on $s\ge0$. Indeed in the series $Z_k(\sqrt s)=\sum a_n s^n$ the ratio $(n+1)a_{n+1}/a_n=1/[4(n+k/2)]$ by the even moments of the first coordinate, obtained by a beta integral. The log derivative is its average under probabilities proportional to $a_n s^n$. Differentiation in $\log s$ gives a nonpositive covariance with $n$, also giving concavity through zero by continuity. Consequently the covariance matrix of a spin in a linear tilt of magnitude $r>0$ is bounded above by $r^{-1}I$. Differentiate the radial log normalizer twice in the vector tilt. The radial eigenvalue is at most the transverse eigenvalue $(\log Z_k)'(r)/r\le1/r$. One may always use $I$ at small tilt.

Fix a two-plane in $\mathbb R^4$ and write a point of $S^3$ as $(x,r_x v)$ with $|x|<1$, $r_x=\sqrt{1-|x|^2}$ and $v\in S^1$ perpendicular to the plane. Haar projects to uniform area on the disk and uniform conditional angle, as follows from the surface Jacobian. Consider any density with log
$$
             L(x)+a\cdot r_x v
$$
up to a constant, where $L$ is concave and $a$ fixed in the perpendicular plane. For smooth $g$ we claim, with an absolute constant independent of both tilts,
$$
              \operatorname{Var}(g)
                         \le C\int r_x|\nabla_{S^3}g|^2\,d\mu .     \tag{4}
$$
One may use $C=64$ for $a=0$.

The marginal density $f(x)$ is log concave because its log adds $\log Z_2(|a|r_x)$ to $L$. If $x,y$ are independent with this density, the density of $z=(1-t)x+ty$ for $0<t<1$ is at most $4 f(z)$. Indeed
$$
       f(x)f(y)\le f(z) f(x)^t f(y)^{1-t}.
$$
Integrate in $x$ with $y=(z-(1-t)x)/t$ and Jacobian $t^{-2}$. Hölder gives factor $t^{-2t}(1-t)^{-2(1-t)}\le4$.

Along this chord put $v_0=y-x$, $h=t(1-t)$ and $m_0=\min(t,1-t)$. At fixed angle the lifted speed $D$ satisfies
$$
    D^2=|v_0|^2+(z\cdot v_0)^2/r_z^2,\qquad
    D\le h^{-1/2},\quad D\le r_z/(2h),\qquad
                         D^2\le r_z/(2h^{3/2}).                    \tag{5}
$$
For the first bound use $r_z^2\ge h|v_0|^2$ and $D\le |v_0|/r_z$. Both $z\pm m_0 v_0$ lie in the closed disk, so $2m_0|z\cdot v_0|\le r_z^2-m_0^2|v_0|^2$. Completing a square gives $D\le(r_z^2+m_0^2|v_0|^2)/(2m_0 r_z)\le r_z/(2h)$, since $h+m_0^2=m_0$. Multiply the two bounds.

For $a=0$, differentiate the angular average along the chord. Its derivative is bounded by $D$ times the conditional root mean square gradient. Integrate in $t$, apply Cauchy–Schwarz with weight $h^{-3/4}$, then the density bound at $z$. The variance of the average is half the expected squared difference and is bounded by
$$
     \left(\int_0^1[t(1-t)]^{-3/4}dt\right)^2
                \int r_x\,|\nabla_{\mathrm{disk}}g|^2\,d\mu.
$$
The time integral is below eight by $s=t/(1-t)$ and symmetry, giving $2\int_0^1 s^{-3/4}(1+s)^{-1/2}ds<8$. Here $\nabla_{\mathrm{disk}}g$ is the orthogonal component of the sphere gradient tangent to the lifted disk at fixed angle. Conditional variance on the uniform circle costs at most $r_x^2$ times the mean squared angular component of the sphere gradient by the circle Poincaré inequality. The two gradient components are orthogonal, giving 64.

For $a\ne0$ the conditional angle has density proportional to $e^{k\cos\phi}$ with $k=|a|r_x$. It has a uniform Poincaré constant. On each half from the mode to $\pm\pi$ compare to the value at the mode using Cauchy–Schwarz along the interval, then integrate using that the density decreases away from the mode. This costs at most $\pi^2$ times the squared angular derivative integral. Also $k^2\operatorname{Var}(\cos\phi)\le C$, by the bounded exponential moment of $k(1-\cos\phi)/2$ from $e^{-k}Z_2(k)\asymp(1+k)^{-1/2}$. The latter follows by quadratic bounds on $1-\cos\phi$ on $[-\pi,\pi]$.

The extra derivative of the angular average along the chord is $k'\operatorname{Cov}(g,\cos\phi)$. By these two inequalities its absolute value is bounded by $C|r_z'|$ times the conditional root mean square of the angular sphere gradient. Since $|r_z'|\le D$, the same chord calculation proves (4).

## 3. Fixed exteriors and the cost of additional leaves

Let $\rho$ be the maximal correlation of the center with the vector of all leaves, on the conditional law (2). Product variance in the leaves given $U$ bounds their joint resampling form by the sum of their one-link forms. For the two joint blocks the gap is $1-\rho$, so
$$
                          M\le (1-\rho)^{-1}.                       \tag{6}
$$
For the inequality, on centered functions the sum of the two projections onto the individual block spaces has norm at most $1+\rho$. Indeed the map adding one function of each block has squared norm at most $1+\rho$ by the definition of correlation, and the sum of the projections is that map times its adjoint.

Let $f$ depend only on the leaves and $g(U)=\mathbb E[f\mid U]$. The derivative in a unit tangent direction $v$ is $b\operatorname{Cov}(f,\sum_j v\cdot V_j\mid U)$. The conditional product structure and the spin variance estimate of §2 give
$$
       |\nabla g|^2
          \le b^2\operatorname{Var}(f\mid U)
             \sum_j\min(1,1/(b|B_j+U|)).                            \tag{7}
$$
Use one at zero tilt. The bound holds for the norm because it holds in every unit direction. For each fixed set of parameters the conditional densities are smooth and bounded above and below, justifying differentiation for $L^2$ readings.

The marginal log density of $U$ is $bA\cdot U+\sum_j\log Z_4(b|B_j+U|)$ up to a constant. If the $B_j$ span at most a plane, choose that plane in §2, enlarging it if needed. The nonlinear terms are concave in the disk coordinate. Also $|B_j+U|\ge r_x$ for every $j$. Hence (4) and (7) give $\operatorname{Var}(g)\le C m b\,\mathbb E\operatorname{Var}(f\mid U)$. With $K=C m b$ this says $\rho^2\le K/(1+K)$, so $M\le2(1+K)$. For one leaf take the plane to include $A$ also, allowing $C=64$. This proves the uniform result for at most two leaves and also handles larger lists with this span restriction.

For $m\ge3$ order $t_j=|B_j|$ increasingly, retain the first two nonlinear terms and replace each remaining one by its endpoint chord in $s=\widehat B_j\cdot U$, using a constant for zero $B_j$. The residual is nonnegative by concavity. It is bounded by $b$ times the residual of the radius $r=\sqrt{1+t^2+2ts}$, since $\log Z_4$ is convex and increasing with derivative at most one in the nonnegative radial argument. Explicitly, for $t\le1$ the radius minus its chord is $t^2/2-(r-1)^2/2$. For $t\ge1$ it is $[1-(r-t)^2]/(2t)$. Thus the change of log density has oscillation at most $b\mathcal L$, where
$$
                \mathcal L=\frac12\sum_{j=3}^m\min(t_j^2,1/t_j)
$$
with zero convention. Transfer the unweighted version of (4) to the actual marginal by bounding variance about the old mean and comparing gradient integrals in the reverse direction. The two density factors together cost at most $e^{b\mathcal L}$. Use (7) with the crude sum bound $m$. This proves
$$
                  M\le C(1+b^2)e^{b\mathcal L}.                    \tag{8}
$$
The chord argument uses the same center integration as [the earlier tangent estimate](WILSON_STAR_GAP.md#tangent-subtraction). Keeping two nonlinear terms exactly is important for this exponent.

## 4. A fixed cost threshold for a uniform gap

For each fixed $0<p<3$ we claim
$$
                        P\le p\quad\Longrightarrow\quad M\le C_p. \tag{9}
$$
Here is a proof that rules out extra slow modes localized far from the maximizing configuration. At a maximizer $u,v_j$ of $F$, let $p_0$ and $p_j$ be the sums of incident prices at the center and at leaf $j$. Thus $p_0\le P$, $\sum_j p_j\le P$ because leaves have disjoint faces. Their local field lengths are
$$
       A+\sum_j v_j=l_0 u,\qquad B_j+u=l_j v_j,\qquad
                          l_i=6-p_i\ge6-p>3 .
$$
These equations hold since each spin is optimized given the others. For any configuration, writing $\delta u=U-u,\ \delta v_j=V_j-v_j$,
$$
       \max F-F=\tfrac12 l_0|\delta u|^2+
                  \tfrac12\sum_j l_j|\delta v_j|^2
                            -\delta u\cdot\sum_j\delta v_j .         \tag{10}
$$
The right hand side bounds the sum of squared displacements from below with constant $(6-p-\sqrt m)/2>0$, proving uniqueness.

We also need uniqueness among configurations maximizing each of the two blocks given the other. At such a point write $l'_0,l'_j$ for the new field lengths, allowing zero. Subtract the two sets of field equations and dot with the corresponding displacement. This gives
$$
       (l_0+l'_0)|\delta u|^2/2=\delta u\cdot\sum_j\delta v_j,\qquad
       (l_j+l'_j)|\delta v_j|^2/2=\delta v_j\cdot\delta u .
$$
Here $l'_j\ge |B_j|-1\ge 4-p_j$. Thus a nonzero $\delta u$ requires
$$
    6-p\le4\sum_j (10-2p_j)^{-1}
                  \le4\left(\frac6{10}+\frac{p}{10(5-p)}\right)<6-p .
$$
For the middle inequality subtract $1/10$ from each term. For the last, the two sides meet at $p=3$ and the left expression is increasing. Therefore $\delta u=0$ and all the leaf displacements vanish too.

To justify the spectral consequence, put $V=(V_1,\ldots,V_m)$. Under multiplication by square roots of the marginal densities the conditional expectation between the two blocks has Haar kernel
$$
   K_b(U,V)=
     \frac{e^{bF(U,V)}}{
        (\int e^{bF(U',V)}\,dU')^{1/2}
        (\int e^{bF(U,V')}\,dV')^{1/2}} .
$$
Define
$$
    D_*=\max_{U'} F(U',V)+\max_{V'}F(U,V')-2F(U,V).
$$
The two nonnegative deficits vanish together only at the common maximum just proved. All parameters range over a compact set by using the finitely many exterior links in the incident faces with $P\le p$. Uniqueness gives continuous maximizing spins. Consequently $D_*$ is bounded below by a positive constant outside any fixed neighborhood of the maximizing spins, uniformly in these parameters.

Locally $D_*\ge c_p(|\delta u|^2+\sum|\delta v_j|^2)$. Indeed the Hessian $H_*$ of $-F$ in orthonormal tangent coordinates at the maximum is uniformly positive by (10). The block maxima are smooth near this point, since all the field lengths stay positive. Taylor expansion in coordinates $z$ gives
$$
  D_*=\tfrac12\sum_{\text{blocks }i}
     (H_* z)_i^\top (H_*)_{ii}^{-1}(H_* z)_i + O_p(|z|^3).
$$
For each block this follows by minimizing the quadratic of $-F$ in just that block, or by differentiating the optimizing field direction. All derivatives needed for the remainder are uniformly bounded by compactness.

Let $k=3(m+1)$. Integrating on spherical caps of radius $b^{-1/2}$ around the conditional optimizers gives $K_b^2\le C b^{k/2} e^{-bD_*}$ for $b\ge1$. The field lengths are bounded and the loss from a best direction is at most a constant times squared distance. In particular the squared kernel integral off the above neighborhood tends uniformly to zero.

On any sequence with $b\to\infty$ extract converging parameters and orthonormal tangent frames. Rescale geodesic coordinates by $\sqrt b$, identifying each Haar space with Lebesgue space on its expanding coordinate domain by the square root of the Jacobian, extending by zero. The rescaled squared kernel is bounded locally by $C e^{-c_p|z|^2}$, because the two Jacobians together contribute at most $C b^{-k/2}$. It tends pointwise to the square of the corresponding normalized Gaussian kernel with limiting precision $H_*$. For the denominators, factor out $e^{b\max F}$ and use (10) for Gaussian domination in the rescaled integrated variables. All Jacobian constants cancel. Together with the off-neighborhood estimate this proves Hilbert–Schmidt convergence of the kernels themselves. The limit has a simple singular value one and second singular value strictly below one. Indeed its smooth strictly positive joint density forces any function measurable in both blocks to be constant, and the kernel is compact. The same is true for fixed finite $b$. Singular values are continuous in operator norm, which proves (9) by (6) and compactness for bounded $b$ as well.

## 5. Integrating the inverse gap

First take $m\ge3$ and $0<p<3$. Each leaf has five distinct exterior faces, and at every configuration they contribute at least $5-t_j$. Thus $P\ge\sum_j(5-t_j)$, giving $t_3\ge5-P/3$ in the increasing order of §3. For $p\le P\le12$ use $\mathcal L\le(m-2)/(2(5-P/3))$. For $P\ge12$ use $\mathcal L\le(m-2)/2$. Since $x\mapsto2x(5-x/3)$ is concave and has value 24 at both 3 and 12,
$$
       P\ge p\quad\Longrightarrow\quad
        P\ge q_p\mathcal L,\qquad q_p=\frac{2p(5-p/3)}{m-2}.          \tag{11}
$$
For $q<24/(m-2)$ choose $p<3$ close enough to three that $q<q_p$. On $P\ge p$, (8) and (3) with $q/q_p<t<1$ give
$$
     \mathbb E [M^q{\bf1}_{P\ge p}]
        \le C_{t,q}(1+b^2)^q e^{-(t-q/q_p)bp} .
$$
On $P\le p$ use (9). For $m=1,2$ use the polynomial bound of §3 directly on the exceptional event. This proves the uniform moment part of (1).

For the limit consider any sequence of exteriors with $P\to0$, $b\to\infty$. At the maximum each shared face has price tending to zero. Thus all $u,v_j$ become aligned and every $l_i\to6$. After a common rotation the limiting tangent precision in (10) has diagonal blocks $6I_3$ and off-diagonal blocks $-I_3$ on center-leaf edges. Rotate the leaf indices so their first component is the sum divided by $\sqrt m$. Only that component couples to the center, with off-diagonal block $-\sqrt m I_3$. Hence the limiting maximal correlation is $\sqrt m/6$. For instance, in standardized coordinates the three coupled pairs have this correlation and are independent across colors. Conditional expectation on normalized Hermites multiplies each total degree $k$ by $(\sqrt m/6)^k$, by the Gaussian exponential generating function. The other leaf coordinates are independent. By §4, $\rho\to\sqrt m/6$.

For the reverse gap bound use one tangent coordinate of the center and the sum of the corresponding leaf coordinates in a common frame, centered and standardized separately as $g$ and $f$. One can use ambient linear coordinates in a direction perpendicular to $u$. The correlation $r=\mathbb E_\omega gf$ tends to $\sqrt m/6$ by (10) and rescaling, which also give convergence of second moments. For the trial $g+f$, its center energy is at most $1-r^2$ by projecting $g$ onto $f$. Its sum of leaf energies is the mean conditional variance of $f$ given the center, since $f$ is additive in independent leaves given the center. This too is at most $1-r^2$. The variance is $2+2r$. Thus $\lambda\le1-r$, matching (6) in the limit.

Equation (3) implies $P\to0$ in probability uniformly in the ambient periods. The preceding sequential limit gives convergence in probability of $M$ to the value in (1). Use the uniform moment result at any strictly larger admissible exponent to integrate the $q$th power of the difference. This proves (1).

## 6. A four-link obstruction with genuine Wilson pins

Choose the center in the time direction at spatial position zero and the three leaves at $+e_j$ for the spatial unit steps. Use $a_1,a_2,a_3$ for three orthonormal imaginary quaternion units, $a_4$ for the real unit. In (2) take
$$
           B_j=a_j,\qquad A=-(a_1+a_2+a_3)/\sqrt2 .
$$
These fields can be realized simultaneously. Set the transverse links to identity. In that time layer set the pinned parallel links at $2e_j$ to $a_j$, those at $e_i+e_j$ for $i\ne j$ to $a_4$, and those at $e_i-e_j$ to $-a_4$. These give the three leaf fields. For the three positions $-e_j$ take $A/3+\sqrt{5/6}\,w_j$ with $w_j$ three unit vectors perpendicular to $A$ summing to zero at mutual angles $120$ degrees. They are unit pins since $|A|^2/9=1/6$. Other pins are immaterial. This construction uses one orientation of parallel links, for which the transverse identity pins give the quaternion dot product on every incident face.

For fixed center coordinates $x_j=U\cdot a_j$, maximizing over leaves gives
$$
         \sum_{j=1}^3\left(\sqrt{2+2x_j}-x_j/\sqrt2\right)
                                  \le 3\sqrt2-\frac3{25}\sum_j x_j^2 .
$$
Indeed the shortfall of a term from $\sqrt2$ is $(\sqrt{1+x}-1)^2/\sqrt2$, which is at least $x^2/[\sqrt2(1+\sqrt2)^2]\ge3x^2/25$. There are two maxima, at $U=\pm a_4$ with $V_j=(a_j+U)/\sqrt2$. At the equator $U\cdot a_4=0$ the loss is at least $3/25$.

Take $h=\operatorname{sign}(U\cdot a_4)$. It has variance one by simultaneous reflection of the four spins in the real coordinate. Only the center update contributes. This update can jump across the equator, so a continuous path argument alone would not suffice. For fixed leaves write $Z_+(V),Z_-(V)$ for the two hemispherical integrals of $e^{bF}$ in the center. On the hemisphere opposite the sign of $(A+\sum V_j)\cdot a_4$ the maximum of the linear center objective occurs on the equator. Consequently $\min(Z_+,Z_-)\le e^{b(3\sqrt2-3/25)}$. For the full normalizer $Z$ we have $Z\ge c b^{-6} e^{3\sqrt2 b}$ by integrating on four caps of radius $b^{-1/2}$ at one maximum. The first derivatives vanish there and the second derivatives are bounded. It follows that
$$
      \lambda\le\mathbb E_\omega\operatorname{Var}(h\mid V)
        =\frac4Z\int \frac{Z_+Z_-}{Z_++Z_-}\,dV
                           \le C b^6 e^{-3b/25}.                    \tag{12}
$$
Small fixed perturbations of the pins still give exponential decay with a smaller exponent. A uniform change of $F$ by at most $\varepsilon$ changes the ratio of normalized densities by at most $e^{2b\varepsilon}$ in either direction. The conditional variance form is an infimum over predictions from the remaining coordinates, so comparison of numerator and variance costs at most $e^{4b\varepsilon}$. These open sets have positive probability at each finite cutoff. At the displayed pins $P=21-3\sqrt2$. Thus the exponential rarity price in (3) is compatible with the slow conditional update. The example concerns a fixed conditional block, with no upper bound inferred on the full physical mass.

## 7. Consequences for local variance

Let $\mathcal V$ be the mean variance on omitting the block and $\mathcal D=\sum_i\|Q_i h\|^2$ its expected one-link cost in the full Wilson law. For any real $|h|\le1$ and any $0<s<3$ we have
$$
        \mathcal V\le C_s\mathcal D+C_s e^{-sb},
        \qquad
        \mathcal V\le C_q\,\mathcal D^{q/(1+q)}
                    \quad(q\text{ as in (1)}).                     \tag{13}
$$
For the first bound apply (9) on $P\le p$ with $s<p<3$ and (3) at $t=s/p$ on its complement. For the second, the conditional variance is bounded by the smaller of one and $M$ times the conditional one-link cost. Raise the latter to $q/(1+q)$ and apply Hölder. These bounds allow arbitrary dependence of the reading on all the exterior links.

For example, take a mixture on the **ambient** law with equal mean one-link costs at most $d^{-6}$ as in the [physical test](WILSON_SHRINKING_BALL.md#3-a-sufficient-test-with-equal-mean-link-energies). The expected variance on any one such seven-link block is $O(d^{-5})$ by $q=5$, even if the mixture depends on the mesh. Under $\log d\asymp b$ this is smaller than any power of $(\log b)/b$. This controls one fixed neighborhood at a time. Passing to the variance of the whole connected ball would require an additional estimate on the dependence between neighborhoods.

## 8. A simultaneous estimate on a fixed physical torus

There is a consequence for a growing list of placements, even when $\log d/b$ has no favorable upper bound. Let the physical side be $P_{\rm phys}$, $n=(P_{\rm phys}d)^4$, with $d$ ticks per unit. Suppose $|h|\le1$ and $d^2\sum_i\|Q_i h\|^2\le K$ with fixed $K$. For each positive link $i$ let $B_i$ consist of it and all six parallel neighbors. Write $\Pi_{B_i}$ for conditional averaging of the whole block. For every $\epsilon>0$,
$$
   \boxed{\displaystyle
       \sum_i\|(1-\Pi_{B_i})h\|^2
           \le C_{K,P_{\rm phys},\epsilon}\,d^{-8/7+\epsilon}.}       \tag{14}
$$
Indeed there are $4n$ placements and each link belongs to exactly seven. Apply (13) with $q<6$, then Hölder in the list. The bound is
$$
       C_q(4n)^{1/(q+1)}(7K/d^2)^{q/(q+1)} ,
$$
whose exponent $(4-2q)/(q+1)$ tends to $-8/7$. This uses all the placements of the same reading. No symmetry of $h$ is required. For any fixed translated pattern with $m$ leaves one gets every exponent strictly above $(4-2q_*)/(1+q_*)$ with $q_*=24/(m-2)$ when $m\ge3$, and strictly above $-2$ for $m\le2$.

Two consequences follow directly. First take any deterministic subcollection whose blocks are disjoint with no plaquette meeting two of them. The expected variance on omitting their **union** is at most the left side of (14), by conditional product variance given the rest. Second let $H_7=\sum_i (1-\Pi_{B_i})$ on the whole torus, allowing all overlaps. In equilibrium the mean squared change of $h$ at stochastic time $t$ of this block process is
$$
             2\langle h,(1-e^{-tH_7})h\rangle
                         \le 2t\sum_i\|(1-\Pi_{B_i})h\|^2 .
$$
It vanishes uniformly through times $d^{8/7-\delta}$ for any fixed $0<\delta<8/7$ by choosing $\epsilon<\delta$. This is a necessary stability property of a slow reading. It does not show relaxation of the block process, nor control omission of a connected physical cube.

[Exact and numerical controls](scripts/wilson_parallel_link_checks.py) · [Results](data/wilson_parallel_link_checks.json) · [Lean deductions](UnifiedTheory/Audit/WilsonParallelLinkBounds.lean) · [Axiom queries](scripts/CheckWilsonParallelLinkBounds.lean) · [Replay](scripts/check_wilson_invariant_return.py)

The checks cover finite inequalities and examples. The integration, operator limit and Wilson probability arguments remain analytic work for independent review.
