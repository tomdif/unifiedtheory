# Vacuum normalization on an even periodic SU(2) box

Research draft · [Application to the gap](WILSON_GROWING_BOX_GAP.md) · [Checks](scripts/wilson_growing_box_gap.py)

This note derives a one-sided estimate for the actual isotropic periodic Wilson transfer. Its input from the companion project is the [rectangle estimate (R1)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/rectangles.md), used here for single rectangles. The geometry argument in §2 explains its use on a four-torus. The proof is conditional on that research estimate. The operator and Gaussian steps below are analytic.

## 1. Bound and normalization

Use probability Haar, $x(U)=\operatorname{Tr}(U)/2$ and action $b\sum_p(1-x(U_p))$. Let $N$ be even, $b^{3/10}\le N\le b^{5/12}$, $V=N^3$, $W=N^4$, $\ell=\log(2+b)$. Throughout $\widetilde O(Y)$ means at most $C Y\ell^C$ in magnitude with fixed constants. All norms on fields use counting measure. Normalize each electric link kernel by
$$
 z_b=\int e^{-b(1-x)}\,dU=H^{-1}(2\pi)^{3/2}(1+O(1/b)),\qquad
 H=2\pi^2 b^{3/2}.
$$
This is the radial Gaussian integral on the unit three-sphere. The symmetric physical transfer $T$ includes half the magnetic price at each end and the vertex gauge projection. Its largest eigenvalue is $\lambda$. For spatial frequencies $p=2\pi j/N$ put
$$
 \Lambda(p)=4\sum_i\sin^2(p_i/2),\quad
 \omega(p)=2\operatorname{arsinh}(\sqrt{\Lambda(p)}/2),\qquad
 \rho_N=e^{-3\sum_p\omega(p)} .
$$
We obtain
$$
 \boxed{\log\lambda\le\log\rho_N+
         \widetilde O\big(V(N^{-2}+b^{-2/3})\big).}                 \tag{P}
$$
The older open-box calculation in [§105.16](../yang_mills_mass_gap/circle/PROGRAM.md#10516-a-two-sided-normalization-estimate-on-continuum-sized-lattices) has a surface error of order $V\ell/N$. Here a periodic Fourier comparison removes that leakage. Estimating the cubic interaction in the logarithm of the integral also avoids an absolute cost of order $V/\sqrt b$. We only need the upper inequality.

## 2. A gauge near a constant background

The periodic $N^4$ integral divided by $z_b^{3W}$ equals $\operatorname{Tr}T^N\ge\lambda^N$ by gauge integration. By (R1), a union bound over polynomially many coordinate rectangles and splitting a full side into two shorter sides, at least half this integral has
$$
 |1-U_{\rm rect}|\le C\ell\sqrt{wd/b}\qquad (1\le w,d\le N).
$$
We use Euclidean chord on unit quaternions. Cutting and recombining rectangles costs the sum of chords by bi-invariance and transport of the common boundary. All sides are below the cutoff of (R1) for large $b$. The same construction works for a single periodic spatial cut with these marks.

At one corner write each straight winding $W_i=c_i e^{a_i}$ with $c_i=\pm1$ and $|a_i|\le\pi/2$. The four constant links $e^{a_i/N}$ with the respective signs on the closing seams give a reference $F$. The chord of a commutator of two exponentials equals twice the magnitude of the cross product of their imaginary parts. Since $\sin t\ge2t/\pi$ on $[0,\pi/2]$, the reference elementary chord is at most $C/N^2$ times the actual full winding commutator chord. Thus it is $O(\ell/(N\sqrt b))$, and the same rectangle estimates hold for the reference by summation.

For clarity, the interpolation of [§105.12](../yang_mills_mass_gap/circle/PROGRAM.md#10512-a-frame-that-preserves-the-windings-at-every-refinement-scale) applies here in four dimensions. Use relative transport of quaternions $v\mapsto U_e v F_e^{-1}$. Put the unit quaternion 1 at every lift of the one periodic corner. Each full straight relative transport fixes 1. Bisect the coordinate intervals at integer midpoints down to unit edges. At a new vertex take the multilinear weighted average of the previous cell's corners transported to it along coordinate-order paths. Keep the averages unnormalized until the last level. Shared faces and periodic boundary data agree. To compare two children at distance $h$ along one axis, commute the new segment past the transverse segments at unchanged weights. Then pair the changes of weights on opposite parent corners. Their coefficient is $h/H'$ times a transverse weight summing to one, with $H'$ the parent side. A bounded number of rectangle interchanges of sides $O(H')$ costs $O(H'\ell/\sqrt b)$, using the two fields' marks. Since nonempty child and parent sides are comparable, the maximum transported slope increases by at most $C\ell/\sqrt b$ at each depth. Sides already of length one need no split.

Every term in a final average is within $O(N\ell/\sqrt b)$ of the same transported unit vector. Prepend full coordinate periods, which fix the corner seed, then sort the accumulated path. At depth $j$ only boundedly many segments of length $O(N2^{-j})$ pass earlier segments of length $O(N)$, costing $O(N2^{-j/2}\ell/\sqrt b)$. Backtracking cancels. This sums to $o(1)$, so normalization multiplies the slope bound by at most a constant. The normalized section gives a periodic gauge within $\widetilde O(1/\sqrt b)$ per link of $F$.

For the **trace only**, multiplying every link on each chosen seam by its central sign preserves Haar and all face prices. The union over sign choices costs at most a constant. Round the four $a_i/N$ to a mesh $b^{-2}$, still with elementary chord $\widetilde O(1/(N\sqrt b))$. There are polynomially many choices. It suffices to bound fields gauge equivalent to
$$
 U_e=\exp(A_i+z_e/\sqrt b),\quad |A_i|\le C/N,\qquad
 \|z\|_\infty\le\ell^{C_0},                                       \tag{1}
$$
for a fixed choice of four constant Lie algebra elements. Haar density in these coordinates is at most $H^{-1}$ per link. The reference absorbs the large straight windings.

## 3. Integrating high-frequency gauge directions

Let $d$ be the site gradient, $D$ the link curl on the four-torus, $\Delta=d^*d$, with $D^*D+dd^*=\Delta I$ on links componentwise. Let $u=b^{-1/6}$. Use the low set $\max_i |p_i|\le u$ in principal frequencies, $r$ its cardinality, and $Q$ the complementary Fourier projection componentwise. We have $r\le C W u^4$ and $Nu\to\infty$. Define
$$
 R=Q\Delta^{-1}d^*,\qquad P=dR.
$$
Here and below the inverse acts only on the high subspace. The latter projection $P$ is onto high gradients. We record two points needed for the orbit integral.

**Finding a representative.** The rectangular Fourier partial sum has sup operator norm $O(\ell^4)$ from the one-dimensional geometric sum bound $\min(2N,C/|\sin(\pi j/N)|)$ on its unnormalized kernel. Thus $Q$ also has polylogarithmic norm. In sup norm $R$ costs $\widetilde O(u^{-1})$ and $P$ costs $\widetilde O(1)$. Indeed integrate the heat kernel up to $t=C u^{-2}\ell$, using the row-sum norms $O((1+t)^{-1/2})$ and $O((1+t)^{-1})$ for first and second differences. The first follows by periodizing the symmetric unimodal one-dimensional walk kernel and using its Fourier peak bound, and the second by splitting the heat time. The high-frequency remainder is negligible by the Fourier gap $\gtrsim u^2$ and the polynomial dimension.

For gauges $\exp(h/\sqrt b)$ choose the gradient sign so the new scaled logs are $z+dh+E(h)$. On a sup ball of radius $M=u^{-1}\ell^{C_1}$ in high site fields,
$$
 E(0)=0,\qquad \operatorname{Lip}_\infty E
 \le C[N^{-1}+(\|z\|_\infty+M)/\sqrt b].
$$
This follows from bounded second derivatives of the local log of the product. Since $1/(Nu)+1/(u^2\sqrt b)$ is polynomially small, $h=-R(z+E(h))$ maps this ball into itself and contracts for large fixed $C_1$. Also $dh=-P(z+E(h))$ is polylogarithmic since $E(h)=o(1)$. Enlarge the tube by a fixed power of $\ell$ and use the resulting representative with $Pz=0$.

**Lower bound on orbit weight.** For a configuration in this saturation, average
$\mathbf1_{\rm tube}(z^g)\exp(-\|Pz^g\|^2/2)$ over all site Haar gauges. Here the tube is slightly enlarged again. Center the integral at the representative just chosen. Its value is at least
$$
 H^{-W}(2\pi)^{3(W-r)/2}
      (\det_Q\Delta)^{-3/2}
 \exp[-\widetilde O(W/N^2+r)].                                    \tag{2}
$$
To see this integrate $g=\exp(\eta/\sqrt b)$, with the high part of $\eta$ Gaussian of precision $\Delta$ against the gradient weight and each low orthonormal coefficient restricted to $[-b^{-10},b^{-10}]$. The low restriction costs $O(r\ell)$ in log. High Gaussian site variances are bounded by $W^{-1}\sum_{p\ne0}\Lambda(p)^{-1}=O(1)$ in four dimensions. Restrict the high part to sup norm $\ell$ at loss at most a factor two. The gauges now stay in the tube, and their Haar corrections cost $\widetilde O(W/b)$.

In detail, Taylor expansion of $\log(e^{X}e^{Y}e^{Z})$ through degree two gives the sum plus half the ordered commutators. Subtract the expansion at the unchanged link and scale by $\sqrt b$. Thus $z^g=z+d\eta+B(\eta)+E'$ where $B$ is the sum of cross products between different factors, with coefficients involving $A_i$, $z/\sqrt b$ or $\eta/\sqrt b$. Its sup size is $\widetilde O(N^{-1}+b^{-1/2})$. The terms beyond degree two are $\widetilde O(N^{-2}+b^{-1})$ since each contains a gauge increment. The average of $\langle dQ\eta,PB(Q\eta)\rangle$ is zero. Linear terms in the random field contract a skew color matrix against an isotropic covariance. Quadratic terms give odd moments. The cutoff respects color permutations and sign flips. Low coefficients are negligible. The squared error and remaining cross terms therefore cost only $\widetilde O(W/N^2)$ in expectation. Jensen's inequality applied to the change from the Gaussian gradient weight gives (2). This argument needs no global uniqueness of the gauge.

## 4. A periodic Gaussian upper bound

Insert the orbit weight divided by its lower bound (2) in the trace on the good set for this background. Use gauge invariance to move the gauge onto the links, then discard the original restriction, keeping the tube. The scaled imaginary part of a face has the expansion
$$
 \sqrt b\,\operatorname{Im}U_p
   = c_p+(D+B)z+b^{-1/2}C_p(z,z)+
             \widetilde O(N^{-2}+b^{-1}) ,                         \tag{3}
$$
where $c_p=\sqrt b\,\operatorname{Im} F_p$ is constant per orientation, of size $\widetilde O(1/N)$. The operator $B$ has finite range, is translation invariant and each of its blocks is skew in color of size $O(1/N)$. The bilinear $C_p$ sums ordered cross products of the four signed link inputs. These facts follow by multiplying the unit quaternion exponentials with the orientation signs. Pure background terms were kept exactly. Terms of higher degree containing a fluctuation have the stated remainder. All constants in a polylogarithmic tube allow fixed larger powers.

Use $1-x(U_p)\ge|\operatorname{Im}U_p|^2/2$. Retain the quadratic norm of $c+(D+B)z$ only on the high modes. Its high part is $(D+B)Qz$. The only other required term up to $\widetilde O(W(N^{-2}+b^{-1}))$ is
$$
 b^{-1/2} F(z),\qquad F(z)=\sum_p \langle(Dz)_p,C_p(z,z)\rangle .
$$
Products with $c$ and $Bz$ in this term obey the error bound by $1/(N\sqrt b)\le(N^{-2}+b^{-1})/2$.

The precision on high links is $M=(D+B)^*(D+B)+P$. Let $M_0=D^*D+P$ there. In the gradient directions $M_0=I$ and on the three transverse directions it equals $\Lambda(p)$ per color. For $K=M_0^{-1/2}(M-M_0)M_0^{-1/2}$ one has
$$
 \|K\|\le C/(Nu),\quad
 \|K\|_{\rm HS}^2\le CW/N^2,\quad
 |\operatorname{tr} K|\le CW/N^2 .
$$
Indeed $DM_0^{-1/2}$ has norm at most one and $\operatorname{tr}M_0^{-1}=O(W)$ by shell counting. The cross terms have zero trace by the color skew, leaving the squared $B$ term. Expanding $\log(1+x)$ at the eigenvalues gives $\log\det M=\log\det M_0+O(W/N^2)$.

### The cubic interaction

Write $z=l+y$ with low part $l$ and high part $y$. On the tube $\|l\|_\infty$ and $\|y\|_\infty$ are polylogarithmic. Fix such an $l$ and integrate a centered Gaussian $Y$ of precision $M$ on high fields. The point variances are bounded by comparison to $2M_0^{-1}$. Also $\|Dl\|_2\le C u\|l\|_2$.

The mean obeys
$$
 |\mathbb E F(l+Y)|\le\widetilde O\big(W[u+1/(Nu)]\big).
$$
The pure low term uses the last curl estimate, the odd terms vanish, and all terms with two high factors would vanish under $M_0^{-1}$ by equal-color contraction of the alternating tensor. For the covariance change use
$\|(I+K)^{-1}-I\|\le C/(Nu)$ between the two $M_0^{-1/2}$ factors. Cauchy–Schwarz bounds every changed local covariance by $C/(Nu)$ using the bounded diagonal of $M_0^{-1}$.

Clip each coordinate of $Y$ to a polylogarithmic radius containing the tube and at least $\ell^2$, in the cubic term alone. This changes its mean by less than $b^{-10}$ by the point variances, Gaussian tails and the polynomial dimension. Extending the high integration to all space with that clipped cubic now gives an upper bound. The resulting function of independent standard normals is $\widetilde O(\sqrt W/u)$-Lipschitz by bounded incidence and $\|M^{-1/2}\|\le C/u$. Its centered exponential moment at argument $-1/\sqrt b$ costs $\widetilde O(W/(bu^2))$ in log. For an elementary proof introduce an independent copy, use Jensen to subtract it, and interpolate the two normal vectors by rotation through $\pi/2$. The velocity at each angle is an independent standard normal relative to the current vector. Jensen on the angular average and the scalar Gaussian exponential give a cost at most $\pi^2$ times the squared Lipschitz constant divided by $8b$. Lipschitz functions follow by smoothing.

The full cubic cost is thus
$$
 \widetilde O\left(W\left[\frac{u}{\sqrt b}
       +\frac1{Nu\sqrt b}+\frac1{bu^2}\right]\right)
       =\widetilde O(W[b^{-2/3}+N^{-2}]).
$$
Use $2/(N b^{1/3})\le N^{-2}+b^{-2/3}$ for the middle term. The volume of the low projection of the tube has log upper bound $O(r\ell)$, since every orthonormal coefficient is at most polynomial and there are $12r$ such coordinates.

## 5. Matching the time normalization

Combining the high Gaussian integral, the inverse of (2), the Haar factors $H^{-4W}$ and $z_b^{-3W}$ yields
$$
 \log\operatorname{Tr} T^N
 \ \le\ -3\log\det_Q\Delta+\widetilde O(W[N^{-2}+b^{-2/3}]).
$$
In detail, the high integral supplies $(2\pi)^{6(W-r)}(\det_Q\Delta)^{-9/2}$ before errors. The orbit supplies the opposite $3/2$ determinant power. All $H$ powers cancel and the leftover $2\pi$ power has size $O(r)$ in log. The cost of background choices and the discarded half-mass are absorbed. Restoring all nonzero low eigenvalues costs $O(r\ell)$.

For each nonzero spatial frequency the product over time frequencies is
$e^{N\omega(p)}(1-e^{-N\omega(p)})^2$, by factoring the symbol using the $N$th roots of unity. Spatial zero contributes $N^2$ after removing the constant mode. The nonzero correction logs are absolutely summable uniformly by $N\omega(p)\ge c|j|$ for principal representatives. Thus $-3\log\det'\Delta=N\log\rho_N+O(\log N)$. Taking the $N$th root proves (P).

The input (R1) and the analytic estimates here require independent mathematical review. This is an upper bound on vacuum normalization. It does not by itself separate the first excitation.
