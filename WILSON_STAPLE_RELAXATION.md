# A smaller exponential cost for a full spatial sweep inside one Wilson tick

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier short-angle interpolation](external/yang_mills/AllSpatialLinkRefreshesInsideOneWilsonTimeStep.txt) · [Checks](scripts/wilson_staple_relaxation.py) · [Record](data/wilson_staple_relaxation.json) · [Lean](UnifiedTheory/Audit/WilsonStapleRelaxation.lean)

The earlier comparison of the unmodified Wilson transfer to a sum of spatial conditional variances costs $\exp(2b)$ up to powers of $1+b$. The proof below reduces the exponent to $7b/4$, uniformly in the number of spatial links. It uses the three other links on **each** of the two temporal plaquettes at an updated spatial link. Their ability to rotate is lost if one only retains the allowed length of the staple vector.

The [exact trigonometric estimate](WILSON_STAPLE_TRIG.md) improves the exponent throughout to $33b/20$. The [physical-cut result](WILSON_CUT_ROTATIONS.md) treats simultaneous rotations with a bound on their total squared angle.

## 1. Statement

Use the ordinary homogeneous four-dimensional $SU(2)$ Wilson law, with plaquette factor $e^{b\operatorname{Re}U_p}$, $\operatorname{Re}=\operatorname{Tr}/2$, $b\ge1$. Use stationary infinite time and a finite periodic spatial rectangle of sides at least three. Write $P$ for the one-tick Perron Markov operator on gauge-invariant cut functions with stationary law $\pi$. The compact auxiliary cuts $\pi_t$ and messages $F_t$ below come from an exact positive factorization of the kinetic part of one tick. The physical endpoints retain the original transfer.

Let $Q_{t,e}$ denote conditional expectation on the cut $\pi_t$ retaining all spatial links except $e$. For an absolute constant $C$ put
$$
 B_b=C(1+b)^6 e^{7b/4}.
$$
Then simultaneously for all real or complex square integrable physical inputs,
$$
 \boxed{\displaystyle
   \int_0^1\sum_e\|(I-Q_{t,e})F_t\|_{\pi_t}^2\,dt
           \le B_b\langle f,(I-P^2)f\rangle_\pi .}                 \tag{1}
$$
The same one-link comparison also applies to the actual stationary cut at $t=0$. The integrated inequality is for the whole family of cuts. It does not by itself control the sum on $F_0$ alone.

In particular let $a$ be the physical length of a tick. For a unit vector of physical transfer energy at most $E_*$, the right side of (1) is at most $2a E_* B_b$. Along $\log(1/a)/b\to\gamma=3\pi^2/11$ this vanishes as $\exp[-(\gamma-7/4-o(1))b]$ for fixed $E_*$. We can insert up to $e^{\eta b}$ complete spatial sweeps for any $\eta<\gamma-7/4$ in the sense of §6, including $\eta=0.94$. This is an estimate on every low-energy state. It leaves the possibility of slow modes shared by many spatial links.

## 2. The exact compact auxiliary cuts

Identify $SU(2)$ with the unit quaternions, with their round metric and probability Haar. Write $C_b$ for product convolution by $c_b(p,q)=e^{b p\cdot q}/Z_b$ on each spatial link, $w^2$ for the product of spatial plaquette factors, and $h$ for the positive unit Perron vector of $w C_b w$ with eigenvalue $\lambda$. Simultaneous vertex gauge invariance of the kernel implies that $h$ is gauge invariant. On gauge-invariant functions the temporal-gauge representative is the Wilson transfer, by integration over the temporal site gauges. Put
$$
 u=wh,\quad u=w^2 C_b u/\lambda,\quad
 d\pi=h^2\,dX,\qquad Pf=C_b(uf)/C_bu .
$$
Changing one link by angle $\theta$ changes $\log u$ by at most $5b\theta$ since the spatial action has four incident faces and $C_bu$ contributes one kinetic term.

Here are the details of the [compact interpolation, §4](external/yang_mills/AllSpatialLinkRefreshesInsideOneWilsonTimeStep.txt). On one link use convolution $K$ by normalized Haar on the cap of radius $\delta=(1+b)^{-1}$ around the identity. Put $\rho=1/10$ and $S_t=\exp[t\rho\sum_e(K_e-I)]$. The single-link inverse kernel
$$
      c_{b,t}=\exp[t\rho(I-K)]c_b
$$
is positive and comparable to $c_b$ by absolute constants on $0\le t\le1$. Indeed $K^j c_b\le e^j c_b$ by the log-Lipschitz bound and the ratio lies between $e^{t\rho}(2-\exp(t\rho e))$ and $e^{t\rho}\exp(t\rho e)$. It integrates to one. Denote product convolution by these kernels by $C_{b,t}$. Then $S_t C_{b,t}=C_b$ and $C_{b,t}=S_{1-t}C_{b,1}$.

Put $\alpha_t=S_tu$, $\beta_t=C_{b,t}u$, $d\pi_t=\lambda^{-1}\alpha_t\beta_t\,dX$ and $F_t=C_{b,t}(uf)/\beta_t$. This is an ordinary conditional expectation of the final cut input given the intermediate cut. Both positive profiles are log-Lipschitz with constant $5b$ per link by convolution against probabilities. In particular $\pi_0=\pi$, $F_0=Pf$. Differentiating the squared message norm gives
$$
 \frac{d}{dt}\|F_t\|_{\pi_t}^2
   =\frac{\rho}{\lambda}\sum_e\int
     \alpha_t(X)\beta_t(Y)|F_t(X)-F_t(Y)|^2\,dX\,K_e(X,dY).
                                                                    \tag{2}
$$
Here $K_e$ changes just one link. This follows by applying the bounded jump generator to $\alpha_t$ and its negative to $\beta_t$ and to $\beta_t F_t$. The right side is at least $\rho e^{-5}$ times the same sum of cap differences with starting measure $\pi_t$. The final squared norm is at most $\|f\|_\pi^2$ by conditional expectation. It remains to bound a single conditional variance on every auxiliary cut.

## 3. Keeping six private links

Fix the spatial links except $q=X_e$. Up to multiplicative absolute constants before a common normalization, the density of $q$ has the form
$$
 p(q)= e^{b S\cdot q}\int
   \exp\left\{ b\sum_{\epsilon=\pm}
       \left[q\cdot T_\epsilon+
             \sum_{j=1}^3 H_{\epsilon j}\cdot z_{\epsilon j}\right]\right\}
             \prod_{\epsilon,j} dz_{\epsilon j}\,d\omega(H),         \tag{3}
$$
where $S$ is the fixed sum of the four spatial staples, $|S|\le4$, $|H_{\epsilon j}|\le5$ and $T_\epsilon=z_{\epsilon1}z_{\epsilon2}z_{\epsilon3}$. The positive finite mixing measure is independent of $q$. All products of quaternions respect the indicated path order. We may invert a private link to orient it along the path, since inversion preserves Haar and is orthogonal in four real coordinates.

To prove (3) for $\alpha_t$, suppress the $S_t$ rotations of $e$ and the at most twelve links in its four spatial staples. At these links the number of cap jumps is Poisson with mean at most $13\rho$. The no-jump event and the upper factor $\mathbb E\exp(5\,\#\text{jumps})$ bound both costs by absolute constants. Now use $u=w^2 C_b u/\lambda$. All variables in the spatial staples of $q$ are fixed. For $\beta_t$ replace $c_{b,t}$ by $c_b$ on the kinetic links incident to either endpoint of $e$, at most eleven links. The uniform comparison in §2 is paid only this many times. The remaining kinetic factors are positive central functions.

In each kinetic convolution separately, restore a temporal gauge at every spatial vertex by changing the integrated neighboring cut $Y$ by a gauge transformation, using invariance of $u(Y)$. The temporal face of $q$ uses two temporal links and the copy $Y_e$ on the neighboring cut. These are the three private variables. Each temporal link occurs in at most five other kinetic plaquettes, each with the ordinary Wilson factor. No other such plaquette contains both temporal links since the spatial sides are at least three. The link $Y_e$ occurs in none of those other kinetic terms. Expand $u(Y)=w(Y)^2 C_bu(Y)/\lambda$ once more. The four spatial faces of $Y_e$ and its one further kinetic neighbor give at most five linear terms on $Y_e$. All other links and rotations are integrated into $d\omega$. This gives exactly (3) for the modified profiles. There are no costs proportional to the spatial volume.

## 4. A path of conditional density at least $e^{-7b/4}$ times the lower endpoint

Let $L=b^{-1}\log p$, omitting normalization. At $x\in S^3$ use the conditional law of the six private links and fields in (3) to set
$$
   m_\epsilon(x)=\mathbb E_x T_\epsilon,\qquad
   H(x)=S+m_+(x)+m_-(x),\qquad |m_\epsilon|\le1 .
$$
For $v\in\mathbb R^4$ let $B_v z=\operatorname{Im}(v\bar z)$, a real linear map of norm at most $|v|$. We claim
$$
 L(q)\ge L(x)+H(x)\cdot(q-x)
      +\frac{3}{16}\sum_\epsilon |B_{q-x}m_\epsilon(x)|^2
                   \qquad(q\in S^3).                              \tag{4}
$$

Choose an imaginary quaternion $V$ separately on each side. For one triple let $P_0=1$ and $P_j=z_1\cdots z_j$ denote the original prefixes. Change variables by
$$
    z_j(s)=P_{j-1}^{-1}\exp(sV/3)P_{j-1}z_j .
$$
The change is triangular with left Haar translations on the diagonal, so preserves the joint integration element even with the fields held fixed. The new prefix is $\exp(jsV/3)P_j$, hence the new staple is $\exp(sV)T$. Each private link has acceleration of norm $|V|^2/9$, and the staple has acceleration of norm $|V|^2$.

Divide the changed integral at $q$ by the original one at $x$ and apply Jensen to the log. The expected first derivative in $s$ of the divided exponent (the exponent without $b$) at $s=0$ for $q=x$ is zero by invariance of the integral. At general $q$ the additional derivative on this side is $(q-x)\cdot(V m_\epsilon(x))=V\cdot B_{q-x}m_\epsilon(x)$. The second derivative is bounded below by $-(1+15/9)|V|^2$ for every field. Taylor's inequality through $s=1$ gives a gain of at least $V\cdot B_{q-x}m_\epsilon(x)-4|V|^2/3$. Optimize at $V=3 B_{q-x}m_\epsilon(x)/8$. This proves (4) without assuming alignment of any neighboring links.

Take distinct endpoints $p_0,p_1$, $D=|p_1-p_0|\le2$. For weights $w_0=1-s,w_1=s$, $0<s<1$, put $x=\sum_i w_i p_i$, $R=D\sqrt{s(1-s)}$. Choose a continuous unit vector $n(s)$ perpendicular to both endpoints and to $\sum_i w_iH(p_i)$. This is possible because the complement of the endpoints has dimension at least two. In that complement the projected field lies on an affine line. If its values span at most one dimension use a fixed perpendicular. Otherwise use a quarter turn in their two-plane and normalize, since this line then misses zero. Put $q=x+Rn(s)$, extending continuously at the endpoints. We have $|q|=1$.

For endpoint $i$ write $A_i=p_i-x$, $l_i=|A_i|$, $e_i=A_i/l_i$, $v_i=q-p_i$. Then $|v_i|^2=D l_i$ and $|B_{v_i}e_i|=R$. Multiply (4) at the endpoints by their weights and add. The common spatial field cancels on the chord, and the averaged normal component vanishes by the choice of $n$. With $\kappa=3/16$ the loss $\sum_i w_i L(p_i)-L(q)$ is thus at most the weighted sum over $i$ and both sides of
$$
        l_i e_i\cdot m-\kappa |B_{v_i}m|^2,
                  \qquad m=m_\epsilon(p_i).
$$

Put $M_i=B_{v_i}^*B_{v_i}=|v_i|^2 I-v_i v_i^{\mathsf T}$. Hence $M_i^2=|v_i|^2M_i$. By expanding $|B_{v_i}(m-2e_i/3)|^2\ge0$ and using $|m|\le1$, the last display is bounded by
$$
 \begin{aligned}
 \left|l_i e_i-\tfrac14 M_i e_i\right|+R^2/12
   &=l_i\sqrt{1-\left(\tfrac12-\tfrac{D}{16}\right)R^2/l_i}
        + R^2/12 .                                               \tag{5}
 \end{aligned}
$$
The square root is the norm just computed divided by $l_i$, so its argument is nonnegative. Average with the original weights, using concavity of the root with weights proportional to $w_i l_i$. Since $\sum_i w_i l_i=2s(1-s)D$ and $R^2=s(1-s)D^2$, summing both sides of the mark gives
$$
 \sum_i w_i L(p_i)-L(q)
 \le s(1-s)\left[4D\sqrt{1-D/4+D^2/32}+D^2/6\right]
 \le \sqrt{5/2}+1/6 < 7/4 .
$$
Indeed $D^2(1-D/4+D^2/32)$ has derivative $D(2-3D/4+D^2/8)$, nonnegative through two. The entire continuous path thus has $p(q)\ge e^{-7b/4}\min_i p(p_i)$.

## 5. From paths to a cap Poincaré bound

Write $\omega$ for the normalized actual one-link law with its exterior fixed, and $r$ for its Haar density. By (3) and the comparison in §3 each pair of points can be joined along a path where $r$ is at least $c e^{-7b/4}$ times the smaller endpoint density. Moreover $\log r$ is $10b$-Lipschitz for the actual law. We show for the cap kernel of §2 that
$$
 \operatorname{Var}_\omega(g)
  \le C\delta^{-6}e^{7b/4}
        \int\omega(dp) K(p,dq)|g(p)-g(q)|^2 .                    \tag{6}
$$
Take a maximal $\delta/10$-separated net with Voronoi cells. Each cell has Haar mass comparable to $\delta^3$, and the number $N$ is at most $C\delta^{-3}$, by the round cap volume. The density varies by bounded factors on a cell. Join cells with intersecting closures. All pairs of points in adjoining cells are within $\delta$. The cap energy therefore dominates, up to an absolute constant, the sum of within-cell variances weighted by the cell probabilities $\omega_j$, as well as the discrete energy
$$
       \sum_{j\sim k}\min(\omega_j,\omega_k)|g_j-g_k|^2
$$
for the conditional cell means. Indeed the kernel density is at least $c\delta^{-3}$ on each indicated product, and the normalized within-cell law is at most $C\delta^{-3}$ relative to Haar there.

For each pair $j,k$ take the continuous path between their centers from §4. The cells whose closures meet the path form a connected graph. Remove loops to obtain a path of length at most $N$ with every weight at least $c e^{-7b/4}\min(\omega_j,\omega_k)$. Bound $|g_j-g_k|^2$ by the path length times the sum of squared differences. After multiplication by $\omega_j\omega_k$, the cost relative to the discrete energy is at most $C N e^{7b/4}\max(\omega_j,\omega_k)$. The sum of these maxima is at most $2N$, proving (6) by total variance. Combining (6) with (2) and integrating proves (1). The proof uses only a one-sphere net, irrespective of the number of spatial links.

## 6. Actual consequences for the physical gap

An order of conditional projections chosen measurably in $t$ and independently of the sampled links at the **same** auxiliary time defines a spatial sweep. If $W_t$ is a product with each link occurring at most $m$ times, then
$$
  \int_0^1\|(I-W_t)F_t\|_{\pi_t}^2 dt
                  \le m B_b\langle f,(I-P^2)f\rangle_\pi .         \tag{7}
$$
Indeed for orthogonal projections $Q_j$ and $v_j=Q_jv_{j-1}$, put $d_j=v_{j-1}-v_j$ and $D=\sum\|d_j\|^2=\|v_0\|^2-\|v_k\|^2$. Then $\Re\langle v_0,v_0-v_k\rangle\le\sqrt{D\sum_j\|(I-Q_j)v_0\|^2}$ since $Q_jd_j=0$. Expand the squared distance and use $2\sqrt{DS}-D\le S$. Apply (1). Also the integrated squared error between $F_t$ and the actual final input on the augmented path is at most $\langle f,(I-P^2)f\rangle$ by conditional expectation. Thus the statement really tests the same physical state through many spatial updates.

For a lower bound on the gap let $\gamma_b(t)$ be a measurable lower bound for the sum of conditional variances divided by variance on centered gauge-invariant functions of $\pi_t$. Equation (2) and the pointwise proof of (1) imply
$$
     \operatorname{gap}(-a^{-1}\log P)
               \ \ge\ \frac{1}{2a B_b}\int_0^1\gamma_b(t)\,dt .     \tag{8}
$$
In fact the squared norm of a centered message has derivative at least $\gamma_b(t)/B_b$ times itself. Integrate and use $\|F_1\|\le\|f\|$. At fixed regulator this gives an explicit, if very small, bound. For example with $M$ spatial links the full density ratio of $\pi_t$ is at most $\exp(10\pi b M)$ by the linkwise Lipschitz bound. Comparison to the product Haar variance inequality gives $\gamma_b(t)\ge e^{-10\pi b M}$. To see the comparison, use the infimum over constants for total variance and the infimum over functions of the other links for each conditional variance, applying the maximum and minimum density in the two respective directions.

A lower bound of order $a(1+b)^6 e^{7b/4}$ for the integral in (8), uniform along the physical sequence and in spatial volume, would give a positive physical gap. The explicit finite-regulator lower bound just obtained depends exponentially on the number of links. It does not prove this uniform estimate. Small one-link losses can coexist with an almost conserved collective observable.
