# Slow electric sectors and the limits of a covariant Gaussian comparison

23 December 2026 · Research proof for review · [Transfer test](WILSON_SMALL_EXIT.md) · [Covariant Laplacian](WILSON_COVARIANT.md) · [Time-dependent determinant](WILSON_WINDING.md) · [Route C, Wave 23](mass_gap_swarm_20261221/route_c_crossover/WAVE23_COVARIANT_NEUMANN_GAP_AND_ZEEMAN_TEST.md) · [Route D, Wave 21](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE21_PILLAR4_COVARIANT_UV_DIAGNOSIS_AND_CROSSOVER_FLOOR.md)

## 1. An obstruction on the same shapes as the transfer test

Consider ordinary periodic four-dimensional $SU(2)$ Wilson theory at $b=4/g^2$, with plaquette weight $\exp(b\operatorname{Re}U_p)$ in unit quaternions. Use probability Haar and a spatial cube of even period $N\ge6$. Write $T$ for the time transfer and $\rho_\sigma$ for its top eigenvalue in electric sector $\sigma\in(\mathbb Z/2)^3$, divided by the Perron eigenvalue. The sectors are the characters of the three transformations multiplying each link crossing one chosen spatial seam by $-1$. We include **all** these sectors.

Here are the claims. Absolute constants are independent of $b,N$. For $b$ large and $1\le R<N$ an integer, the following weaker bounds already suffice:
$$
 \begin{split}
    1-\rho_\sigma &\le C N\big(1/(bR^2)+R^4/b^2\big)
                       \quad\text{if } NR^2/b\le c,\\
    1-\rho_{e_i} &\le C N\big(1/(bR^2)+R^4/b^2\big)
                       \quad\text{without that condition}.
 \end{split}                                                        \tag{1}
$$
Here $e_i$ is a single odd sector. At $R=\lfloor b^{1/6}\rfloor$ the bound is $C N b^{-4/3}$. We first prove (1) independently of any more refined estimates. In §7 we improve the powers.

For a concrete sequence take $N$ a multiple of six asymptotic to $b^{5/8}$, $s=N/2$. Write $Z_s=\operatorname{Tr}T^s$. For each fixed integer $v\ge2$,
$$
 \begin{split}
 \liminf_{b\to\infty} \{v\log Z_s-\log Z_{vs}\}
       &\ge (v-1)\log 8,\\
 \log\mathbb E e^{H_{\rm cov}(U;s)}&\longrightarrow 0,\\
 \log\mathbb E\exp\big(\theta\sup_{\nu\ge0}|W_v|\big)&\longrightarrow 0
                               \qquad(\theta>0\text{ fixed}).
 \end{split}                                                        \tag{2}
$$
The last two quantities use exactly the adjoint scalar diagnostic and the log determinant difference on a repeated background in the links above. The background can be drawn from the true Wilson law. Thus at $v=2$ even a fixed multiple of the log exponential moment of either of these quantities, plus a uniform $o(1)$, cannot upper bound the full Wilson trace difference for all such $N,b$. The conclusion also applies to their means in absolute value.

This answers the **uniform** comparison question raised by the two Gemini notes, without using a continuum correlation length, an effective coupling extrapolation, a free-gluon spectrum or a one-loop estimate. It supplies no value for the actual trace at their particular finite examples. It does not exclude comparisons with a restricted range of $b$ relative to $N$, with additional low degrees of freedom, or after a change of scale. In particular $b\asymp\log N$ is outside this counterexample. The small electric energies on this sequence do not imply a massless particle in infinite-volume continuum Yang–Mills.

## 2. Slices and a one-plaquette bound

In each chosen transfer direction the ordinary transfer is $T=M\Pi D_b\Pi M$ on real product-Haar $L^2$ of all transverse links, as in [the slice calculation](WILSON_SLICE_DETECTOR.md#2-transfer-identity). $M$ supplies half the transverse plaquette weight, $\Pi$ averages the site gauges and $D_b$ has kernel $\prod_e\exp(b X_e\cdot Y_e)$. They commute with $\Pi$. Equivalently, integrate all longitudinal links between two slices inside the kernel and retain the original plaquette weights. This gives a continuous, strictly positive kernel, positive semidefinite as an operator. The normalized positive Perron function $\psi$ is gauge invariant and even under all three center transformations when the transfer direction is time.

We will use finite tori and take the original temporal period to infinity at fixed $b,N$. Products of bounded observables on a fixed finite number of consecutive slices and their intervening links have the Perron limit, by the simple top eigenvalue and trace-class transfer. For a neighboring pair of slices, gauge the links between them to the identity. In the limit the joint distribution is proportional to
$$
          h(X)h(Y)G_b(X,Y)\,dX\,dY,\qquad
  h=M\psi,\qquad G_b(X,Y)=\exp(-b|X-Y|^2/2),                        \tag{3}
$$
where the norm uses all four real coordinates per link. Gauge invariance of $h$ permits the change of variables on the second slice. The two marginals are $\psi^2$. For any gauge-invariant real test $f$ in a sector $\sigma$ with $\mathbb E f^2>0$, the Rayleigh bound gives
$$
        1-\rho_\sigma
             \le \frac{\mathbb E|f(X)-f(Y)|^2}{2\mathbb E f(X)^2}.      \tag{4}
$$

For every plaquette, in any orientation on a periodic torus with all periods at least three,
$$
 \mathbb E \exp(b|1-U_p|^2/4)\le 2^{3/2},\qquad
 \big\||1-U_p|\big\|_{L^k}\le C_k b^{-1/2}\quad(k\ge1).             \tag{5}
$$
To check this, transfer along one side of $p$ and replace its single electric coefficient $b$ by $a\in(0,b)$. Write $w(t)=\int \exp[-t(1-\operatorname{Re}U)]\,dU$. The single-link convolution kernel $\exp[-t(1-X\cdot Y)]/w(t)$ increases in positive semidefinite order with $t$. Indeed on degree $\ell$ its eigenvalue is $I_{\ell+1}(t)/I_1(t)$ by integration of the character $\sin((\ell+1)\phi)/\sin\phi$ against the Haar density $2\sin^2\phi/\pi$, divided by $\ell+1$. The successive ratios $r=I_{j+1}/I_j$ obey $r'=1-(2j+1)r/t-r^2$, start with positive derivative at zero, and at a zero of the derivative would have $r''=(2j+1)r/t^2>0$. Thus they are increasing. Tensor products, gauge projection, multiplication on both sides by $M$ and tracing against $T^{n-1}\succeq0$ preserve the order. This works with just one link coefficient changed, since site gauges act by common orthogonal maps on the two copies of each link. Consequently
$$
      \mathbb E \exp((b-a)(1-\operatorname{Re} U_p))
               \le w(a)/w(b)\le (b/a)^{3/2}.
$$
The last bound follows by rescaling $u=1-\operatorname{Re}U$ in the integral with density proportional to $u^{1/2}(2-u)_+^{1/2}e^{-tu}$. Set $a=b/2$ and use $|1-U_p|^2=2(1-\operatorname{Re}U_p)$. All these local estimates pass to the limit above.


## 3. Transporting one-step errors around a periodic direction

Work first on a finite torus. Transfer along a spatial axis of even period $N$ and denote its ordinary operator by $T_a$. An elementary transporter $B$ across a single step may depend on both end slices and all the links between them. We require only a unit quaternion, the same rule at each step, and that interchanging the slices and reversing the intervening links inverts $B$. The rules used below are gauge covariant as well.

**A comparison for two such rules.** Write $B,C$ for their one-step values, $P_B,P_C$ for their products in increasing order around the period. $D(X)$ is any unit quaternion on a transverse slice and $D_j$ its value at plane $j$. Then
$$
  \mathbb E |P_B D_0-D_0P_C|^2
                 \le N\,\mathbb E |B D_1-D_0 C|^2 .                  \tag{6}
$$
To see this, insert the orthogonal map $v\mapsto Bv C^{-1}$ on $\mathbb H=\mathbb R^4$ in the kernel of $T_a$, **before** integration of the links between slices. The resulting operator $S$ on vector functions is Hilbert–Schmidt and self-adjoint by reversal and invariance of Haar. It need not be positive. Write $A$ for the isometry from scalar to vector functions given by multiplication by $D$. The quantities
$$
       a_k=\operatorname{Tr}( A^* S^k A\, T_a^{N-k})/
                                      \operatorname{Tr}T_a^N
$$
are the expectations of the real inner product of $D_0$ with the transported $D_k$ over $k$ steps. This follows by multiplying kernels, using the ordinary weight over the remaining steps. At $k=N$ the same starting variable is used at the two ends. In particular $a_0=1$, $2-2a_N$ and $2-2a_1$ are the squared errors in (6), averaged as indicated. $A$ is defined on the full scalar space, so no extra gauge projection is used at the zero-length end.

For eigenvalues $t_i\ge0,s_j\in\mathbb R$ of $T_a,S$, with orthonormal eigenbases $u_i,v_j$ including null spaces, apply
$$
                 s_j^N\ge N s_j t_i^{N-1}-(N-1)t_i^N
$$
against $|\langle v_j,A u_i\rangle|^2$ and sum. This is the tangent inequality for the even power on the entire real line. Absolute convergence follows from the Hilbert–Schmidt bounds and the isometry. It gives $a_N\ge N a_1-(N-1)$, proving (6).

**Variance.** For any one rule $B$, replace the inserted orthogonal map by $\operatorname{Ad}_B$ on three real colors. The resulting operator $S_B$ is again self-adjoint, so
$$
        \mathbb E (\operatorname{Re}P_B)^2
          =\tfrac14\big(1+\operatorname{Tr} S_B^N/\operatorname{Tr}T_a^N\big)
          \ge 1/4.                                                   \tag{7}
$$
Here $\operatorname{tr}\operatorname{Ad}_q=4(\operatorname{Re}q)^2-1$. For a nonnegative bounded weight $F$ on one transverse slice we also have
$\mathbb E F(\operatorname{Re}P_B)^2\ge \mathbb E F/4$
because $\operatorname{Tr}(F S_B^N)\ge0$. With straight spatial loops based at a common point let $p_i$ be their real parts. Every other straight loop belongs to one transverse slice for the chosen axis. Iterating the weighted inequality gives
$$
                    \mathbb E \prod_{i\in I}p_i^2\ge4^{-|I|}
                    \qquad(I\subset\{1,2,3\}).                       \tag{8}
$$
This argument uses intersecting straight loops without an independence assumption. We will compare the spread loops back to them, since the spread loops can occupy more than a single transverse slice.

## 4. The trial loop and a local comparison

Fix an axial direction $i$ and an origin. For each $y\in\{0,\ldots,R-1\}^2$ in the two transverse **spatial** directions, join the axial point in each plane to its translate by $y$, using the same coordinate-order shortest path every time. Write $P_y$ for this transporter in the plane, including $P_0=1$. Replace an axial link by
$$
       B=\mathcal P\left(\frac1m\sum_y P_y U_{i,y}(P_y')^{-1}\right),
             \qquad m=R^2,\qquad \mathcal P(z)=z/|z|                  \tag{9}
$$
with $P_y'$ the path at the next point. At zero use the original link. The rule is gauge covariant, obeys reversal along $i$, and changes sign under a seam in $i$ on just the crossing step. A transverse seam does not change the loop since the same offsets occur at every plane. We may place the seams outside the transverse patch. Equivalently a change of seam on closed gauge-invariant functions is a site gauge. The real part $f_i=\operatorname{Re}P_B$ of the product is in sector $e_i$. It satisfies (7).

Each detoured link in (9) differs from the original one by a sum bound over at most $2R$ plaquette chords by filling the strip. From (5) its $L^k$ error is at most $C_k R/\sqrt b$. Since $|\mathcal P(z)-u|\le2|z-u|$ for unit $u$ (also for any unit fallback at $z=0$), (6) with $C$ the straight link and $D=1$ gives
$$
                       \mathbb E |f_i-p_i|^2\le C NR^2/b .            \tag{10}
$$

For the time change, use (6) with $B,C$ on times zero and one. For $D$ take exactly (9) in the **time** direction with the same paths in the same transverse patch. This is still a function of one slice normal to $i$, including its temporal links. Conjugating the closed product by $D_0$ does not change its real part. Write $Q$ for the oriented product of the four spread links around the elementary axial-time square, based at the left lower corner. Thus
$$
                  \mathbb E |f_i(X)-f_i(Y)|^2\le N\mathbb E|Q-1|^2.    \tag{11}
$$
All bounds up through (11) apply on the finite torus and hence in the time Perron limit.

For side $j$ of this square write $L_{jy}$ for the oriented detour with offset $y$ and $Z_j=m^{-1}\sum_y L_{jy}$. The reverse orientation uses conjugation, including the fallback. Put $V_j=m^{-1}\sum_y |L_{jy}-L_{j0}|^2$. There is a deterministic bound
$$
          \left|Q-\frac1m\sum_y \prod_{j=1}^4 L_{jy}\right|
                                  \le C\sum_j V_j.                   \tag{12}
$$
Indeed replacing each polar by its mean costs $1-|Z_j|\le1-|Z_j|^2\le V_j$. Expand the product of the $L_{jy}$ about the ordered $Z_j$. The linear terms vanish on averaging and each remaining term contains at least two centered factors. Bound the other factors by two and use Cauchy–Schwarz on the two fluctuations. There is no rearrangement of quaternion factors.

The paths at the intermediate corners in each product cancel exactly. With temporal links on this interval gauged to one, put $X_y,Y_y$ for the two axial links at offset $y$. Denote the lower initial path by $P_y(X)$. Then (12) compares $Q$ to the mean of
$$
                     P_y(X) X_y Y_y^{-1} P_y(X)^{-1}.
$$
By (5) and the strip bound used in (10), $\|V_j\|_2\le C R^2/b$. It remains to bound a **mean of transported electric increments**. Simply taking absolute values of its summands would lose the required gain.


## 5. A positive kernel bound on the transported mean

There is a useful estimate for any joint law (3) with nonnegative $h$ and any bounded real matrix $J(X)$ acting on the ambient coordinates. With $\delta=X-Y$ it reads
$$
 \mathbb E\langle J(X)\delta,J(Y)\delta\rangle
     \le b^{-1}\mathbb E\operatorname{tr}(J(X)J(Y)^\top)
     \le b^{-1}\mathbb E\|J(X)\|_{\rm HS}^2 .                         \tag{13}
$$
In fact the matrix kernel $(b^{-1}I-\delta\delta^\top)G_b(X,Y)$ is positive semidefinite. It is $b^{-2}$ times the mixed $X,Y$ derivative of the Euclidean Gaussian kernel. Directly, the Fourier representation with $\xi\sim\mathcal N(0,bI)$ has weight $\xi\xi^\top/b^2$ multiplying $e^{i\xi\cdot(X-Y)}$. Restriction to the product of spheres preserves positivity. Use each row of $hJ$ as test and apply Cauchy–Schwarz for the second inequality.

Use the real linear map
$$
        J(X)\delta=\frac1m\sum_y P_y(X)\delta_y X_y^{-1}P_y(X)^{-1}
$$
on the indicated $m$ distinct axial links, zero on all others. The $m$ blocks are orthogonal times $1/m$, so $\|J(X)\|_{\rm HS}^2=4/m$. Each $\delta_y$ has $L^4$ norm at most $C/\sqrt b$ by (5). The corresponding paths on $X,Y$ differ in $L^4$ by at most $C R/\sqrt b$ by telescoping on each path. Thus
$$
 \|(J(X)-J(Y))\delta\|_2\le C R/b .
$$
For $d=\|J(X)\delta\|_2$ we obtain $d^2\le4/(mb)+ C d R/b$ by (13), giving $d\le 2/\sqrt{mb}+C R/b$. In replacing $X_y^{-1}$ with $Y_y^{-1}$ the extra $L^2$ norm is bounded by the mean of $\||\delta_y|^2\|_2\le C/b$. Using $X_yY_y^{-1}-1=\delta_yY_y^{-1}$ and (12) gives
$$
                         \|Q-1\|_2\le 2/(R\sqrt b)+ C R^2/b .         \tag{14}
$$
All uses of (13) are on just one original temporal transition, whose endpoints have the **same** weight $h$. Arbitrary different boundary fields at those endpoints would not justify this argument.

## 6. Sectors, time traces and the Gaussian contrast

Use $f_I=\prod_{i\in I} f_i$. The factors have absolute value at most one. Equations (8), (10) and a telescoping difference give $\|f_I\|_2\ge 2^{-|I|}-C\sqrt{NR^2/b}$. For singletons we can use (7) directly. By (11), (14) and telescoping in time, (4) proves (1).

Set $R=\lfloor b^{1/6}\rfloor$, $N\sim b^{5/8}$, $s=N/2$. Then $NR^2/b=O(b^{-1/24})$, and $s(1-\rho_\sigma)=O(b^{-1/12})$. All eight sector maxima have $\rho_\sigma^s\to1$. Normalize the full transfer by its Perron eigenvalue and call its time-$s$ trace $z(s)$. We have $z(vs)\le z(s)$ and $z(s)\ge\sum_\sigma\rho_\sigma^s$. This proves the first assertion of (2).

For the others take $u=b^{-7/6}$ in [(2) of the spatial estimate](WILSON_COVARIANT.md#1-result-and-scope) and [(5) of the repeated-ring estimate](WILSON_WINDING.md#4-an-exponential-moment-on-the-wilson-law-with-observed-cuts), with $g=s$ or $g=s-2$ in the latter. The spatial volume is $O(b^{15/8})$, $A=1+3b$, and $g\omega(u)$ is of order $b^{1/24}$. The exponential term vanishes, and $N^3 A(6Au)^{27}=O(b^{-13/8})$. This proves (2). In particular the difference persists on precisely the aspect ratio used in the second [finite transfer test](WILSON_SMALL_EXIT.md#1-a-test-with-no-fitted-effective-action).


## 7. A sharper strip estimate

In fact the one-plaquette sum on a narrow strip can be improved from $C r/\sqrt b$ to $C\sqrt{r/b}$ in every fixed moment, for length $1\le r\le b^{1/3}$. The strip may follow a bent path using distinct transverse links. The width-one direction is a fixed coordinate, orthogonal to the whole path. In a transfer along that coordinate gauge its intervening links to one. The two copies of the path have products $P(X)$ and $P(Y)$, allowing either orientation for each link. We claim
$$
            \big\||P(X)-P(Y)|\big\|_k\le C_k\sqrt{r/b}.                \tag{15}
$$
This includes (3). On a finite torus with period $l$ in the width direction, the density instead is proportional to $G_b(X,Y)H(X,Y)$ where $H(X,Y)=M(X)T^{l-1}(X,Y)M(Y)$ with an irrelevant scalar. The latter is a pointwise nonnegative, positive semidefinite kernel. It follows from integrating out the remaining steps, using gauge invariance to remove the intervening links. Only positivity in these two senses and (5) are used.

Let $F$ be one real component of the path product, multilinearly extended to the ambient quaternion coordinates with conjugation on reversed links. Write $p(X)=\nabla F(X)$, $L=\sum_{e\ {\rm in\ path}}|\delta_e|$. Telescoping gives
$$
 |p(X)|^2\le r,\qquad
 |\delta\cdot(p(X)-p(Y))|\le L^2,\qquad
 |F(X)-F(Y)-p(X)\cdot\delta|\le L^2/2 .
$$
For the last two inequalities differentiate along the segment, where each component quaternion has norm at most one, and bound the second derivative by the sum of ordered products over distinct slots. By (5), Cauchy–Schwarz and convexity,
$$
      \mathbb E e^{u L^2}\le r^{-1}\sum_e \mathbb E e^{u r^2|\delta_e|^2}
                                    \le 2^{3/2}\quad(0\le u r^2\le b/4).
$$

Put $X'=X-(2t/b)p(X)$, $Y'=Y-(2t/b)p(Y)$. With $Z=\int H G_b$, completing the square and using Cauchy–Schwarz in the product of the feature spaces of $H,G_b$ gives
$$
 \begin{aligned}
 \mathbb E e^{2t p(X)\cdot\delta}
 &\le e^{2t^2r/b} Z^{-1}\int H(X,Y) G_b(X',Y)\\
 &\le e^{2t^2r/b}\left(Z^{-1}\int H(X,Y)G_b(X',Y')\right)^{1/2}\\
 &\le e^{2t^2r/b}\big(\mathbb E e^{2|t|L^2}\big)^{1/2}.
 \end{aligned}
$$
Indeed use vectors given by integrating $h_X\otimes g_{X'}$ and $h_X\otimes g_X$ over $X$, with $H$ and $G_b$ the corresponding inner products. Equivalently use the positive block kernel on the original and shifted copies. No change of variables on the group is made. The last line follows by expanding the shifted squared distance and discarding a nonpositive term. Another Cauchy–Schwarz with the Taylor error now gives
$$
     \mathbb E e^{t(F(X)-F(Y))}
          \le e^{t^2r/b}\big(\mathbb E e^{2|t|L^2}\big)^{1/4}
                         \big(\mathbb E e^{|t|L^2}\big)^{1/2}.
$$
Take $t=\pm\sqrt{b/r}/8$. For $r^3\le b$ the right side is bounded by an absolute constant. The four component bounds prove (15).

Apply (15) to each strip in §4, first with width along the axis and then along time. It also applies to the lower and upper initial paths in §5. Thus for $2R\le b^{1/3}$, (10) has right side $CNR/b$, $\|V_j\|_2\le C R/b$ in (12), and (14) has right side $2/(R\sqrt b)+ C R/b$. We have proved
$$
 \boxed{\displaystyle
    1-\rho_\sigma\le C N\big(1/(bR^2)+R^2/b^2\big)
               \qquad(2R\le b^{1/3},\ R<N,\ NR/b\le c).}             \tag{16}
$$
Again the last condition is unnecessary for a single odd sector. For $R=\lfloor b^{1/4}\rfloor$ and $b$ sufficiently large the right side is $C N b^{-3/2}$. Thus for $b^{1/4}\ll N\ll b^{3/4}$ all eight sector maxima at time $N/2$ tend to one, where the two ratios are required to tend to zero in the indicated directions. The first conclusion of (2) follows throughout that range for even $N$. For example, taking $N\sim b^{7/10}$ a multiple of six and retaining $u=b^{-7/6}$ also gives both Gaussian conclusions of (2).


## 8. A finite-time test of center twists

[Gemini Route A, Wave 20](mass_gap_swarm_20261221/route_a_pressure/WAVE20_PILLAR4_Z2_VORTEX_PRESSURE_AND_TOMBOULIS_AUDIT.md) relates electric sector probabilities to the free energy of a temporal center twist. We can also treat the sector probabilities at **finite** time $s\ge3$, without controlling the rest of the neutral spectrum. Continue to assume $N$ even. Normalize $P=T^s/Z_s$ to trace one. For a subset $J$ of the three axes let $\Pi_{J,0}$ require even parity on $J$, with the other axes unrestricted. Let $\Pi_{J,I}$ impose odd parity on $I\subseteq J$ and even parity on $J\setminus I$, and put $p_{J,I}=\operatorname{Tr}(P\Pi_{J,I})$. Under the size assumptions of (16),
$$
 \sqrt{p_{J,I}}\ \ge\ 2^{-|I|}\sqrt{p_{J,0}}
       - C\sqrt{NR/b}
       - C\sqrt{s N\big(1/(bR^2)+R^2/b^2\big)}.                      \tag{17}
$$
In particular, at $R=\lfloor b^{1/4}\rfloor$, $s=N/2$, $b^{1/4}\ll N\ll b^{3/4}$,
$$
            p_{J,I}/p_{J,0}\ \ge\ 4^{-|I|}-o(1).
$$
For a single temporal center twist, $Z_-/Z_+=(p_{\rm even}-p_{\rm odd})/(p_{\rm even}+p_{\rm odd})\le 3/5+o(1)$ and hence
$$
                         \liminf\Delta F_{\rm twist}\ge\log(5/3).
$$
These estimates concern growing weak-coupling boxes in this range only. The neutral first gap and screening at much larger sizes are separate problems.

**Variance with the projection.** With $a_I=\prod_{i\in I}p_i$ the product of the straight real loops of §3 (here $p_i$ has a single index), one has
$$
       \operatorname{Tr}(P\Pi_{J,0}a_I^2)\ge 4^{-|I|}p_{J,0}.
$$
Expand the even projection as the uniform average of temporal center twists on subsets of $J$. For clarity a twist for $j$ changes the sign of the plaquette coefficient in orientation $(0,j)$ at the intersection of the chosen time and $j$ seams. This follows by flipping the $j$-seam links of the end slice at the last temporal transition. Plaquettes within each spatial slice are unchanged.

Remove one factor $p_i^2$ at a time, transferring along $i$. Fix the other twists. They are now **inside** the transverse slices with the same modified positive magnetic weight at every $i$-plane. The $i$ twist is a seam insertion of the operator $C_0$ flipping the transverse time-seam links in one slice. Indeed it is just the same change of variables at the final $i$-step. This flip preserves the transverse weights even with the other twists. The adjoint insertion in the kernel of (7) uses only the straight $i$-link, which is unchanged by that variable change. The resulting adjoint transfer $S_B$ commutes with $C_0$ acting on its slice argument alone. The other squared straight loops are a nonnegative multiplier $F$ in one plane, also commuting with the flip. Consequently the unnormalized correction to the factor $1/4$, apart from a positive constant, is
$$
                     \operatorname{Tr}\big(F (1+C_0) S_B^N/2\big)\ge0.
$$
If the $i$ twist is absent from the average, omit the projection. This proves the asserted iteration, including arbitrary spectator twists in the other axes. Also $p_{J,0}\ge 2^{-|J|}$ by the untwisted term and positivity of each twisted partition integral.

**Connecting the parity spaces.** Equations (11)–(16) for the one-step change of $f=f_I$ hold under the ordinary time-$s$ ring expectation. In (13) use the product of the positive matrix kernel there with the scalar positive semidefinite $H$ of §7, in place of $h(X)h(Y)$. All changes of measure in that argument then have pointwise nonnegative density. In a transfer eigenbasis, Cauchy–Schwarz on the integral of $(s/2)t^{s/2-1}$ between two nonnegative eigenvalues gives
$$
 \begin{aligned}
 \|[P^{1/2},f]\|_{\rm HS}^2
 &\le \frac{s^2}{4(s-1)Z_s}
    \sum_{i,j}|f_{ij}|^2 (t_i-t_j)(t_i^{s-1}-t_j^{s-1})\\
 &= \frac{s^2}{4(s-1)}\mathbb E_s|f(X_0)-f(X_1)|^2 .
 \end{aligned}
$$
Here $f$ denotes multiplication by the observable. Since $f\Pi_{J,0}=\Pi_{J,I} f$ and $|f|\le1$,
$$
 \|f\Pi_{J,0}P^{1/2}\|_{\rm HS}
       \le \|\Pi_{J,I}P^{1/2} f\|_{\rm HS}
                         +\|[P^{1/2},f]\|_{\rm HS}
       \le \sqrt{p_{J,I}}+\|[P^{1/2},f]\|_{\rm HS}.
$$
For the lower bound on the left use $a_I$ and the projected variance just proved. Replacing $a_I$ by $f$ costs at most $\|(f-a_I)P^{1/2}\|_{\rm HS}\le C\sqrt{NR/b}$ since $\Pi_{J,0}$ commutes with $P^{1/2}$ and the ordinary ring estimate (10) has the improvement of §7. This proves (17).


## 9. An explicit separation and checks

Here are constants giving a finite example. Use $s=N/2\ge3$, $N$ divisible by six, $64(2R)^3\le b$ and $1\le R<N$. Define
$$
 q=\frac{2}{R\sqrt b}+\frac{522 R}{b},\qquad
 a=\frac18-3\sqrt{192 NR/b},\qquad D=\frac{9N^2 q^2}{4a^2}.
$$
When $a>0,D<1$ we have
$$
                  2\log Z_s-\log Z_{2s}\ge\log(1+7(1-D)).             \tag{18}
$$
To check the constants, $\||1-U_p|\|_4^2\le 5/b$ by (5) and $64\sqrt8/e^2<25$ from maximizing $z^2 e^{-z}$. In §7 we may now take $|t|=\sqrt{b/r}$ for every nonempty path of length $r\le2R$. The component exponential moments are at most $e\,2^{9/8}<6$ for either sign. Using $\cosh z\ge z^4/24$ and $|v|^4\le4\sum_{j=1}^4 v_j^4$ gives
$$
             \||P(X)-P(Y)|\|_4^2\le48 r/b .
$$
The mean of the path lengths over the patch is $R-1$. Thus (10) costs at most $192NR/b$ and $\|V_j\|_2\le48 R/b$. In (12) the constant can be $5/2$. Telescope the product about the means leaving the actual factors to the left of the changed slot. In each such term replace the left prefix by its mean-factor product, whose contribution vanishes after averaging the centered slot. Telescoping the prefix itself gives the six pairs with costs at most $\sqrt{V_i V_j}$ each, in addition to the polar cost $\sum V_j$.

The error from the two paths and the inverse in $(J(X)-J(Y))\delta$ is at most $(2\sqrt{48\cdot5 R}+5)/b$ in $L^2$, by Cauchy–Schwarz on offsets for the square roots. A final $5/b$ suffices to replace the inverse. Consequently $q$ bounds $\|Q-1\|_2$, since $4\cdot(5/2)\cdot48+2\sqrt{48\cdot5}+10<522$. Now $a$ bounds the norm of every trial product from below and $9N q^2$ bounds its mean squared time difference from above. Use (4) and $\rho_\sigma^s\ge1-s(1-\rho_\sigma)$ to obtain (18).

For a single parity in §8 the projected moment of the **spread** $f_i$ is at least $p_{\rm even}/4$ directly. The decorated transporter (9) uses only spatial links, the time-seam flip leaves it unchanged, and it transforms correctly at the axial seam. The same adjoint projection proof therefore applies without any other loop factor. It follows that
$$
 \frac{p_{\rm odd}}{p_{\rm even}}\ge
     \left(\frac12-\sqrt{2}\sqrt{\frac{s^2 N q^2}{4(s-1)}}\right)_+^2 .
$$

For $b=10^{40},N=6\cdot10^{25},R=625000000$ we obtain $a>0.0445$, $D<0.01709$ and the following outward inequalities using $u=10^{-46}$ for the Gaussian comparisons:
$$
 \begin{aligned}
      2\log Z_s-\log Z_{2s}&>2.06438,  & \Delta F_{\rm twist}&>0.50669,\\
      \log\mathbb E e^{H_{\rm cov}}&<2.342\cdot10^{-13},
       &\log\mathbb E e^{\sup_{\nu\ge0}|W_2|}&<2.082\cdot10^{-13}.
 \end{aligned}
$$
The last bound uses $g=s-2$. This is an existence example at extreme parameters, wholly outside the range of the crossover simulations.

The [check script](scripts/wilson_center_slow.py) and [record](data/wilson_center_slow.json) include the 192-bit Arb arithmetic for these scalar inequalities. Independent numerical controls enumerate 18 finite axial rings with reversal-symmetric but possibly indefinite decorated kernels, with and without a commuting seam involution. The direct loop expressions and trace formulas agreed within $1.4\cdot10^{-14}$ after normalization. There are also 15 matrix positivity and shifted-kernel tests and 1,200 local quaternion squares, including perturbations of arbitrary pure gauges. These controls do not compute Wilson spectra. [Ten Lean results](UnifiedTheory/Audit/WilsonCenterSlow.lean) include the even-power tangent and its finite sum, a single-frequency Fourier positivity identity, and the scalar commutator bound at even time. The analytic arguments are not formalized.

