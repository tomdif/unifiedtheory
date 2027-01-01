# A weaker slab test and a sharper Wilson propagation speed

[Transfer report T1235](wilson_swarm/results/transfer-20270101T123534183721Z.md) · [Four-direction argument](wilson_swarm/results/posterior-20270101T113602148794Z.md) · [Scalar propagation](WILSON_SCALAR_FLOW.md) · [Wilson face bound](WILSON_FACE_LAPLACE_ORDER.md)

I find two improvements for the ordinary periodic $SU(2)$ law. The first replaces the slab variance hypothesis by a less demanding test on slow conditional modes. The second proves a propagation estimate with rate $\sqrt{\kappa}$ in place of $\sqrt{2\kappa/3}$ for the same scalar band $\kappa$. The propagation argument uses the Wilson measure directly. The input on conditional modes remains open.

Use the conventions of T1235 §§1–3. At fixed physical period $P$, lattice side $PD$, bare coefficient $b\asymp\log D$, set $c=D^2/b$, $d=\sqrt c\,d_{\rm geom}$, $X=d^*d$, $E(h)=\|dh\|^2$. Adjoints use the ordinary Wilson probability. Average over the four normals and a uniform origin for a slab $A$ of physical width $a<P/2$, with $\gamma=a/P$. Free the links with an endpoint strictly inside, **including the normal connectors**. Let $L_A=d_A^*d_A$ be the generator on the free links, with the exterior fixed, and define
$$
 V(h)=\operatorname{avg}_A\|h-\mathbb E[h\mid A^c]\|^2,\qquad
 B_K(h)=\operatorname{avg}_A\left\langle h,
 \frac{a^2L_A}{K+a^2L_A}h\right\rangle,\qquad K>0.
$$
Norms include integration over the actual exterior. $B_K$ is half the mean squared change when a stationary conditional diffusion runs for an independent exponential time of mean $a^2/K$. All free-link conditional laws have smooth strictly positive density on a connected compact product. Their scalar nullspaces consist of constants.

## 1. A quantitative substitute for T1235 (4)

Use only the bounded heat tests $h=e^{-\tau X}F$ in T1235 §2 for each fixed $\tau\ge1$. Choose constants $K,\epsilon,q>0$ independent of the outer period. A sufficient hypothesis for the scalar band and the zero-atom argument there is
$$
 B_K(h)+\epsilon V(h)\ \le\ q\gamma a^2 E(h)+o_D(1),
 \qquad q<\frac1{9+6K/5}.                                      \tag{1}
$$
It gives
$$
 \kappa=\frac{(1/q-9)5/6-K}{a^2}.
$$
For instance $K=1,\epsilon=.001,q=.097$ gives $\kappa a^2=53/582$ and $\sqrt{\kappa}\,a>.3017$. This test follows from T1235 (4) at $\lambda=7$ and permits substantially more variance at very low conditional eigenvalues.

**Proof.** Let $p$ be a smooth compactly supported slab profile with $I=\int p$, $M=\int p^2$, $J=\int |p'|^2$ on $[0,1]$. Use the deformed midpoint weights $P_i$ and $Y=d_A^*P d_A$ of T1235 (5). The two localization bounds needed here are
$$
 \operatorname{avg}\langle Yh,h\rangle=\gamma I E(h),\qquad
 \operatorname{avg}\|Yh\|^2\le\gamma[M\|Xh\|^2+3J E(h)/(4a^2)]+o(1).
$$
Also $\operatorname{avg}\|P d_Ah\|^2=\gamma M E(h)$ by integrating in the origin. Rounding errors may be included in the $o(1)$.

Since $Yh$ has conditional mean zero, apply Cauchy–Schwarz with multiplier $a^2L_A/(K+a^2L_A)$ on that subspace. The inverse contributes
$$
 \|Yh\|^2+\frac{K}{a^2}\|L_A^{-1/2}Yh\|^2
 \ \le\ \|Yh\|^2+\frac{K}{a^2}\|P d_Ah\|^2 .
$$
The last step is the contraction $L_A^{-1/2}d_A^*$, valid with no lower spectral bound. Averaging once more gives
$$
 (\gamma I E(h))^2\le B_K(h)
 \left\{\gamma\left[M\|Xh\|^2+
       (3J/4+KM) E(h)/a^2\right]+o(1)\right\}.                    \tag{2}
$$
Approximate $6u(1-u)$ in $H^1_0$, obtaining $I=1,M=6/5,J=12$. Dividing along subsequences of positive limiting energy proves $\|Xh\|^2\ge\kappa E(h)-o(1)$, which is automatic on vanishing-energy subsequences. Taking fixed heat times arbitrarily large excludes limiting spectrum of $F$ in $(0,\kappa)$ by the argument of T1235 §3. For the diagonal sequence of heat tests used to remove a zero atom, (1) gives $V(h)\to0$. This preserves the omission argument of T1235 §4 under its separate trace input (10) or (12). Dropping $\epsilon V$ altogether would leave that step unjustified.

The exact optimized profile in (2) gives a slightly better threshold. If $x$ is a subsequential limit of $a^2\|Xh\|^2/E(h)$ at positive limiting energy, then
$$
 q\ge \sup_p\frac{I^2}{3J/4+(K+x)M}
    =\frac{1-\tanh z/z}{K+x},\qquad z=\sqrt{(K+x)/3}.
$$
Indeed the Riesz representative solves $-3p''/4+(K+x)p=1$ with zero endpoints. It is $[1-\cosh(z(2u-1))/\cosh z]/(K+x)$, and its integral gives the displayed value.

**Comparison with the original requirement.** Write $\nu$ for the averaged scalar spectral measure on positive $y=a^2L_A$, so $\int d\nu=V$, $\int y\,d\nu=(\gamma+o(1))a^2E$. Concavity of $y/(K+y)$ gives
$$
 \frac{B_K}{\gamma a^2 E}\le
 \frac{1}{K+\gamma a^2E/V}+o(1)
$$
at positive limiting energy. T1235 (4) gives $V\le (3/(4\lambda))\gamma a^2 E+o(1)$. Thus any $\lambda>27/4$ implies (1) for small enough fixed $K,\epsilon$. At $\lambda=7$ the above numerical test follows from $3/31+.001(3/28)<.097$. Conversely, as a test of conditional spectral measures, take $6\%$ of the *energy* at $y=.1$ and $94\%$ at $y=30$. Then $V/(\gamma a^2 E)>.63$ but the left side of (1) divided by $\gamma a^2E$ is below $.0855$. This is an algebraic illustration, not a Wilson counterexample.

For a check focused on the low modes as in T1235 (31), it suffices at these numerical constants to prove
$$
 \int_{0<y<12}\!\!\left(\frac{y}{1+y}+.001
          -\left(\frac1{13}+\frac{.001}{12}\right)y\right)d\nu(y)
    \le .01999\,\gamma a^2 E(h)+o(1).                            \tag{3}
$$
Above 12 the integrand is nonpositive, and $.01999+1/13+.001/12<.097$. Modes tending to zero pay weight $.001$ in this test. The generator in (3) includes all free links. Substituting the tangential pinned generator inside its resolvent would need a separate argument.

## 2. Signed propagation for actual Wilson gradients

For bounded local readings $F,G$ with time-coordinate supports at circular distance $d_0$ ticks, $d_0/D\to t>0$, suppose the limiting $X$-spectral measure of $F$ on the compactified half-line gives no mass to $[0,\kappa)$. Then
$$
 \boxed{\quad
 \limsup_D|\langle F,G\rangle|
 \le 3\operatorname{sech}(\sqrt\kappa\,t)
                  \limsup_D\|F\|_2\|G\|_2 .
 \quad}                                                         \tag{4}
$$
It suffices to assume the spectral condition on every extracted limit. The proof below does not use a slab variance assumption. The Wilson estimate is applied to exact gradients of scalar resolvents. A uniform pointwise bound for arbitrary one-forms would be false for the signed face comparison used here.

Write $A_1=dd^*+d^*d$ on one-forms, with the differentials in both degrees scaled by $\sqrt c$. Its Weitzenböck expression is $c(\nabla^*\nabla+\operatorname{Ric}+\operatorname{Hess}(bS))$ for the bare unscaled action $S=\sum_f(1-\operatorname{Re}U_f)$. As in [scalar propagation §2](WILSON_SCALAR_FLOW.md#2-a-weighted-resolvent-estimate-without-a-one-form-gap), $A_1d=dX$ and $A_1\ge dd^*$. Fix $0<k<\kappa$, $R>k$, $\zeta=R e^{2i\theta}$, $|\theta|<\pi/2$, $u=\cos\theta$, $v=\sin\theta$ and
$$
 \mu=\sqrt{R-k}/D,\qquad
 \psi=(X-k+\zeta)^{-1}G,\qquad
 w=W d\psi,\quad W_i=e^{u\mu r_i},\quad U_i=e^{-iv\mu r_i}.
$$
The boundedness of $F,G$ is uniform along the mesh sequence. One may smooth them in their coordinate supports at each mesh with vanishing $L^2$ error and the same sup bounds. The positions $r_i$ below equal zero on the gradient support of $G$ and $d_*=d_0-o(D)$ on that of $F$, for every field.

### The deformed positions and exceptional gradients

Use the time deformation of T1235 §3 with $\eta=b^{-1/15}$, $H=\lceil b^{1/5}\rceil$. For clarity, let $\chi_f$ increase smoothly from zero to one on face chords $\eta$ to $2\eta$, with derivative $O(1/\eta)$. At level $l$ combine all time-spatial faces there by
$$
 g_l(\xi)=1-\prod_f(1-\chi_f\,\rho((\xi-\xi_f)/H)),\qquad
 y(r,\xi)=r-\sum_{j=1}^H(1-(j-1)/H)g_{r-j}(\xi),
$$
where $\rho$ is a smooth bump between zero and one, supported in the unit ball and one on its inner third. Average endpoint coordinates to assign $y_i$, using consistent local lifts. Apply a smooth periodic clipped distance to the time support of $G$ at $y_i$ to form $r_i$. For example take the distance function minus $3H$, clipped to $[0,d_0-6H]$, and convolve with a probability mollifier of radius $H$. This has slope at most one and second derivative $O(H^{-1})$, and is constant on the required supports after deformation since $|y_i-\text{midpoint}_i|\le H$.

For every field,
$$
 \sup_i\sum_j|\nabla_j r_i|^2\le C H^4/\eta^2,\qquad
 c\mu^2 H^4/\eta^2=o(1).                                       \tag{5}
$$
Only $O(H^4)$ links enter a position and each differentiating link meets a bounded number of flagged faces. The supremum of $W$ is bounded at fixed $P,R$. Call a neighborhood bad if the sum of unscaled face prices in a ball of radius $10H$ exceeds a fixed $C_0$. By [the Wilson face Laplace estimate (1)](WILSON_FACE_LAPLACE_ORDER.md#1-bound), the probability is at most $D^{-40}$ even with threshold $C_0/2$, taking $C_0$ large. This uses $H^4=o(b)$ and $b\gtrsim\log D$. Use slightly enlarged bad events at incident links so every bad face's four links are included.

We need the following for each fixed $\theta$ in the open arc,
$$
 H^2\sum_i\mathbb E[{\bf1}_{\mathrm{bad}_i}|w_i|^2]=o(1).        \tag{6}
$$
A probability estimate alone does not suffice. For smooth bounded scalar $f$ the integration by parts argument of T1235 §3 gives
$$
 \sum_i\mathbb E[{\bf1}_{\mathrm{bad}_i}|d_i f|^2]
 \le C\|f\|_\infty\big(\sum_i\Pr(\mathrm{bad}'_i)\big)^{1/2}
 \left[(\|Xf\|^2+18D^2E(f))^{1/2}+\sqrt c\,E(f)^{1/2}\right].     \tag{7}
$$
Here $\mathrm{bad}'$ uses threshold $C_0/2$. Insert a smooth cutoff between the two thresholds with bounded derivative in link $i$. The sum of $\|d_i^*d_i f\|^2$ is bounded by the first squared bracket by dropping nonnegative mixed derivative squares and bounding the eighteen incident Hessian blocks per link by $D^2$.

To apply (7) when the scalar resolvent need not preserve bounded functions, put $s=(1+x)^{-1}$. The multiplier $(x-k+\zeta)^{-1}$ equals $s/[1+(\zeta-k-1)s]$. At fixed interior angle the factor following $s$ is analytic on a complex neighborhood of $[0,1]$. There are degree-$J$ polynomials $p_J$ approximating this factor to $O(\sigma^{-J})$, $\sigma>1$, with sum of absolute monomial coefficients at most $C^{J+1}$. Indeed expand in Chebyshev polynomials of $2s-1$, integrate the Laurent coefficients on a small ellipse via $2s-1=(z+z^{-1})/2$, and use the three-term recurrence for the monomial bound. With $T=(1+X)^{-1}$ choose $f=T p_J(T)G$ and $J=C_\theta\lceil\log(2+b)\rceil$ rounded to an integer. $T$ is a Markov contraction by its heat representation. Thus $\|f\|_\infty$ grows at most polynomially in $b$, $\|Xf\|+E(f)^{1/2}$ stays bounded, and $\|d(\psi-f)\|=o(H^{-1})$ by increasing $C_\theta$. Equation (7) proves (6), since $b=O(\log D)$. No uniform angular approximation near the endpoints is needed.

### The sign of a time face

Compare the real part of $e^{-i\theta}WA_1W^{-1}$ on $w$ to $u U A_1 U^*$. For the diagonal covariant Laplacian expand the derivatives of $W^{\pm1}w$ and $U^*w$. The difference is exactly
$$
 -u c\mu^2\sum_i\mathbb E\!\left[|w_i|^2\sum_j|\nabla_j r_i|^2\right].
$$
The linear derivative terms agree, and (5) makes the loss $o(1)$ since $\|w\|$ is bounded for this angle. Off the diagonal the multiplier on the Hessian block is
$$
 u\cosh(ux)-iv\sinh(ux)-u e^{-ivx}
      =u x^2/2+O_\theta(|x|^3),\qquad x=\mu(r_i-r_j).
$$
The summed cubic error is $o(1)$ even with $O(H)$ separations since $D^2\mu^3 H^3=o(1)$. Bad neighborhoods cost $o(1)$ by (6).

On a good neighborhood at most $O_{C_0}(\eta^{-2})$ flags are active. The transverse increments of $y$ are $O_{C_0}(\eta)$, and the axial increments $1-g_r+H^{-1}\sum_{j=1}^H g_{r-j}$ belong to $[0,1+O_{C_0}(\eta)]$. Both axial increments of a time face with chord at least $2\eta$ are $O_{C_0}(\eta)$. Consequently spatial faces and fully flagged time faces have only negligible squared separations. On any other time face number the tangential opposite links $1,3$ and the normal ones $2,4$, in cyclic order. The squared separation of $1,3$ is $s\in[0,1+O_{C_0}(\eta)]$, that of $2,4$ is negligible, and each cross separation squared is $s/4+O_{C_0}(\eta+H^{-1})$. The smoothing of the clipped distance justifies the common linear slope on this face.

In parallel oriented frames the mixed Hessian divided by $b$ is the dot product to $O(\eta)$, by differentiating the four quaternion factors at product within $2\eta$ of identity. Use the real part of the Hermitian inner product for complex velocities $w_i'$ in these frames. Put $T'=w_1'+w_3'$, $N'=w_2'+w_4'$. The negative of the leading face form, after taking out $uD^2\mu^2 s$, is bounded by
$$
 \begin{aligned}
 -w_1'\cdot w_3'-T'\cdot N'/4
 &= (|w_1'|^2+|w_3'|^2)/2-|T'|^2/2-T'\cdot N'/4\\
 &\le (|w_1'|^2+|w_3'|^2)/2+(|w_2'|^2+|w_4'|^2)/16 .
 \end{aligned}
$$
The factor $1/2$ from the multiplier expansion has canceled the two orders of each Hessian pair. Each tangential link meets two time faces, each normal link six. Thus the cost is bounded by $uD^2\mu^2\|w\|^2+o(1)$, with coefficients $1$ on tangential components and $3/8$ on normal components. The absolute row estimate used $3/2$ on both.

### Closing the contour

Since $\operatorname{Re}(e^{-i\theta}(\zeta-k))=u(R-k)=uD^2\mu^2$, the scalar shift pays the entire loss. Apply the weighted equation with source $WdG=dG$. The inequality $A_1\ge dd^*$ and the constant phase on the gradient support of $G$ give
$$
 u\|d^*U^*w\|^2\le\|G\|\,\|d^*U^*w\|+o(1).
$$
Use the constant phases and weights on the other support to conclude
$$
 |\langle dF,(A_1-k+\zeta)^{-1}dG\rangle|
 \le u^{-1}e^{-u\mu d_*}\|F\|\|G\|+o(1)
$$
for each fixed interior angle. For integration against
$\Phi(\zeta)/(\zeta-k)$ with $\Phi(z)=(1+z/R)\cosh(\mu d_*\sqrt{z/R})$, use scalar intertwining. The unweighted multiplier $x/(x-k+\zeta)$ is bounded by $C_{R,k}/u$ on $x\ge0$, and $|1+\zeta/R|=2u$. This supplies an integrable majorant independent of the mesh, so the pointwise limiting estimate suffices. The arc costs at most $2R/(R-k)$ times the product of the norms, by $|\cosh(\mu d_*e^{i\theta})|\le e^{u\mu d_*}$.

The scalar residues give $\Phi(k)\langle F,G\rangle-\int_{[0,k+R]}\Phi(k-x)\,d\langle F,E_X(x)G\rangle$. At the endpoint $x=k+R$ the second coefficient vanishes. The low part through $k$ tends to zero by the spectral assumption on $F$. On $[k,k+R]$ the multiplier has modulus at most one. After the mesh limit, send $R\to\infty$ and $k\uparrow\kappa$ to obtain (4).

## 3. Scope and numerical audit

The coefficient $3/4$ in the four-normal localization counts tangential links. In T1235 the profile yields $3J/4=9$, so the undamped critical value is indeed $\lambda=27/4$. For $\lambda=117/16$ the reported $\kappa a^2=5/8$ is correct. Under that input the new reflected rate is $\sqrt{5/8}/a$. The same change applies to the propagation step for two-cut functions whenever the required scalar band has been obtained. The single-normal improvement above uses the signed face form on gradients. It does not replace the four-normal localization cost by the normal-link coefficient $3/8$.

The original bound and (1) have a vanishing mesh error and concern specific full-cube heat tests. An isolated finite calculation or a counterexample on an arbitrary pinned exterior cannot by itself refute them. I have not proved (1) or (3) on those tests along the Wilson trajectory. The trace normality and local spectral detection assumptions in T1235 also remain separate.
