# Recovering flux stiffness from a flat conditional correlation

26 December 2026 · Proof for review · [Moment checks](scripts/wilson_flux_ward.py) · [Record](data/wilson_flux_ward.json) · [Lean algebra](UnifiedTheory/Audit/WilsonFluxWard.lean)

## 1. A large-box estimate for gauge-invariant actions

A volume bound $C L^4/b$ for a log integral gives no useful estimate on the response to one quantum of uniform flux in a growing four-torus. Here is a way to obtain $C'/b$ for that response from bounds on **local derivatives**. It also gives an observable at the flat configuration for measuring the coefficient. The argument applies to differences and remainders, with their own derivative bounds.

Let $F_L$ be a real function of $SU(2)$ links on a periodic $L^4$ grid. Assume invariance under gauge transformations, translations and the four separate coordinate reflections, reversing links in reflected directions. There is no requirement of symmetry under permutations of axes. Use the Euclidean inner product on imaginary quaternions. In the identity chart $U_e=\exp Z_e$ assume that for $\sup|Z_e|<\epsilon$, with constants independent of $L$,
$$
 \begin{split}
 |\partial_e\partial_f F_L|&\le A e^{-\rho d(e,f)},\\
 |\partial_e\partial_f\partial_g F_L|&\le
          A e^{-\rho\max\{d(e,f),d(e,g)\}} .                          \tag{1}
 \end{split}
$$
The distance uses periodic link midpoints. A complex neighborhood bound on the Hessian suffices by Cauchy and symmetry of the third derivative. Invariance is needed on fields related by the stated symmetries, including gauge changes into the chart.

At zero the Hessian on each pair of links is a scalar times the identity in color, by constant gauge transformations. Write the scalar as $H_{\mu\sigma}(r)$ for directions $\mu,\sigma$ and midpoint displacement $r$ from the first to the second. Use a shortest lift of $r$, splitting ties symmetrically. For $\nu\ne\mu$ put
$$
 h_{\mu\nu}(L)=-\frac12\sum_r H_{\mu\mu}(r)\,r_\nu^2 .
                                                                     \tag{2}
$$
It is bounded by $C_\rho A$. It is symmetric up to $O_\rho(A e^{-c_\rho L})$. Use the average of the two orders, denoted $\bar h_{\mu\nu}$, in sums over planes.

**Theorem.** Take a smooth periodic connection $\mathcal A$ on the unit four-torus in a global trivialization. Form $U_L(\mathcal A)$ by exact parallel transport, with successive steps multiplied in path order from left to right. Write $\mathcal F_{\mu\nu}=\partial_\mu\mathcal A_\nu-\partial_\nu\mathcal A_\mu+[\mathcal A_\mu,\mathcal A_\nu]$. Then
$$
 \boxed{\displaystyle
 F_L(U_L(\mathcal A))-F_L(1)
   =\frac12\sum_{\mu<\nu}\bar h_{\mu\nu}(L)
         \int_{\mathbb T^4}|\mathcal F_{\mu\nu}|^2
         +O_{\mathcal A,\epsilon,\rho}(A L^{-2}).}                  \tag{3}
$$
The estimate holds for all sufficiently large $L$ with the threshold independent of $A$. In particular the response to the uniform one-plane flux $\Theta=2\pi/L^2$, **divided by $L^4\Theta^2$**, differs from $\bar h_{\mu\nu}/2$ by $O_{\epsilon,\rho}(A/L^2)$. No regularity in a continuous family of quantized abelian fluxes is assumed.

## 2. Midpoint Ward identities

The gradient at zero vanishes by constant gauge invariance. Differentiating gauge invariance there shows that the Hessian kills every scalar discrete gradient in each color. Indeed differentiate the infinitesimal gauge equation in an arbitrary other link variation. The term differentiating the gauge generator is paired with the zero gradient.

For a fixed row link $e$ of direction $\mu$, use its midpoint as origin. Put
$$
 B_{\mu\nu}=\sum_r H_{\mu\mu}(r)r_\nu^2,\qquad
 D_{\mu\nu}=\sum_r H_{\mu\nu}(r)r_\mu r_\nu .
$$
Use the scalar test $x_\mu x_\nu^2$ on vertices lifted near the origin, cut off outside the middle half of the box and equal to it throughout the middle quarter. Its forward difference is $r_\nu^2$ on $\mu$ links and $2r_\mu r_\nu$ on $\nu$ links where it is uncut. The other directions give zero there. The values in the rest of the torus are at most a polynomial in $L$ times the exponentially small Hessian rows. Therefore
$$
          B_{\mu\nu}+2D_{\mu\nu}=O_\rho(A e^{-c_\rho L}).             \tag{4}
$$
Symmetry of the Hessian and translation exchange $\mu,\nu$ in $D$, proving the symmetry assertion about (2). Moreover $H_{\mu\mu}$ is even in every component. $H_{\mu\sigma}$ for $\sigma\ne\mu$ is odd in $r_\mu$ and $r_\sigma$ and even in the others. These parities follow from the signs of oriented link logs under reflections. They hold about the midpoint of $e$ by including a translation if needed.

## 3. The derivative at a slowly varying field

Set $a=1/L$. Work first at one link $e$ of direction $\mu$, centered at physical point $z$. Change to radial gauge about $z$ in a fixed small physical ball. Normalize the change at $z$ to identity. It can be extended periodically with uniformly bounded smooth derivatives by multiplying its logarithm by a cutoff from a slightly larger ball. Choose the radius small enough to use the logarithm. In particular every transformed link remains $O_{\mathcal A}(a)$ from identity globally. The central link is **exactly identity**.

For a direction $\sigma$ and midpoint $z+a r$, let $Z_f$ be the log of the transformed link and $Z_f^I$ the corresponding log after inverting all four coordinates about $z$, including orientation reversal. In this ball
$$
 \begin{split}
 |Z_f|+|Z_f^I|&\le C a^2(1+|r|),\\
 (Z_f-Z_f^I)/2
   &=\frac{a^3}{3}\sum_{\nu,\lambda}
                 r_\nu r_\lambda (\nabla_\lambda\mathcal F_{\nu\sigma})(z)
           +O\big(a^5(1+|r|)^m\big)                                \tag{5}
 \end{split}
$$
with some fixed $m$, where $\nabla$ is the covariant derivative. To see this, in radial gauge at origin the connection satisfies
$$
    \mathcal A_\sigma(x)=\int_0^1 t\,x_\nu\mathcal F_{\nu\sigma}(t x)\,dt
        =\tfrac12 x_\nu\mathcal F_{\nu\sigma}(0)
          +\tfrac13 x_\nu x_\lambda\nabla_\lambda\mathcal F_{\nu\sigma}(0)
          +O(|x|^3)
$$
with repeated indices summed. The first equality follows by differentiating $t\mathcal A_\sigma(tx)$ and using $x\cdot\mathcal A=0$. Parallel transport over the link agrees through degree three with integrating this expression, since the integrand in the unit interval parameter starts in degree two. Midpoint averaging of $r_\nu r_\lambda$ adds $\delta_{\nu\sigma}\delta_{\lambda\sigma}/12$, killed by antisymmetry. Inversion is replacement of $a$ by $-a$ in the transport on the lifted segment. Thus all even degrees, including degree four, cancel. The remainder follows by differentiating the transport equation and the logarithm through five orders on a smaller fixed ball. Each derivative costs at most a fixed polynomial in $1+|r|$. Outside the ball polynomial bounds against exponential tails in (1) suffice.

Let $G_e$ be the derivative of $F_L$ in the link log at the transformed field. Inversion negates this derivative at the inverted field. Hence
$$
 \begin{aligned}
 G_e(Z)
 &=\tfrac12\big(G_e(Z)-G_e(Z^I)\big)\\
 &=\sum_f H_{ef}(Z_f-Z_f^I)/2 + O_{\mathcal A,\epsilon,\rho}(A a^5).
                                                                    \tag{6}
 \end{aligned}
$$
For the error, integrate the Hessian along the segment, and compare it to the flat one using the third derivative in (1). Near the link the two factors in the error are $O(a^2)$ and $O(a^3)$ times polynomials in the two displacements, by (5). The exponential of minus their maximum pays both sums. If either link is outside the chosen ball the error is exponentially small in $L$. This estimate is what gains a second power of $1/L$ over a direct first-order comparison.

Insert (5). For $\sigma=\mu$ only $\nu=\lambda\ne\mu$ contributes. For $\sigma\ne\mu$ only the cross moments contribute, with $\nu=\mu$, $\lambda=\sigma$ since $\mathcal F_{\sigma\sigma}=0$. Their curvature sign is opposite. Thus (4) gives
$$
 \begin{aligned}
 G_e(Z)&=\frac{a^3}{3}\sum_{\nu\ne\mu}
     (B_{\mu\nu}-D_{\mu\nu})(\nabla_\nu\mathcal F_{\nu\mu})(z)+O(A a^5)\\
       &=-a^3\sum_{\nu\ne\mu}\bar h_{\mu\nu}
                    (\nabla_\nu\mathcal F_{\nu\mu})(z)+O(A a^5).        \tag{7}
 \end{aligned}
$$

For the variation along $t\mathcal A$, $0\le t\le1$, choose this gauge separately for each central link and each value of $t$. **Freeze** the gauge in taking the variation. In the total differential, each individual pairing of a link derivative and its variation is unchanged by a fixed gauge transformation, by the chain rule for the product of the link isometries. At the central link the variation in log coordinates is $a\dot{\mathcal A}_\mu(z)+O(a^3)$. Indeed transport along each subsegment of that radial line is identity, and the midpoint rule applies to the conjugated variation. All constants are uniform in $t$.

Sum (7) paired with these variations over links. The error per link is $O(A a^6)$, hence $O(A a^2)$ in total. The midpoint quadrature has the same order of error. Covariant integration by parts identifies the main term with the derivative of the right side of (3). Integrating from zero to one proves (3). This argument only needs estimates on connections in a bounded smooth family.

## 4. The quantized test is covered

Here is an explicit check that the single-plane flux of [the determinant calculation](WILSON_RADIAL_DETERMINANT.md#3-a-flux-on-a-growing-torus) is included. On the unit square in coordinates $x=x_\mu,y=x_\nu$ use $\mathcal A_\nu=2\pi x\,i$ and all other components zero, with seam link factor $e^{-2\pi y i}$ at the $x$ boundary. Take a smooth change of frame $g$ equal to 1 near $x=0$ and $e^{2\pi y i}$ near $x=1$. It exists in $SU(2)$. First move from 1 to $j$ in their great circle, then from $j$ to $e^{2\pi y i}$ in the great circle spanned by these two perpendicular unit quaternions. Use smooth interpolation parameters constant near each join. This is periodic in $y$.

The transformed connection $g\mathcal A g^{-1}-dg\,g^{-1}$ is smooth across the seam because near $x=1$ the component becomes $2\pi(x-1)i$. Its transports are the periodic gauge transform of the stated lattice links, including the final seam factor. Its curvature has constant norm $2\pi$ in the chosen plane and vanishes in the others. Equation (3) proves the assertion. This use of a contractible circle loop in the full group avoids treating a seam of large link angles by a small-angle expansion.

## 5. A flat conditional correlation for a normalized final observation

Let the marginal density $I(V)$ come from an arbitrary positive finite input law and a final level of conditionally independent observations with densities proportional to
$\exp(b\,m_e V_e\cdot B_e)$, including their input-dependent normalizers. The centers and nonnegative bounded masses are computed on the earlier fields. Let $F_L=-\log I$. In the conditional law of those fields given the **entire** final field $V=1$, define $X_e=m_e\,\operatorname{Im} B_e$. Then on one color at identity,
$$
 H_{ef}=b\,\mathbf1_{e=f}\,\mathbb E[m_e\operatorname{Re}B_e]
                            - b^2\operatorname{Cov}(X_e^1,X_f^1).
$$
This follows by two differentiations of the final exponential in left coordinates. The normalizers are retained in the conditional law. Their derivatives in $V$ vanish. The on-site term vanishes in (2), giving the exact finite-volume identity
$$
 \boxed{\displaystyle h_{\mu\nu}(L)=\frac{b^2}{2}\sum_{f\parallel e}
               r_\nu^2\operatorname{Cov}(X_e^1,X_f^1),\qquad e\parallel\mu .} \tag{8}
$$
This last algebraic identity needs no decay assumption. Interpreting it as the uniform flux response with error (3) does need the invariances and (1). In particular even if the flat sum is small, estimates near flatness and control at rough fields remain separate issues in a long iteration.

## 6. Finite checks

For a word tracing a closed lattice path, the Hessian of the sum of its translated Wilson prices at identity is the translation sum of the outer product of its signed link list. Let $A_{ij}$ be the signed area obtained by summing the $j$ coordinate of the midpoints of its $i$ edges with traversal signs. For boxes wider than the path differences, the unperiodized second moments are $B_{ij}=-2 A_{ij}^2$, $D_{ij}=A_{ij}^2$. Expand the products of midpoint differences, use vanishing signed counts and $A_{ij}=-A_{ji}$. The [script](scripts/wilson_flux_ward.py) checks both identities on 4,944 ordered plane tests, including the 79 detours against the straight double in each direction. It also evaluates the same 412 loops on the noncommuting constant connection $(0,i,j,k)$, averaging over inversion. The leading summed price is 3504. Mean absolute errors times $L^2$ range from 19.9798 to 20.0001 at $L=32,64,128,256,512$, with [matching enclosures](data/wilson_flux_ward.json) at 160 and 256 bits. The [Lean file](UnifiedTheory/Audit/WilsonFluxWard.lean) treats selected algebraic steps. Neither finite calculation replaces (1) or the continuum estimate.
