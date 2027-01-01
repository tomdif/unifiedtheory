# Transporting Wilson curvature through multiple crossings

27 December 2026 · Proof for review · [One step](WILSON_MIDPOINT_DOMINATION.md) · [Product bound](WILSON_MIDPOINT_JACOBIAN.md) · [Related strip estimate](WILSON_CURVATURE_AVERAGES.md)

## 1. Result

Choose $k$ consecutive steps in temporal gauge with midpoints $Z$ as in [the product calculation](WILSON_MIDPOINT_JACOBIAN.md#1-setting-and-trace-costs). At each step split the transverse slots into tested $A$ and untested $B$. The choices can be different on each step. On $A$ use the imaginary plaquette curvatures in this common frame
$$
       F_e=\operatorname{Im}(Y_e X_e^{-1}).
$$
Choose arbitrary measurable real three-vectors $a_e$ depending on the entire $Z_B$ of their step only. Then
$$
  \boxed{\displaystyle
     \mathbb E\exp\sum_{\ell=1}^k\sum_{e\in A_\ell}
       \left[a_{\ell e}(Z_{\ell B_\ell})\cdot F_{\ell e}
                  -\left(\sqrt{b^2+|a_{\ell e}|^2}-b\right)\right]
                                             \le C_{\rm time}.}         \tag{1}
$$
The cost is one in stationary time, and at most $z(p-k)/z(p)$ for a circle of $p>k$ ticks. If $a_e$ transforms by conjugation at the initial site of $e$ under simultaneous spatial gauges off a set $S$ of sites, the cost in the periodic case is also bounded by $H^{|S|k/p}$, $H=100e^6(1+b)^3$. One may in particular use $S=\varnothing$ whenever the coefficients transform under all gauges. The test (1) is an expectation over the joint process. For one step the [conditional version](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on) is available.

Indeed at fixed $Z_B$ use the midpoint maps $\Phi(Z)=Z$ and $\Psi$ equal to the identity on $B$ and $R_e^{-1}Z_e$ on $A$, where $R_e=(b-a_e)/\sqrt{b^2+|a_e|^2}$ in scalar and imaginary coordinates. This is an isometry by iterated integration. Integrate the tested midpoints in [the two substitutions](WILSON_MIDPOINT_JACOBIAN.md#2-two-independent-changes-of-variables-on-one-step). The tested factors of the resulting kernel become $K(X_e,R_e Y_e)$ where $K(x,y)=\exp(b(\operatorname{Re}(yx^{-1})-1))$. On writing $s=\sqrt{b^2+|a|^2}$, the pointwise comparison is
$$
          K(x,y)\exp(a\cdot\operatorname{Im}(yx^{-1})-(s-b))
                         \le K(x,Ry).
$$
This follows by replacing $s(\operatorname{Re}(Ryx^{-1})-1)$ by the larger expression with $b$ in place of $s$. Use the positive cyclic or stationary integral and (3) of the product calculation. For the extra gauge assertion the midpoint integration is invariant under the induced orthogonal changes, and the hypothesis on $a$ gives exactly the required simultaneous invariance of each integrated modified kernel.

## 2. Paths of untested links

Normalize any untested midpoint by $\widehat Z=Z/|Z|$ with a convention on its null set. On each step take any paths of these normalized links from one common spatial root $o$ to the tails of the tested slots, writing $D_{\ell e}$ for the products. The paths can overlap, wind or repeat edges arbitrarily. Gauge-covariant measurable choices using untested slots are allowed. Let $\beta_{\ell e}$ be real deterministic weights, and define the root vector
$$
       L=\sqrt b\sum_{\ell,e\in A_\ell}\beta_{\ell e}
                           D_{\ell e}F_{\ell e}D_{\ell e}^{-1},
       \qquad v=\sum_{\ell,e\in A_\ell}\beta_{\ell e}^2 .
$$
The temporal gauge compares these spatial roots by the intervening time path. For any unit imaginary $u$ and real $\lambda$,
$$
             \mathbb E e^{\lambda u\cdot L}\le
                            C_{\rm time} e^{\lambda^2 v/2},
           \qquad
             \mathbb P(|L|\ge r)\le6 C_{\rm time}e^{-r^2/(6v)}         \tag{2}
$$
for $r>0$, $v>0$. Use $a_{\ell e}=\lambda\sqrt b\,\beta_{\ell e}D_{\ell e}^{-1}uD_{\ell e}$ in (1), with $S=\{o\}$, and $s-b\le |a|^2/(2b)$. For the tail use three coordinates and both signs. In particular for $v\le C R^{-4}$ the $L^q$ norm at fixed $q$ is $O_q(R^{-2})$ in stationary time or for bounded periodic cost. This permits the full four-dimensional square-sum gain when the weights are $O(R^{-4})$ over $O(R^4)$ entries, without a length restriction on these **auxiliary** paths.

The same estimates hold on averaging $L$ over the auxiliary Gaussians conditional on the fine field, by Jensen. This gives an observable of that field alone. It is the transport averaged over the noisy midpoints, not the transport along the original links. For instance let path slots be distinct within one path. Conditionally on $X,Y$ their adjoint matrices factor in expectation. A single adjoint mean for $M=(X+Y)/2\ne0$ equals $\gamma_b(|M|)\operatorname{Ad}_{M/|M|}$ for a real scalar of modulus at most one. Indeed after removing the deterministic unit rotation, conjugation invariance implies a scalar mean. The attenuation can compound on a long path. Formula (2) does not discard this attenuation or imply the same estimate for arbitrary paths along the first slice.

## 3. A general family of coefficients

If $\sum |a_{\ell e}|^2\le b v$ almost surely, (1) gives $\mathbb E\exp(\lambda\sum a_{\ell e}\cdot F_{\ell e})\le C_{\rm time}\exp(\lambda^2 v/2)$ for arbitrary real $\lambda$. One may also average the coefficients conditionally on the field before applying this last conclusion. Without a deterministic square budget (1) is a compensated estimate, including a penalty inside the exponential. The [ordered argument](WILSON_ORDERED_CURVATURE_TWISTS.md) accommodates coefficients using other tested links earlier on the same step.
