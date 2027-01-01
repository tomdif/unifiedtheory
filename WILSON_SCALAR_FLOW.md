# From scalar Euclidean modes to Wilson transfer decay

24 December 2026 AST · Proof for review · [Gemini Route D Wave 42](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE42_ENDPOINT_66_67_AND_POINCARE_SCALE_BRIDGE.md) · [Sparse purity](WILSON_SPARSE_PURITY.md) · [Interval replay](scripts/wilson_scalar_flow.py) · [Results](data/wilson_scalar_flow.json)

## 1. Claims and scope

Use the isotropic $SU(2)$ Wilson weight $\exp(b\sum_p\chi(U_p))$, $\chi=\operatorname{Tr}/2$, $b>0$, probability Haar and unit three-sphere link metric. All rates are per tick. The scalar energy is the expected sum of squared link gradients. This note gives two implications.

* On an infinite-time cylinder with a finite spatial torus, let $\lambda>0$ be a Poincaré lower bound on smooth **gauge-invariant scalar cylinders**. Then the full physical transfer gap satisfies
$$
 \boxed{\displaystyle
       \gamma\ \ge\ \sup_{Q>\lambda}
       \sqrt{\lambda/Q}\ \operatorname{arcosh}
                            \left(1+\frac{Q-\lambda}{3b}\right).}     \tag{1}
$$
This is asymptotic to $\sqrt{2\lambda/(3b)}$ at small $\lambda/b$. No conditional one-slice constant is required.
* A finite criterion needs only the low scalar spectral weight of **one observable** on the $2L\times(4L)^3$ box, as two opposite seams vary with a single common parameter. For example, at $b=2.30$, $L=8192$, a scalar gap of at least $0.000111341$ in its symmetry sector, uniformly in that parameter, would give $\gamma_M\ge8.40/16384$ on every spatial cube $M\ge32768$. Even some weight below the threshold is allowed. See §§4–5.

The hypotheses in these two statements are open at weak coupling. Neither a gap of the one-form Laplacian nor positivity of a pointwise curvature matrix is assumed. The proof uses nonnegativity of the weighted Hodge Laplacian, an angular resolvent estimate and a contour integral which keeps only scalar spectral data near zero.

**Box correction.** Equation (2.10) of W42-2B controls a legitimate ratio on time $2L$ with spatial sides $2L$. The quantitative induction of [sparse purity §2](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides) uses spatial sides *twice* the starting time. Setting its $t=2L$ thus requires $4L$. The swap in its first spatial step uses that specific side. Also the $E/A$ in [the binary test](WILSON_BINARY_CUBE.md#1-a-single-finite-size) contains an additional rectangle, its Perron value and a sector separation. A small log purity on the square alone does not verify those hypotheses by the cited steps. The numerical comparisons below use the full larger volume. [Route E Wave 52, Patch D42-3](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE42D_AND_60_61_66.md) now flags the same mismatch and gives the factor-eight adjustment for the original one-form method.

## 2. A weighted resolvent estimate without a one-form gap

For now work on a finite product of link manifolds. The action $S$ is minus the log density up to a constant. Use the nonnegative scalar generator $L_0=d^*d$ in the weighted space and the one-form operator
$$
      A=dd^*+d^*d=\nabla^*\nabla+\operatorname{Ric}+\operatorname{Hess}S .
$$
The adjoints here use the Gibbs measure. On this compact manifold the identities follow on smooth sections by integration by parts and commuting covariant derivatives. In particular $A\ge0$ and $A\,df=dL_0f$. The diagonal in the link index can be unbounded. Only the off-diagonal blocks $M_{ij}=(\operatorname{Hess} S)_{ij}$ will enter the propagation constant. A partial generator on a subset of links with the exterior frozen has the same properties on its interior product.

Assign to the links real positions $r_i$ with $|r_i-r_j|\le1$ on coupled pairs. Suppose for every $\mu\ge0$ that
$$
 \max_i\sum_{j\ne i}\|M_{ij}\|_\infty
             [\cosh(\mu(r_i-r_j))-1]\le J(\cosh\mu-1).               \tag{2}
$$
The block norms use the operator norm on tangent spaces. For the Wilson time coordinate, or wrapped distance of the link midpoint to a seam, take $J=3b$. Indeed a mixed plaquette derivative is bounded by the product of the two tangent lengths, by quaternion multiplication and projection onto the real axis. Each temporal link has twelve incidences at distance change at most $1/2$. A spatial link has four such incidences and two at change at most 1. The other incidences have zero change. Use $\cosh(\mu/2)-1\le(\cosh\mu-1)/4$. These counts allow arbitrary weakening of individual plaquettes. Spatial sides at least 4 suffice.

Fix $Q>\lambda>0$, $0<\delta<Q-\lambda$, and put
$$
      \mu=\operatorname{arcosh}\big(1+(Q-\lambda-\delta)/J\big).
$$
Write $z=Q e^{2i\theta}$ with $|\theta|<\pi/2$, $u=\cos\theta>0$, $v=\sin\theta$. For sections $f,g$ supported in link coordinates separated by $D$ in the sense $\inf r(\operatorname{supp} f)-\sup r(\operatorname{supp}g)\ge D$, we claim
$$
 |\langle f,(A-\lambda+z)^{-1}g\rangle|
       \le \frac{e^{-u\mu D}}{u\delta}\|f\|\,\|g\| .                 \tag{3}
$$

**Proof.** Let $W_i=e^{u\mu r_i}$ and $U_i=e^{-iv\mu r_i}$. Compare the Hermitian part of $e^{-i\theta}WAW^{-1}$ to the nonnegative operator $u U A U^*$. The diagonal cancels. At $x=\mu(r_i-r_j)$ the multiplier of the remaining block is
$$
 u\cosh(ux)-iv\sinh(ux)-u e^{-ivx}=u F(x).
$$
Here $F(0)=F'(0)=0$ and $F''-u^2 F=e^{-ivx}$. Therefore
$$
 |F(x)|\le\int_0^{|x|}\sinh(u(|x|-y))\,dy/u
       =(\cosh(ux)-1)/u^2\le\cosh x-1 .
$$
The last inequality follows by the power series, including arbitrarily small $u$. The block Schur test and (2) bound the difference by $uJ(\cosh\mu-1)$. The scalar shift contributes $u(Q-\lambda)$ to the real part. This leaves $u\delta$. The unweighted inverse exists off the negative real cut, and the link weights are bounded and invertible on every finite volume. Undoing the weights proves (3). In particular no inverse estimate on a projected bundle is needed.

## 3. A contour that sees just the scalar modes

Take real smooth centered scalar readings $F,G$ whose gradients have the ordered separation in (3). Let $\nu_{FG}(dx)=\langle F,E_{L_0}(dx)G\rangle$. Its total variation is at most $\|F\|_2\|G\|_2$. Intertwining on exact forms gives
$$
 h(z)=\langle dF,(A-\lambda+z)^{-1}dG\rangle
            =\int\frac{x}{x-\lambda+z}\,d\nu_{FG}(x).               \tag{4}
$$
Take $k\ge0$ integral, $y\ge1$, $P=\mu D-ky\ge0$, and the entire function
$$
 \Phi(z)=(1+z/Q)\cosh(P\sqrt{z/Q})
       \left(\frac{\sinh(y\sqrt{z/Q})}{y\sqrt{z/Q}}\right)^k .
$$
All factors are even in the square root, and the quotient has value 1 at zero. Then
$$
 \boxed{\displaystyle
 \left|\Phi(\lambda)\langle F,G\rangle-
   \int_{[0,\lambda+Q]} \Phi(\lambda-x)\,d\nu_{FG}(x)\right|
   \le C_{\rm arc}\|dF\|_2\|dG\|_2,\qquad
 C_{\rm arc}=\frac{2Q}{(Q-\lambda)\delta\,y^k}.}                   \tag{5}
$$

Integrate $\Phi(z)h(z)/(z-\lambda)$ on the positively oriented circle $|z|=Q$, dividing by $2\pi i$. For a fixed spectral value $x>0$ the two residues, when present, are $\Phi(\lambda)$ and $-\Phi(\lambda-x)$. For $x=0$ the two displayed contributions in (5) cancel. The zero at $-Q$ cancels a possible boundary pole. For interchange with the spectral integral, on the circle use
$$
       |x/(x-\lambda+z)|\le 1+(Q+\lambda)/((Q-\lambda)u).
$$
Indeed the real part of $e^{-i\theta}(x-\lambda+z)$ is $u(x+Q-\lambda)$. The factor $|1+z/Q|=2u$ makes this integrable. For the actual circle estimate, $|\cosh(Pe^{i\theta})|\le e^{Pu}$ and $|\sinh(ye^{i\theta})|\le e^{yu}$. Thus $|\Phi(z)|\le 2u e^{\mu D u}/y^k$, cancelling the growth and the endpoint singularity in (3). This proves (5).

On $0\le x\le\lambda$, $0\le\Phi(\lambda-x)\le\Phi(\lambda)$. On $\lambda\le x\le\lambda+Q$, $|\Phi(\lambda-x)|\le1$ by the ordinary cosine and sinc bounds. Consequently the part above $\lambda$ costs only $\|F\|_2\|G\|_2$. Below $\lambda$ one must keep the scalar spectral weight, with its sign. The $k$ extra factors suppress the contribution of the arc without introducing a growing power of $D$.

## 4. Only the symmetric sum of two seam energies

On a time circle of length $2L$, take planes halfway before slices 0 and $L$. Write $V$ for the spatial volume. Let $H_0,H_1$ be $b$ times the sums of the $3V$ temporal plaquette readings crossing the respective planes. Multiply the two contributions in the log Boltzmann weight by the **same** $s\in[0,1]$ and denote the resulting law by $\mu_s$. For centered readings $F=H_0-\mathbb E_s H_0$, $G=H_1-\mathbb E_s H_1$ use $D=L-1$. Put
$$
       W_\lambda=\int_0^1
       \|E_{L_{0,s}}((0,\lambda))(F+G)\|_{L^2(\mu_s)}^2\,ds .       \tag{6}
$$
The observable here is gauge invariant, invariant under the half-period exchange, under spatial translations and cubic symmetries, and under center changes preserving every plaquette. Only the spectrum in its own cyclic space is relevant.

With the ordinary transfer at $s=1$ let $\Lambda$ be its top eigenvalue, $Z(2L)$ its power trace, and $z(2L)=Z(2L)/\Lambda^{2L}$. Then
$$
 \boxed{\displaystyle
    1-\frac{1}{z(2L)}
     \ \le\ \frac{W_\lambda}{4}
            + B,\qquad
    B=\frac{V(3b+42 b^2 C_{\rm arc})}{\Phi(\lambda)}.}             \tag{7}
$$

**Proof of the geometric part.** Write $T$ for the ordinary transfer, $T_s$ for one step with the temporal faces weighted by $s$ and the ordinary spatial half weights. With the usual gauge projection these operators are positive and symmetric. At $s=0$ the step is rank one. Set
$$
       M_s=T^{(L-1)/2} T_s T^{(L-1)/2},\qquad
       e_s=M_s/\|M_s\|_{\rm HS}.
$$
Fractional powers in this expression are just spectral powers. Cyclicity gives the partition with separate strengths $s,t$ as $\operatorname{Tr}(M_s M_t)$. Differentiating its log in both strengths and restricting to $t=s$ gives
$$
                \|e'_s\|_{\rm HS}^2=\operatorname{Cov}_s(H_0,H_1)
                         =:C_s\ge0 .                              \tag{8}
$$
Equivalently expand the norm derivative and use the two first derivatives of the trace. This is a localized form of the [purity response argument](WILSON_PURITY_RESPONSE.md). At $s=0$, $e_0$ is a rank-one orthogonal projection. Since $e_1=T^L/\sqrt{Z(2L)}$, $0\le\langle e_0,e_1\rangle\le1/\sqrt{z(2L)}$. Consequently
$$
      1-1/z(2L)\le 1-\langle e_0,e_1\rangle^2
          \le\|e_1-e_0\|_{\rm HS}^2\le\int_0^1 C_s\,ds .
$$
No bound at unequal seam parameters occurs.

**Proof of the analytic part.** In (5) the low interval contributes at most $\Phi(\lambda)\|E((0,\lambda))(F+G)\|^2/4$. Indeed $\nu_{FG}=(\nu_{F+G,F+G}-\nu_{F-G,F-G})/4$ for real functions and the multiplier there is nonnegative. Constants have been removed. The high interval costs at most $\operatorname{Var}_s H_0$ by exchange symmetry. Each gradient square is bounded in sum by $42 b^2 V$, since each of $V$ axial links meets six terms and $6V$ spatial links meet one each. Finally
$$
 \int_0^1 \operatorname{Var}_s H_0\,ds
 \le\int_0^1(\operatorname{Var}_s H_0+C_s)\,ds
 =\mathbb E_1 H_0-\mathbb E_0 H_0\le3bV .
$$
The unused temporal links at zero strength are independent Haar, so the last subtracted expectation vanishes. Combining with (8) proves (7).

One may replace $W_\lambda$ by the smaller quantity with each squared spectral amplitude in (6) weighted by $\Phi(\lambda-x)/\Phi(\lambda)$. This is useful when modes cluster just below the threshold. A simple sufficient condition for $W_\lambda=0$ is the scalar Poincaré inequality with constant $\lambda$ in the indicated symmetry sector for almost every $s$. A uniform lower bound for the gauge-stabilized operator of W42-2B on **this shape** implies that scalar condition, since the penalty annihilates exact gradients of gauge-invariant functions. The converse is unnecessary.

## 5. Quantitative sparse test

Use spatial sides $4L$, $L\ge500$. Define $h_2(x)=2\log(1+e^{-x})-\log(1+e^{-2x})$. For any $x\ge11$ it suffices that
$$
                  B+W_\lambda/4\le1-e^{-h_2(x)/2}.                \tag{9}
$$
Indeed $2\log z(2L)-\log z(4L)\le2\log z(2L)\le h_2(x)$. With $t=2L$ the [sparse theorem](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides) gives on every spatial cube $M\ge4L$
$$
       \gamma_M\ge (x-3.01)/(2L),\qquad
       z_M(T)-1\le \exp(-(x-3.01)T/(2L))\quad(T\ge M/2) .
$$
This also gives the fixed-coupling vacuum and exclusion on periodic local limits under the transfer hypotheses of that argument.

Here are sufficient values for $b=2.30$, $Q=0.2b$, $\delta=0.004b$, $k=9$, $y=4$, $\lambda=C b(\log L/(L-1))^2$. The second and third columns specify the same input, with the third rounded up. The $x$ column uses $W_\lambda=0$. Alternatively the final column gives a sufficient upper bound on $W_\lambda$ at $x=11$ using the exact formula for $\lambda$.

| $L$ | $C$ | Sufficient scalar lower bound | $-\log B$ at least | $x$ | Allowed $W_\lambda$ for 11 |
|---:|---:|---:|---:|---:|---:|
| 512 | 96 | 0.032907373 | 13.9000 | 13.89 | 0.000063129 |
| 1024 | 64 | 0.006757834 | 12.6450 | 12.64 | 0.000053911 |
| 2048 | 52 | 0.001659327 | 12.3663 | 12.36 | 0.000049766 |
| 4096 | 44 | 0.000417529 | 11.5116 | 11.50 | 0.000026756 |
| 8192 | 40 | 0.000111341 | 11.4150 | 11.41 | 0.000022691 |
| 32768 | 35 | 0.000008106 | 11.2990 | 11.29 | 0.000017268 |
| 65536 | 34 | 0.000002240 | 11.8290 | 11.82 | 0.000037647 |

At $L=8192$ the old numerical target $16b(\cosh(6\log L/(L-1))-1)$ is over 7.2 times this scalar threshold. The shape and the spectral hypotheses have both changed. This comparison concerns sufficient inputs only. No measured Wilson eigenvalue is used.

**Asymptotic cost.** At fixed $b$, any constant $C>27/2$ in this formula for $\lambda$ eventually suffices if $W_\lambda=0$. Take $k=0$, first fix $Q/b>0$ small, then fix $\delta/Q>0$ small. The limit of $\mu(L-1)\sqrt{\lambda/Q}/\log L$ can be made as close as desired to $\sqrt{2C/3}>3$. The numerator in (7) is $O_b(L^3)$, proving the assertion. At varying $b$ its factor $b$ must also be tracked for these fixed ratios. This criterion still carries a logarithmic cost in length.

## 6. The infinite-time argument for (1)

Let $\nu$ be the infinite-time stationary Wilson law on a fixed spatial torus. For centered smooth gauge-invariant cylindrical $f$ suppose
$$
             \lambda\|f\|_{L^2(\nu)}^2\le\|df\|_{L^2(\nu)}^2 .
$$
This is an assumption on the joint law, with all temporal links retained. We justify application of (5) without adding any finite-interval uniform gap assumption.

Take an interval of links $I_n$ with time midpoints between $-n$ and $n$. Keep all other variables fixed and use the conditional scalar generator $L_n$ on $I_n$. It is a direct integral of reversible finite-product generators in $L^2(\nu)$. The finite Wilson conditional specification follows by conditioning the stationary transfer law on the two ends. All finite-product identities, including (5), apply after integration, with the same constants. For fixed smooth local $f$ whose support is in $I_n$ write $f_t=e^{-tL_n}f$. It depends on $I_n$ and only one boundary layer outside, is smooth there for finite time by the smooth finite-product heat equation with parameters, and is gauge invariant by equivariance. Its global mean remains zero.

For each fixed $\tau$ one has
$$
        \sup_{0\le t\le\tau}\|d_{I_n^c} f_t\|_2\longrightarrow0 .     \tag{10}
$$
Here are details. With $r_i$ the distance in time from the initial support and $W_i=e^{r_i}$, the real part of $W A_n W^{-1}$ is at least $-J(\cosh 1-1)$ by (2) and $A_n\ge0$. Differentiating the squared weighted heat norm and using $d_{I_n} f_t=e^{-t A_n}d_{I_n}f$ gives
$$
   \|W d_{I_n}f_t\|_2\le e^{J(\cosh 1-1)t}\|df\|_2 .
$$
Differentiate the scalar heat equation in a fixed exterior variable. The initial derivative is zero. Only the drift changes, with source minus the mixed exterior-interior action Hessian applied to $d_{I_n} f_t$. The operator norm of that rectangle is bounded by $18b$ by the six faces per link with three other links each. It uses interior links in the outermost layer, where $r_i\ge n-O_f(1)$. Duhamel and the conditional scalar contraction, also on the exterior tangent coefficients, prove (10) with bound $18b\tau\exp(J(\cosh1-1)\tau-n+O_f(1))\|df\|_2$. Integration uses the same exterior marginal throughout.

Now
$$
   \partial_t\|f_t\|_2^2=-2\|d_{I_n}f_t\|_2^2
       \le -2\lambda\|f_t\|_2^2+2\|d_{I_n^c}f_t\|_2^2.
$$
Thus $\limsup_n\langle f,e^{-\tau L_n}f\rangle\le e^{-\lambda\tau}\|f\|^2$ by using time $\tau/2$. For $0<\epsilon<\lambda$, the limiting upper spectral weight of $f$ for $L_n$ in $[0,\lambda-\epsilon]$ is bounded by $e^{-\epsilon\tau}\|f\|^2$ for every $\tau$, hence vanishes. This includes any projection onto the frozen zero modes. Apply the same reasoning to both readings in (5). With $D$ fixed, the contribution up to $\lambda-\epsilon$ vanishes by Cauchy–Schwarz. On $[\lambda-\epsilon,\lambda+Q]$ the multiplier is bounded by $\Phi(\epsilon)$. Let $\epsilon\downarrow0$ to conclude
$$
      \Phi(\lambda)|\operatorname{Cov}_\nu(F,G)|
              \le\|F\|_2\|G\|_2+C_{\rm arc}\|dF\|_2\|dG\|_2 .      \tag{11}
$$
Here the two readings are centered. The estimates hold separately for any prescribed finite separation.

Choose the transfer ratio $f=\Omega_1/\Omega_0$ of a normalized first excited eigenfunction to the positive vacuum. Smoothness and compactness at fixed finite spatial size give a finite gradient norm. The function is gauge invariant and has mean zero and variance one under $\Omega_0^2$ times Haar. Its covariance with its translate by $D$ is exactly $e^{-\gamma D}$. A missing second positive eigenvalue gives infinite rate directly. Apply (11) with $k=0$, let $D\to\infty$, then $\delta\downarrow0$, and take the supremum in $Q$. This proves (1). The small-ratio upper asymptotic follows from $\cosh t\ge1+t^2/2$. Taking $Q=\sqrt{\lambda b}$ proves the matching lower asymptotic.

### Checks and boundary of the result

The [Python replay](scripts/wilson_scalar_flow.py) uses Arb and checks the finite inequalities, angular estimates on a grid, and the small-mass normalization on a one-dimensional Gaussian chain with $J=2$. Run with the option --check and either --bits 192 or --bits 320 to compare to the [record](data/wilson_scalar_flow.json). A sufficient scalar lower bound in the table is a premise. Proving (6) small on the interacting Wilson law and maintaining a physical scale in a nontrivial continuum construction are separate open tasks.

The [Lean module](UnifiedTheory/Audit/WilsonScalarFlow.lean) checks 16 scalar identities and inequalities used in the proof. [Axiom queries](scripts/CheckWilsonScalarFlow.lean) cover these calculations only.
