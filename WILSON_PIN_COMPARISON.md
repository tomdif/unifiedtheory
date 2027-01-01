# The fine Poincaré constant survives a compact radial pin

[Gemini Route C, Wave 4, (1.2)](mass_gap_swarm_20261221/route_c_crossover/WAVE4_GAUGE_BRIDGE_AND_CLUSTER.md) · [Nine-path map and posterior estimates](WILSON_SYM9_ATTENUATION.md) · [Transfer interpretation](WILSON_SHARP_PIN.md#6-from-the-bridge-to-a-tick-energy) · [Checks](scripts/wilson_pin_comparison.py)

For the unnormalized nine-path composition with the bounded radial input below, the optimal fine Poincaré constant at **each specified pin** differs from the unpinned constant by a factor tending to one. This includes unrestricted functions, the subgroup fixing the coarse representatives and the original neutral invariant functions, comparing like classes on the two measures. The estimate is multiplicative even for an arbitrarily slow fine mode. In particular the pin cannot supply a large improvement in the difficult fine constant of Route C by itself.

## 1. Statement

Let $N=3n^3$, $L=2^k\mid n$, $n\ge 2L$, $m=N/L^3$, $b\ge1$, $0<s<1$ and $v=s(1-s)/b$. The [ordinary stationary Wilson bridge](WILSON_SHARP_PIN.md#6-from-the-bridge-to-a-tick-energy) has density
$$
 p(x)=\int \gamma_a(x)\,d\lambda(a),\qquad
 \gamma_a=\mathcal N(a,vI_{4N}),\qquad |a_e|\le1.
$$
Indeed $a=(1-s)U_0+sU_1$. We allow **any** mixing probability with this bound, including the one obtained with fixed exterior cuts. Use $Y_e=\chi_c(X_e)=X_e/\sqrt{1+c|X_e|^2}$ with $c\ge1$. Form $B_j$ by the $k$ nine-path doublings of [§1 here](WILSON_SYM9_ATTENUATION.md#1-the-precise-nonlinear-map), using shortest transverse connectors in either order, or any fixed mixture of their orders. Use no intermediate normalization. The likelihood at $V\in (S^3)^m$ is
$$
 T_V(x)=\prod_j k_{\kappa B_j(x)}(V_j),\qquad
 k_h(u)=\frac{e^{h\cdot u}}{\int_{S^3}e^{h\cdot z}\,dz},\qquad \kappa\ge0
$$
with probability Haar. Set $p_V=T_Vp/\int T_Vp$.

For a positive density $q$ let $C_H(q)$ be the least constant in $\operatorname{Var}_q f\le C_H(q)\mathbb E_q|\nabla f|^2$ on $H$-invariant functions, with the ambient Euclidean gradient. Use the trivial group for all functions. More generally take a compact orthogonal symmetry group of the center law acting equivariantly on the blocks by coordinate permutations and orthogonal transformations. This includes fine gauges and flat center flips for the stationary law. A flat sign field gives the same endpoint sign on the paths of an individual block since their lifts have the same displacement. A fixed $V$ need not itself be invariant.

As $L\to\infty$ suppose
$$
 \log(n(1+\kappa))=o(\sqrt L),\qquad
 (\kappa/b)^2 (5/4)^k=o(L^{3/2}).
 \tag{1}
$$
Uniformly in $s,V,c$ and the allowed center laws and symmetries,
$$
 \boxed{\quad C_H(p_V)=(1+o(1))C_H(p).\quad}                    \tag{2}
$$
The same comparison holds for every fixed or varying index of the variational spectrum of the gradient form, including multiplicities, by the explicit estimates in §5. In particular (1) covers $L=\exp(c_* b+o(b))$ for $c_*>0$, $\log n=O(b)$, $\kappa=O(b)$ when the indicated dyadic blocking fits. All fine links remain variables, including links at the coarse representatives. A pin specifies a likelihood, never a Dirichlet value for a fine link.

## 2. A pointwise score estimate accounting for repetitions

Write $u=\sqrt L$, assume $u\ge512$, and put $\theta=e^{-u/4}$. Replace each $B_j$ by $\widetilde B_j=(1-\theta/|B_j|)_+ B_j$, zero at zero. This map is 1-Lipschitz and moves its argument by at most $\theta$. Since $|\nabla_h\log k_h|\le2$, the truncated likelihood $t_V$ satisfies
$$
 e^{-d_0}t_V\le T_V\le e^{d_0}t_V,\qquad d_0=2m\kappa\theta .
$$
Average $t_V$ over $x\mapsto gx$, $g\in H$, to obtain $t$. On invariant functions all variational quotients for $t_Vp$ equal those for $tp$, since $|\nabla f|^2$ is also invariant. By equivariance $t$ is a probability mixture of truncated likelihoods at other pins. We use unnormalized measures in quotients, with the variance numerator $\inf_z\int |f-z|^2 q$.

Expand $B_j$ as the expectation of a fine walk product $Q_\gamma$ using deterministic path probabilities. Conjugating and reversing each negative traversal gives the correct order. Repeated occurrences expand separately by distributivity. Let $k_e$ count all traversals of the unoriented bond $e$, $S=\{e:k_e>0\}$, $d=|S|$ and
$$
 A=\sum_e k_e/(1+|x_e|^2).
$$
The endpoints have graph distance $L$, so $d\ge L$. Since $|\chi_c(x)|^2\le 1-(1+|x|^2)^{-1}$ and $\|D\chi_c(x)\|\le (1+|x|^2)^{-1/2}$, multiplicativity gives
$$
 |Q_\gamma|\le e^{-A/2},\qquad
 \|D_e Q_\gamma\|\le k_e (1+|x_e|^2)^{-1/2}e^{(1-A)/2}.
$$

The expected visit matrix of one doubling, indexed by parent and child bonds in positive orientation, has column sums at most $5/4$. For a child along $i$, the longitudinal contribution is $1/4$. Its axial coordinate determines the parent interval, and in each transverse coordinate the possible parent offsets have total weight $1/2$ by parity. For a parent along $j\ne i$, a connector must be in the initial or final $j$ plane. Per plane the parent $i$ coordinate and the offset sign in $i$ are forced, costing $1/4$. In the remaining coordinate, an even child coordinate forces the parent coordinate and allows total weight at most one. An odd coordinate requires a prior transverse displacement, with two possible parent coordinates and total weight at most $1/2$. Thus the two other axes contribute at most $2\cdot 2/4$. This argument holds for both connector orders and each input side is at least four. Multiplication of the nonnegative matrices gives $\sum_j\mathbb E_{\gamma:j}k_e\le\rho=(5/4)^k$ even with repeated visits.

For each $e$, apply weighted Cauchy–Schwarz with weights $k_e$ across outputs and path probabilities, then sum over $e$. The Lipschitz truncation and the bound on $\nabla_h\log k_h$ give almost everywhere
$$
 |\nabla\log t|^2\le 4\mathrm e\,\kappa^2\rho\sum_j
                       \mathbb E_{\gamma:j} A e^{-A}.             \tag{3}
$$
The right side is independent of the pin, so also bounds the squared score of the mixture by convexity. Lipschitz chain rules can equivalently be applied on coordinate lines.

## 3. Rare paths under the original and paired Gaussian laws

We need both $\gamma_a$ and the probability with density proportional to
$$
                 \gamma_a(x)\gamma_{a'}(x)/p(x).                  \tag{4}
$$
The latter arises from two conditionally independent copies of the center given $x$. For either law, condition on all coordinates outside $S$. On $S$ the density is proportional to $\exp[(-|x_S|^2/2+\ell(x_S))/v]$ with $|\ell(x_S)-\ell(0)|\le 3\sqrt d\,|x_S|$. Indeed after factoring out the centered Gaussian from $p$, the gradient of $v$ times the logarithm of the remaining mixture is a posterior mean of centers. Each of its links has norm at most one. This argument on the full set also proves integrability of (4).

Relative to the centered Gaussian the denominator after subtracting $\ell(0)$ is at least $e^{-6d/\sqrt v}$ by Jensen. For the moment of $\exp(|x_S|^2/(8v))$ the numerator is at most $e^{9d/v}16^d$ by $3\sqrt d\,r\le r^2/4+9d$ and the Gaussian integral in $4d$ dimensions. Thus this conditional moment is at most $e^{18d/v}$. Cauchy–Schwarz gives $A\ge d^2/(d+|x_S|^2)$, so
$$
 \Pr(A\le u\mid x_{S^c})\le
 e^{[18d-(d^2/u-d)/8]/v}\le e^{-d^2/(16uv)}.                    \tag{5}
$$
Here $d/u\ge512$. The same estimate holds conditioning only outside the full block by averaging.

If $|B_j|>\theta$, the path probability of $A\le u$ is at least $\theta-e^{-u/2}\ge\theta/2$. Hence under either law the conditional probability of this block event, given its exterior, is at most $e^{-L^{3/2}/(32v)}$. A block is contained within periodic sup distance $2L$ of its start. By the [packing argument](WILSON_SYM9_ATTENUATION.md#3-a-joint-estimate-for-an-entire-coarse-torus), among $l$ blocks we can choose at least $l/C_0$ with disjoint supports, $C_0=3\cdot9^3$. Expose their events by successive conditional expectations. No independence under (4) is required.

Each truncated factor equals one off its block event and is bounded above by $K=100(1+\kappa)^{3/2}$ by the [spherical cap bound](WILSON_SYM9_ATTENUATION.md). Expand the product of $1+K\mathbf 1_{\{|B_j|>\theta\}}$ and subtract one to bound $|t_V-1|$. Thus for $q=\gamma_a$ or the normalized (4), uniformly in the centers,
$$
 \int (1-\sqrt t)^2 q\le \int |t-1|q\le
 \epsilon=\exp\!\left(mK e^{-L^{3/2}/(32C_0v)}\right)-1 .        \tag{6}
$$
This uses averaging over pins only after the uniform estimate.

## 4. A score form bound and the fiber inequality

For the product Gaussian $\gamma_a$, condition outside the links of a single path. Write $E$ for expectation on these links. The Gaussian logarithmic Sobolev inequality gives $\operatorname{Ent}(g^2)\le2v E|\nabla_Sg|^2$. For completeness, under the stationary Gaussian semigroup $P_r$ with generator $v\Delta-(x-a)\cdot\nabla$, the entropy derivative for $P_r h$ is $-v E(|\nabla P_r h|^2/P_r h)$ by integration by parts. The explicit Gaussian average gives $\nabla P_r h=e^{-r}P_r\nabla h$. Cauchy–Schwarz and integration to infinity for $h=g^2+\delta$, followed by $\delta\downarrow0$, give the stated inequality, first on bounded smooth tests and then by approximation. Linearization at one gives the Gaussian Poincaré constant $v$.

Set $z=d^2/(32uv)$. Jensen under the density $g^2/Eg^2$ and (5) yield
$$
 z E[g^2\mathbf1_{A\le u}]
 \le \operatorname{Ent}(g^2)+Eg^2\log E e^{z\mathbf1_{A\le u}}
 \le 2v E|\nabla_Sg|^2+e^{-z}Eg^2 .
$$
For $A>u$, $A e^{-A}\le e^{-u/2}$. Any fine link belongs to at most $C_0$ block supports by the same geometry. Applying (3) and integrating the conditional bound gives
$$
 \int g^2 |\nabla\log t|^2\gamma_a\le
 D\int |\nabla g|^2\gamma_a+\eta\int g^2\gamma_a,\qquad
 D=256\mathrm e C_0\kappa^2\rho v^2/L^{3/2},\quad
 \eta=8\mathrm e\kappa^2\rho m e^{-u/2}.                           \tag{7}
$$

Assume $\epsilon<1$ and $\sqrt D+\sqrt{\eta v}\le1$. For $w=1$ or $t$ let $\bar f_w(a)$ be the normalized mean under $w\gamma_a$. Then
$$
 \int w|f-\bar f_w(a)|^2\gamma_a\le4v\int w|\nabla f|^2\gamma_a.  \tag{8}
$$
For $w=t$ choose a constant $z$ so that $g=\sqrt t(f-z)$ has zero ordinary Gaussian mean. The product rule, (7) and Gaussian Poincaré give
$$
 \|\nabla g\|_{\gamma_a}\le\|\sqrt t\nabla f\|_{\gamma_a}
             +\tfrac12(\sqrt D+\sqrt{\eta v})\|\nabla g\|_{\gamma_a}.
$$
Applying Poincaré once more and minimizing over the constant proves (8). No Poincaré bound on $p$ has entered.

## 5. Transport of the gradient forms in both directions

The additive error in (7) could swamp a very small fine rate. To avoid it, change the test function only on its deviation from a smoothed fiber mean. Take $(w,r)=(1,t)$ or $(t,1)$. Use the original conditional law $d\lambda_x(a)=\gamma_a(x)d\lambda(a)/p(x)$, which remains the conditional law given $x$ after weighting by $w(x)$. Define the linear maps
$$
 h(x)=\int\bar f_w(a)\,d\lambda_x(a),\qquad
 Uf=h+\sqrt{w/r}\,(f-h).
$$
They commute with $H$, preserve constants, and are defined first on bounded smooth tests. Write $\|\cdot\|$ for the $L^2(p)$ norm and $E_w=\|\sqrt w\nabla f\|^2$. Put
$$
 \alpha=\sqrt{\epsilon/(1-\epsilon)},\qquad
 \beta=2\sqrt{N/v}\,\alpha+\sqrt{D+2\eta v}.
$$
Then
$$
 \|\sqrt r\, Uf-\sqrt w f\|\le\alpha\|\sqrt w f\|,\qquad
 \|\sqrt r\,\nabla Uf-\sqrt w\nabla f\|\le\beta\sqrt{E_w}.       \tag{9}
$$

For the first estimate the difference is $(\sqrt r-\sqrt w)h$. Apply Jensen in $\lambda_x$, (6) on each $\gamma_a$, and Jensen in the normalized $w\gamma_a$ whose mass before normalization is at least $1-\epsilon$.

For the second estimate the difference equals
$$
 (\sqrt r-\sqrt w)\nabla h+
           \tfrac12\sqrt w(f-h)\nabla\log(w/r).
$$
Here $\nabla h=v^{-1}\operatorname{Cov}_{\lambda_x}(\bar f_w,a)$, so $|\nabla h|^2\le (N/v^2)\operatorname{Var}_{\lambda_x}\bar f_w$. Write this last variance as half the conditional mean of $|\bar f_w(a)-\bar f_w(a')|^2$ for two independent posterior centers. After integration against $p$, the law of $x$ for each pair is precisely (4). Consequently, by (6) and then (8),
$$
 \begin{aligned}
 \int(1-\sqrt t)^2\operatorname{Var}_{\lambda_x}\bar f_w\,p
 &\le \frac{\epsilon}{1-\epsilon}\int w\operatorname{Var}_{\lambda_x}\bar f_w\,p\\
 &\le 4v\alpha^2 E_w .
 \end{aligned}
$$
The second line uses $f(x)$ as trial constant in the conditional variance. This proves the first contribution to $\beta$.

For the other contribution apply Jensen to $f-h$ given $x$. For each center put
$$
 I_a=\int w|f-\bar f_w(a)|^2|\nabla\log t|^2\gamma_a .
$$
Apply (7) to $g=\sqrt w(f-\bar f_w(a))$ with $a$ held fixed. The product rule and (8) give
$$
 I_a\le (2D+4\eta v)\int w|\nabla f|^2\gamma_a+\tfrac D2 I_a .
$$
Since $D\le1$, integrate over $a$ and use the factor $1/2$ in the gradient difference to finish (9). All estimates extend by form closure. At fixed finite parameters the likelihoods are bounded above and bounded away from zero. Cutoff and smoothing give density of smooth tests for these positive continuous weights, with group averaging for the invariant class.

For $\alpha<1$ the map is injective. Taking images of trial subspaces in both directions in the min–max principle, then comparing $T_V$ and $t_V$, bounds each variational rate for $p_V$ above and below by the corresponding rate for $p$ times $R$ and $1/R$, respectively, with
$$
 R=e^{2d_0}\left(\frac{1+\beta}{1-\alpha}\right)^2 .              \tag{10}
$$
Equivalently one can use (9) on $f-z$ and minimize in $z$ to compare the optimal Poincaré constants directly. Under (1), $d_0,D,\eta,\alpha,\beta\to0$ uniformly. In particular $\epsilon/v$ tends to zero even after multiplication by $N$ because $v^{-1}e^{-L^{3/2}/(32C_0 v)}$ is maximized on $0<v\le1/4$ at $v=1/4$ for large $L$. This proves (2). At a degenerate bridge endpoint the links have unit length, giving $|B_j|\le2^{-L/2}$ deterministically and direct density comparison for the intrinsic endpoint form.

## 6. Scope and a finite example

Take $b=4$, $L=2^{26}$, $n=2^{31}$ and $\kappa=32$ as in [the posterior example](WILSON_SYM9_ATTENUATION.md#8-uniform-control-after-conditioning-on-every-compact-observation). For all $0<v\le1/16$, $D<0.0041$, $\eta,d_0<2^{-1000}$, $\epsilon/v<2^{-1000}$, $\alpha<2^{-100}$ and $\beta<1/15$. Hence $R<1.14$. The [exact arithmetic checks](scripts/wilson_pin_comparison.py) verify conservative bounds, one-step geometry and a repeated-link expansion. They do not sample or compute a Wilson eigenvalue.

This comparison uses the radial attenuation and the independent Gaussian bridge noise. It does not cover pure angular inputs, [recursive polar normalization](WILSON_POLAR_BLOCK.md) or amplification with $c<1$. For the fine subgroup fixing representatives the unpinned comparison constant is for that **same subgroup**, which may differ from the constant on the smaller space of fully invariant tests. Even a proof of a good fine bound at a single pin in the stated regime would already supply essentially that bound without pins. The argument supplies no absolute bound at the physical scale and does not prove the continuum mass gap.
