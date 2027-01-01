# Recovering a spatial metric and an SU(2) connection from normalized quantum correlations

30 December 2026 (New York) · Mathematical argument for review · [Motivation](PHYSICS_CORRESPONDENCE.md) · [Numerical checks](data/wilson_local_probe.json) · [The separate Wilson spectrum test](WILSON_DELAY_VOLUMES.md)

## 1. What can be recovered

Consider a free scalar doublet on the ultrastatic spacetime $\mathbb R\times M$ with metric $-ds^2+g$. Here $M$ is a smooth compact connected three-manifold without boundary. Use the defining representation of $SU(2)$, a smooth time-independent unitary $SU(2)$ connection $A$, and a smooth real scalar potential $V$. Assume
$$
 L=\nabla_A^*\nabla_A+V I>0,\qquad
 \omega=\sqrt L,\qquad
 W_t(x,y)=\left[\frac{e^{-t\omega}}{2\omega}\right]_{x,y},\quad t>0 . \tag{1}
$$
Kernels use Riemannian volume. The convention in (1) is the positive Euclidean time continuation of vacuum two-point functions in this static free theory. It follows by applying the oscillator covariance $e^{-t\omega_j}/(2\omega_j)$ to each eigenmode. Compare the [ultrastatic mode expansion of Fewster and Verch](https://arxiv.org/abs/1206.1562). A single neutral real scalar with trivial transport is included by using rank one.

**Data.** Give only persistent labels for a dense set of sites, a calibrated sequence $t\downarrow0$, and the following normalized observations. The coordinates, spatial distances, volume form, field gain and color bases are unnecessary. Write $\operatorname{tr}_2$ for half the matrix trace. Set
$$
 a_t(x)=\operatorname{tr}_2 W_t(x,x),\quad
 C_t(x,y)=\frac{W_t(x,y)}{\sqrt{a_t(x)a_t(y)}},\quad
 \rho_t(x,y)=\sqrt{\operatorname{tr}_2(C_t(x,y)C_t(y,x))}.
$$
Keep just the list of pairs with $1/5\le\rho_t\le4/5$, together with their magnitudes. For the sublist $0.45\le\rho_t\le0.55$ also keep the magnitudes for the **same pair** at $\sqrt2\,t$ and $\sqrt3\,t$. Finally, for closed walks along the retained edges keep
$$
 \mathcal W_t(x_0,\ldots,x_k=x_0)
   =\operatorname{tr}_2[U_t(x_k,x_{k-1})\cdots U_t(x_1,x_0)],
 \qquad U_t(x,y)=C_t(x,y)/\rho_t(x,y).                             \tag{2}
$$
Walk length may grow as the resolution increases. Paths of bounded physical length suffice one at a time, with no common upper bound required. The neutral scalar needs only the pair data. The equivalent observation using the trace of the product of the $C_t$ divides that trace by the product of the measured magnitudes. Recovering (2) that way at long walk lengths could require very high precision.

The data are invariant under arbitrary nonzero positive scalar endpoint gains and changes of $SU(2)$ frame, common at each site for the readings being compared. Indeed $W_t(x,y)$ becomes $b_x b_y G_x W_t(x,y)G_y^{-1}$, and the gains cancel. Frame changes can even be different at different delays. The normalization is well defined since the diagonal is strictly positive. The anti-linear quaternionic structure $J(z_1,z_2)=(-\bar z_2,\bar z_1)$ commutes with the connection and $L$, hence also with every real spectral multiplier in (1). Each kernel block in compatible frames is a quaternion matrix. Its norm squared times the identity equals its product with its adjoint. A Hermitian quaternion block on the diagonal is scalar. Positivity of the kernel on two sites gives $0\le\rho_t\le1$, and $U_t\in SU(2)$ when defined.

**Conclusion.** Within this class, equal data identify $M,g$ up to isometry, $V$ as a function on that space, and $A$ up to bundle gauge. Thus they identify the free evolution and its positive frequencies. In particular the free field gap in the full bosonic Fock space is $\sqrt{\lambda_{\min}(L)}$. The data include the rule for identifying a site across measurements. An uncalibrated common rescaling of space and time leaves an overall unit ambiguity.

Strict positivity in (1), the free vacuum, ultrastatic form, smoothness, spatial dimension and kinetic normalization are inputs. The connection is a prescribed background. Proving a gap for a dynamical Yang–Mills vacuum would require additional work. No conclusion here identifies the gravitational field equations, an arbitrary quantum state or a universal theory of spacetime.

## 2. A uniform short-distance expansion

Let $r=d_g(x,y)$, and let $P_{xy}$ be parallel transport from $y$ to $x$ on the short minimizing geodesic. Use lengths in one fixed unit. For $r,t$ small and $u=\sqrt{t^2+r^2}$, the expansion we need is
$$
 \begin{aligned}
 4\pi^2 W_t(x,y)P_{yx}
  &=\left[\frac{1+h(x,y)}{u^2}
     +c(x)\log(1/u)+b(x)\right]I+O(u(1+|\log u|)),\\
 h(x,y)&=O(r^2),\qquad
 c(x)=\tfrac12\left(\operatorname{Scal}_g(x)/6-V(x)\right).
 \end{aligned}                                                      \tag{3}
$$
Here $h$ is the leading volume distortion minus one, smooth near the diagonal and **independent of $t$**. The finite part $b$ is smooth and need not be known. A change of log length unit changes this finite part.

To obtain (3), scalar Gaussian integration followed by spectral calculus gives the exact formula
$$
 W_t=\frac1{2\sqrt\pi}\int_0^\infty
       s^{-1/2}e^{-t^2/(4s)}e^{-sL}\,ds.                           \tag{4}
$$
On a neighborhood strictly inside the injectivity radius, use the heat kernel expansion
$$
 K_s(x,y)=(4\pi s)^{-3/2}e^{-r^2/(4s)}
              [u_0(x,y)+s u_1(x,y)+s^2 R_s(x,y)] .
$$
The leading coefficient is the inverse square root of the normal Jacobian times $P_{xy}$. The diagonal second coefficient is $u_1(x,x)=(\operatorname{Scal}_g(x)/6-V(x))I$. For the expansion with bounded remainder and its spatial derivatives see [Ludewig, Theorem 1.1](https://arxiv.org/abs/1607.05152), for the leading transport [Bär and Pfäffle](https://arxiv.org/abs/math/0703272), and for the diagonal coefficient [Vassilevich, equations (2.2) and (4.27)](https://arxiv.org/abs/hep-th/0306138), where the endomorphism in his sign convention is $-V I$.

After multiplication by $4\pi^2$ the common prefactor in (4) is $1/4$. Up to a fixed small cutoff $s_0$, the integrals of $s^{-2}$ and $s^{-1}$ times $e^{-u^2/(4s)}$ are $4/u^2+\mathrm{const}+O(u^2)$ and $2\log(1/u)+\mathrm{const}+O(u^2)$ by substitution. The $s^2R_s$ term gives a bounded function. Replacing the smooth coefficients there by their parallel-identified diagonal values costs $O(r)$. Replacing its exponential by one costs $O(u^2(1+|\log u|))$ by splitting at $s=u^2$. The large-$s$ integral is smooth by the positive spectral bottom. All residual diagonal terms are scalar by the quaternionic symmetry. In the logarithmic term $u_1(x,y)P_{yx}=u_1(x,x)+O(r)$, which accounts for the indicated remainder. This proves (3), including uniformity on the compact manifold.

Away from the diagonal $W_t$ stays bounded as $t\downarrow0$ by (4), using the global Gaussian upper bound of [Ludewig, Theorem 3.5](https://arxiv.org/pdf/1607.05152#page=14) for small $s$. In particular the retained edges in §1 shrink uniformly in space. Equation (3) and $4\pi^2 a_t(x)=t^{-2}+O(1+|\log t|)$ imply that the edge test bounds $r/t$ both above and away from zero. To see this without presupposing comparability, for any sequence with $r\to0$ one has $\rho_t=t^2/(t^2+r^2)\,(1+o(1))$. For $r\asymp t$ the relative error improves to $O(t^2(1+|\log t|))$.

## 3. Reconstructing distance from an annulus of pairs

Give each retained edge the length
$$
                \ell_t(x,y)=t\sqrt{\rho_t(x,y)^{-1}-1} .
$$
For all retained edges, $\ell_t/r=1+O(t^2(1+|\log t|))$ uniformly. All pairs with $0.75t\le r\le1.5t$ are retained for sufficiently small $t$. Let $d_t$ be the infimum of sums of edge lengths over finite paths.

Every path has cost at least $(1-O(t^2(1+|\log t|)))d_g(x,y)$ by the triangle inequality. For fixed distinct endpoints and sufficiently small $t$, subdivide a minimizing geodesic into $\lceil d_g(x,y)/(1.25t)\rceil$ equal pieces. Their lengths lie strictly inside the guaranteed annulus, with slack for all sufficiently small $t$. Approximate the intermediate points arbitrarily accurately by labels, taking the infimum at each fixed $t$. The reverse bound follows with the same error order. Hence
$$
                d_g(x,y)=\lim_{t\downarrow0}d_t(x,y).              \tag{5}
$$
The metric completion is the original compact manifold. Riemannian distance determines the smooth Riemannian structure up to isometry by the [Myers–Steenrod theorem](https://sma.epfl.ch/~troyanov/Papers/Myers-Steenrod.pdf#page=5). In this product geometry a future-directed causal connection is possible precisely when the positive elapsed time is at least $d_g(x,y)$, by the spatial speed bound and a minimizing geodesic. Thus the data also determine the causal order in the specified ultrastatic model.

## 4. Three delays separate the potential from distance

For each fixed labelled $x$ pick any labelled $y=y_t$ passing the inner test $0.45\le\rho_t\le0.55$. Such points exist by density and (3). Put $z=r^2/t^2$ for the proof only. It lies in $[3/4,3/2]$ eventually. Define the measured quantities and the known function
$$
 R_a=a(\rho_{\sqrt a\,t}(x,y)^{-1}-1),\quad a=1,2,3,\qquad
 G_z(a)=(a+z)[(a+z)\log(a+z)-a\log a].
$$
Write $\delta^2 f=f(3)-2f(2)+f(1)$. Then
$$
 \boxed{\displaystyle
 V(x)-\operatorname{Scal}_g(x)/6
     =\lim_{t\downarrow0}
       \frac{-4\,\delta^2 R}{t^2\,\delta^2 G_{R_1}} .}             \tag{6}
$$
No exact separation or initial curvature value is needed on the right. After (5), the reconstructed metric fixes its scalar curvature, hence $V$ separately. If $V$ comprises several physical couplings that produce the same function, this determines only their combined potential.

For a derivation put $D=V-\operatorname{Scal}_g/6=-2c$ and $F_z(a)=G_z(a)/(a+z)$. In (3) use $u=t\sqrt{a+z}$ and divide by both diagonal factors at time $\sqrt a\,t$. The variations $c(y)-c(x)$ and $b(y)-b(x)$ are $O(t)$. Since the leading term is a positive scalar times a unitary, the same scalar expansion applies to the magnitude. It gives
$$
 \rho_{\sqrt a\,t}=\frac{a}{a+z}
 \left[1+t^2\left(B_t+\frac{D(x)}4 F_z(a)\right)
                          +O(t^3(1+|\log t|))\right],
 \quad B_t=\frac{h(x,y)}{t^2}+z[b(x)+c(x)\log(1/t)] .
$$
Inverting the bracket, with the quadratic error absorbed, yields
$$
 R_a=z-t^2\left[(a+z)B_t+\frac{D(x)}4 G_z(a)\right]
                                    +O(t^3(1+|\log t|)).           \tag{7}
$$
The unknown first term and the entire term containing $B_t$ are affine in $a$. A second difference annihilates both. Also $R_1=z+O(t^2(1+|\log t|))$.

For $1\le a\le3$, write $v=z/a\in[1/4,3/2]$. Then
$$
 G_z''(a)=2\log(1+v)-v
             \ge v(2-v)/(2+v)\ge 1/28 .
$$
The first inequality follows from $\log(1+v)\ge 2v/(2+v)$ by differentiation. Integrate the second derivative over the two unit increments to bound the denominator away from zero, also after the $R_1$ substitution for sufficiently small $t$. This proves (6) with error $O(t(1+|\log t|))$. A uniform absolute measurement error $\epsilon_t=o(t^2)$ on the three magnitudes contributes $O(\epsilon_t/t^2)$ on this separated range.

Two delays already give the slower estimate
$$
          D(x)=\lim_{t\downarrow0}
           \frac{2(R_2-R_1)}{R_1 t^2\log(1/t)} .
$$
Indeed $B_t=-zD(x)\log(1/t)/2+O(1)$. The third delay removes the finite unknown contributions that otherwise leave an $O(1/|\log t|)$ bias.

## 5. Recovering the gauge connection from closed walks

On retained edges, (3) gives $U_t(x,y)=P_{xy}+O(t^2)$ in operator norm, since the non-leading terms through the logarithmic order are scalar after transport back, and the leading size is comparable to $t^{-2}$. Even an $O(t^2|\log t|)$ error suffices. A product over $O(1/t)$ edges then differs from the product of the true transports by $o(1)$ by telescoping with unitary factors.

Take a closed piecewise geodesic path. Divide each nonzero segment as in §3. At each fixed subdivision approximate the vertices with labelled sites, using the same label each time a common vertex occurs. Smooth dependence of short transports allows the error in the whole finite product to be made less than $t$. The chosen approximations work for any two candidate smooth connections by choosing them sufficiently fine for both. Equation (2) therefore identifies the half-trace of the true holonomy on every such loop, including concatenations at a common base point. Paths outside contractible neighborhoods are important.

Here is an elementary reason why simultaneous gauge recovery follows for $SU(2)$. Identify each based holonomy with a unit quaternion $(a_i,u_i)$ with $u_i\in\mathbb R^3$. Its half-trace is $a_i$. Traces of products of two give $u_i\cdot u_j=a_i a_j-\operatorname{tr}_2(H_iH_j)$. Traces of products of three also give the signed scalar triple products, by
$$
 \operatorname{tr}_2(H_iH_jH_k)
  =a_i a_j a_k-a_k u_i\cdot u_j-a_i u_j\cdot u_k
                   -a_j u_i\cdot u_k-(u_i\times u_j)\cdot u_k .
$$
Equal Gram matrices identify the spans by a single orthogonal transformation. In dimension three the triple products fix the orientation. For a smaller span choose the extension with positive orientation. Thus one rotation, lifted to a unit quaternion, simultaneously conjugates **all** based holonomies. This argument uses only triples of based loops, whose individual lengths can be large.

Choose that conjugating map between base fibres. Transport it out to each point along a path, using the first connection backwards and the second forwards. Equality on based loops makes the result independent of path. Locally using smoothly varying short geodesics proves smoothness, and concatenating with a short segment proves that it intertwines both connections. This establishes §1 for general bundle gauges.

## 6. Where the ambiguity survives

Take a flat three-torus of side 4 with $V=1$, and a flat connection with holonomy $\operatorname{diag}(e^{i\theta},e^{-i\theta})$ along the first circle and identity along the others. Locally every such connection is gauge equivalent to zero. Both the limiting length and the potential reading (6) are identical. Fourier modes have shifted first momentum $(2\pi n\pm\theta)/4$. For $0\le\theta\le\pi$ the one-particle gap is
$$
                         \sqrt{1+(\theta/4)^2}.
$$
The angles $0$ and $\pi/2$ yield gaps $1$ and approximately $1.07434$. The half-trace of a winding loop is respectively 1 and 0. This shows the limitation of the **local limits**. Finite-delay magnitudes can also contain small global effects, so there is no claim that their complete tables agree.

A distinct loss occurs if the instrument measures normalized blocks of $e^{-tL}$ directly. Replacing $L$ by $L+\alpha I$ multiplies that whole kernel by $e^{-\alpha t}$ and leaves all its normalized observations unchanged, although the frequencies of $\sqrt L$ change. The use of (1), including its factor $1/(2\omega)$, is essential.

For a fluctuating gauge field the [single-walk argument](WILSON_SINGLE_WALK_SPECTRUM.md) instead addresses the probability law of the transport. The [test at one energy](WILSON_FINITE_WALK_WINDOW.md) uses that law and separate reconstruction assumptions.

## 7. Verification

The [numerical replay](scripts/wilson_local_probe.py) uses the sphere mode sum and an independent image expansion on the torus. It tests the three-delay formula with $r=0.97t$, withholding that separation from the estimator. These are floating-point checks. The [record](data/wilson_local_probe.json) contains all resolutions.

| Background | Exact $V-\operatorname{Scal}/6$ | Two delays at $t=2^{-11}$ | Three delays at $t=2^{-11}$ |
|---|---:|---:|---:|
| Unit three-sphere, $V=0.5$ | −0.5 | −0.53991 | −0.50002 |
| Unit three-sphere, $V=1$ | 0 | −0.02186 | 0.00000 |
| Unit three-sphere, $V=2$ | 1 | 0.84565 | 0.99993 |
| Flat torus, no twist | 1 | 0.88256 | 0.99993 |
| Flat torus, quarter-turn twist | 1 | 0.88516 | 0.99993 |

On a great circle with shuffled labels, the largest distance error decreases from $0.00630$ at 64 points to $0.0000986$ at 512. With 256 edges the normalized winding product on the twisted torus has half-trace $0.00002276$. The replay also checks 60 noncommuting quaternion examples, including the two-loop identity with a random connecting path. The [Lean module](UnifiedTheory/Audit/WilsonLocalProbeBounds.lean) checks selected algebraic steps. It does not formalize the heat kernel expansion, reconstruction theorem or continuum gauge theory.

From the repository root, the following commands replay the saved numerical record with NumPy and SciPy and check the 18 supporting deductions with the installed project Lean dependencies.

~~~sh
python3 -B scripts/wilson_local_probe.py
python3 -B - <<'PY'
import os, sys
sys.path.insert(0, "scripts")
import check_wilson_invariant_return as replay
replay.AUDITS = ("LocalProbeBounds",)
replay.verify_lean(os.environ.copy())
PY
~~~
