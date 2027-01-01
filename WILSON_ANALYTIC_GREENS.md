# Holomorphic physical Green functions and localized final-field derivatives

26 December 2026 · Proof for review · [Real estimates](WILSON_HOLDER_GREENS.md) · [Tangent section](WILSON_COVARIANT_LIFTS.md) · [Stationary series](WILSON_STATIONARY_WORDS.md)

## 1. Result

Keep the isotropic common-price $SU(2)$ Wilson saddle, the tangent section and the operators of the preceding links. Write $N_i=2^{s-i}$ and use $D_i^0=I,D_i^1=\mathfrak d_i$, the latter differentiating the imaginary face vector. Continue the real matrices complex analytically, with **transpose** in each right leg, and put
$$
             G^{ab}_{ik}=D_i^a G_{ik}(D_k^b)^\top,\qquad a,b=0,1 .
$$
Continue the background in the simultaneous tree gauge. Take a real final field $V_0$ with small maximum face chord, and vary every final link by $V_e=\exp(z_e)(V_0)_e$, with $z_e$ a complex imaginary quaternion. Write $\partial_{\mathbf e}$ for ordinary chart derivatives at a list $\mathbf e$ of final link components, allowing repetitions. The distance of a mark is measured at its base. Cell operators use the counting $\ell^2$ norms in the indicated levels.

**Theorem.** There are positive radii for the curvature and the complex variations independent of the depth and periods. On these domains the inverse in the specified physical section is holomorphic. For $i,k<s$, final cells $X,Y$, and each fixed number $d$ of variations, it satisfies
$$
 \boxed{\displaystyle
 \|\partial_{\mathbf e}G^{ab}_{ik}(X,Y)\|_{2\to2}
   \le C_d N_i^{\,1-a}N_k^{\,1-b}
     \exp\!\big[-c\big(d(X,Y)+\max_{e\in\mathbf e} d(X,e)\big)\big].}  \tag{1}
$$
For an empty list set the maximum to zero. In particular these bounds sum over the marks for any fixed order, after a decrease of exponent. There is no factor growing like the number of scales at $a=b=1$.

Two issues are special to this extension. The analytic continuation of adjoint transport is complex orthogonal but need not be unitary, so a real Hilbert space almost-orthogonality estimate needs care. Also differentiating a very fine kernel naively at every scale would give a logarithmic loss in the last estimate. We use an averaged Hermitian metric for the first issue and separate the infinitesimal frame rotation from the small physical displacement for the second.

## 2. Two-endpoint series for the tangent maps

With $n=2^{j-i}$ define $L_{ij}^0=P^U_{ij}$ and $L_{ij}^1=R^U_{ij}$. Use the following strengthening of [the row estimates](WILSON_COVARIANT_LIFTS.md#1-the-gauge-of-a-variation-matters). Regard the endpoint $U^j$ as the variable on its own lattice, with the minimizing prefix in tree gauge. There are fixed positive endpoint word weights $\sigma,r$ such that
$$
       \|L_{ij}^a\|_{\sigma,r}\le C n^{-1-a},\qquad
       \|L_{ij}^a-[L_{ij,\rm fl}^a]_{U^j}\|_{\sigma,r}
                                            \le C n^{-1-a}r.         \tag{2}
$$
The difference starts in face degree one. The norm here is the supremum over lower rows of the sum over upper columns of the absolute **two-endpoint** word bounds. More precisely a map from a tangent at the upper site $Y$ to a color at the ancestor of $x$ uses terms $Z\mapsto A Z B$ with paths to $Y$ and back, charging both lengths and all insertions. Imaginary projection after a product uses $\overline{A Z B}=-\bar B Z\bar A$ for imaginary $Z$. Thus it has cost at most one and the norm is submultiplicative. This is the [two-endpoint algebra](WILSON_SYM27_ONE_LOOP.md#31-an-operator-expansion-with-two-endpoints). The length pays for the displacement of the endpoints.

We give the coefficient argument for (2). The one-step pivot and mixed Hessian have such expansions by marking twice in the one-step equations on the stationary field, with a fixed spare radius in the incoming action. At insertion degree zero replace the two paths surrounding the tangent by a shortest path and its inverse. The errors have degree at least one, with a bounded coefficient norm on a smaller exponent. The flat pivot has an exponentially localized inverse by [the fixed-step estimate](WILSON_ISOTROPIC_CURVATURE.md#2-precision-and-the-complex-pole). Its lift gives an inverse up to a degree-one error of norm $O(r)$ by shortening concatenated paths. Use a geometric series in the word algebra to obtain the actual inverse $C_l$. In particular $C_l$ has fixed one-step coefficient bounds as a function of $U^{l+1}$. The vertical correction in [the tangent formula (4)](WILSON_COVARIANT_LIFTS.md#21-a-vertical-correction) is of fixed range with the same properties. These arguments are for fixed-step series, not iterated exponent reductions.

In [the product telescope (11)](WILSON_COVARIANT_LIFTS.md#4-changing-scales-without-changing-the-comparison-frame) let the row in parentheses be the defect between a lifted flat row times a single actual step and the lift of the resulting flat product. For the curvature calculation take its curvature-row version. Written in level-$(l+1)$ variables the defect starts in degree one with coefficient bound $C 2^{-(1+a)(l-i)} b$ at a fixed exponent for all $b$ sufficiently small. Indeed each length-$m$ path changes under substitution of the one-step stationary shifts by at most $C m b e^{(\tau+C b)m}$ at small exponent $\tau$. A further shortening costs a quadratic length polynomial times $b$ with an exponential weight. The ordinary rows at every $l$ have the spare exponential and the factor $2^{-(1+a)(l-i)}$ by the flat estimates. This proves the coefficient version of that proof's (9). For the initial face derivative $\mathfrak d_i-[d]_{U^i}$ the same conclusion holds directly on the elementary stencil.

Substitute the higher prefix from [the stationary series (1)](WILSON_STATIONARY_WORDS.md#1-result). The defect in the endpoint variables now costs at most
$$
              C 2^{-(1+a)(l-i)} 4^{-(j-l-1)} r .
$$
This is a row bound, so there is no translated action volume factor. In particular any upper tangent letter still refers to its original site and its two incident paths now project to the appropriate endpoint frame. The stationary series bounds for the intervening ordinary paths pay all their lengths. Multiply the defect row by the remaining product represented in those same endpoint variables. For $a=0$, the recurrence of [the link proof](WILSON_COVARIANT_LIFTS.md#4-changing-scales-without-changing-the-comparison-frame) now holds with the small coefficient $C4^{-(j-l-1)}r$ in place of $C\delta_{l+1}$. It closes by decreasing $r$. For $a=1$ the remaining product is still a link product, and (12) there is a geometric sum also in these coefficient norms. The initial face error has an additional factor $4^{-(j-i)}r$. This proves (2).

In particular on a fixed smaller complex domain, for a tangent $v$ of the endpoint links, the response to a single mark $Z$ satisfies
$$
  \|\partial_{v_Z} L_{ij}^a(x,Y)\|
       \le C n^{-1-a}|v_Z|\,
                   e^{-c(d_j(x/n,Y)+d_j(x/n,Z))}.                    \tag{3}
$$
Here $d_j$ is in endpoint grid units. Mark either path or an insertion with the spare radius and exponent. Both distances are at most the total path length plus a fixed constant. More generally fixed-order derivatives obey a similar estimate with the maximum over marks. This applies also with $n=1$ to the face derivative and with fixed group size to $C_l$ as a function of its own endpoint. The bound is in a local left trivialization of their arguments and values.

## 3. Complex transport on the tree history

Use $\epsilon$ for a common small upper bound on the real endpoint curvature and complex chart size, on slightly larger domains than needed in (1). By [the holomorphic history bounds (7)](WILSON_STATIONARY_WORDS.md#5-complex-evaluations-and-marks),
$$
      \|1-U_p^l\|\le C\epsilon/N_l^2,\quad
      \|X_l\|\le C\epsilon/N_l^2,\quad
      \|(U^l_e)^{\pm1}\|\le e^{C\epsilon}.
$$
Here $X_l$ is the link shift from the pullback, not a site. In particular the backgrounds at each level lie in the smaller domains of §2. The one-step definitions and inverses agree with the holomorphic ones by equality on real open sets. Inverses exist by the word expansion and the triangular Schur construction.

For a coordinate-monotone path of length $t$ in the cover at level $i$, the adjoint transport and its inverse have norm bounded by
$$
                         \exp(C\epsilon(1+t/N_i)).                    \tag{4}
$$
Indeed in the cell pullback the path projects to another monotone path of length at most $t/2+4$. More precisely after $l-i$ projections the length is at most $t/2^{l-i}+4$. Expand **each actual path factor** successively into its shift and pullback, without commuting the factors. The sum of the exponents of their norm bounds is at most
$$
 C\epsilon\left(4+t/N_i+
              \sum_{l=i}^{s-1}(4+t/2^{l-i})/N_l^2\right),
$$
bounded as claimed. The same estimates hold for a bounded number of monotone pieces. Comparing with a projected path at $m\ge i$ by telescoping the shifts, and then sorting its steps by swaps, costs
$$
      C\frac{\epsilon}{N_m^2}
                 (1+t/2^{m-i})^2 e^{C\epsilon(1+t/N_i)}.             \tag{5}
$$
Use (4) on subpaths and the face bound at $m$. Applying this estimate on the cover avoids comparing different winding numbers.

The row and column estimates for $L_{ij}^a$ from §2 hold with an exponential on scale $n$. They hold for the error from the flat lift with an extra $C\epsilon/N_j^2$ by its insertion degree. The increment estimate
$$
  \left|\mathsf T^i_{x\leftarrow x+h}R^U_{ij}(x+h,\cdot)
                        -R^U_{ij}(x,\cdot)\right|_{\rho,x}
       \le C n^{-2}(|h|_1/n)^\eta,\qquad |h|_1\le n                    \tag{6}
$$
continues to hold at the same exponent $\eta=1-\log_2\sqrt{35/18}$. To verify it, in [the common-anchor proof](WILSON_COVARIANT_LIFTS.md#5-increments-with-a-common-anchor) use (5) at the first containing scale $m$, and the one-step defect of §2 for the difference of the two flat rows with common anchor at each $l\ge m$. The first cost before multiplication by the remaining link product is $C4^{-(m-i)}\epsilon/N_m^2$. Each subsequent defect has bound
$$
    C4^{-(l-i)}(|h|_1/2^{l-i})^\eta\epsilon/N_{l+1}^2.
$$
The factors in (4)–(5) are absorbed by fixed spare exponential decay on choosing $\epsilon$ small. The same geometric summation proves (6). This does not use a general assertion that a Hölder bound on the real axis continues unchanged to complex arguments.

## 4. A Hermitian metric for the square sum

For this section write $N=N_i$ and use $*$ for the Hermitian adjoint, including for complex data. On level $i$ use the metric
$$
   M(x)=(2N+1)^{-4}\sum_{|z-x|_\infty\le N}
                      (\mathsf T^i_{z\leftarrow x})^*
                             \mathsf T^i_{z\leftarrow x}.              \tag{7}
$$
Use a fixed coordinate order for the paths in the cover and sum with multiplicity even if points project to the same site. This is periodic. It is used only for estimating a norm, and need not be holomorphic. By (4), $cI\le M\le CI$. For adjacent $x,y$, abbreviate $\mathsf T=\mathsf T^i_{y\leftarrow x}$. We have
$$
                   \|\mathsf T^*M(y)\mathsf T-M(x)\|\le C/N .          \tag{8}
$$
Indeed the difference of the two averaging boxes has $O(N^3)$ sites. For common sites $z$, compare the path from $x$ to $z$ with the step to $y$ followed by the ordered path to $z$. Slide that step through the earlier coordinate runs, using $O(N)$ swaps and a possible cancellation. Each swap costs $C\epsilon/N^2$, since the intermediate paths consist of boundedly many monotone pieces of total length $O(N)$. This proves (8). Telescoping along any shortest cover path of length $t$ now gives error at most
$$
                     C(t/N)e^{C\epsilon(1+t/N)}                     \tag{9}
$$
for transport of the metric by that path.

Conjugate the operators by the scalar weights $w_l(x)=\exp(\psi(x/N_l))$ of [the real energy proof §5](WILSON_HOLDER_GREENS.md#5-energy-bounds-with-an-exponential-weight), with Lipschitz constant of $\psi$ sufficiently small. Put $\widehat R_{ij}=w_i R^U_{ij}w_j^{-1}$. For the column at $Y$ with $x_0=nY$, we need
$$
 \left\|\sum_x \widehat R_{ij}(x,Y)^* M(x)
                                    \mathsf T^i_{x\leftarrow x_0}\right\|
                                   \le C n^2(n/N).                   \tag{10}
$$
To prove it, replace the column by $\mathsf T^i_{x\leftarrow x_0}R_{ij,\rm fl}(x,Y)$. This costs at most $C n^2(\epsilon/N_j^2+n/N)$ after summation. Indeed first remove the relative scalar weight, at cost $O((t/N)e^{C\kappa t/N})$ per entry at distance $t$ and Lipschitz constant $\kappa$. Use (2) and then (5) to compare the two transport paths. All polynomial length factors in $1+t/n$ and all small exponential factors are absorbed by the spare exponential in the column. With the replacement made, transport $M(x)$ back by (9), at summed cost $C n^2(n/N)$. The remaining sum vanishes by the zero column sum of the flat curvature map. This gives (10). Mere complex orthogonality would not justify cancelling a transport with its Hermitian adjoint in (10).

For $i\le h\le j$ put $r'=2^{h-i}$ and $n=2^{j-i}$. Use (10) at $h$ and the transported row increment (6) at $j$, with the scalar weights included. They give
$$
 \|(\widehat R_{ih}^* M \widehat R_{ij})(X,Y)\|
         \le C(r'/n)^{2+\eta} e^{-c |r'X-nY|_1/n}                    \tag{11}
$$
on the cover. Indeed subtract at each lower site the value at $r'X$ transported to that site. The frozen part costs $C(r'/n)^2(r'/N)$ times the displayed exponential. For the change use (6) up to distance $n$. For larger displacements use (4) and both row bounds, absorbing $e^{C\epsilon t/N}$ in the first column. The factor $(t/n)^\eta$ in the change costs $(r'/n)^\eta$ on summing that column. These are the estimates of [the real proof (9)](WILSON_HOLDER_GREENS.md#5-energy-bounds-with-an-exponential-weight) with (10) and the uniformly equivalent metric.

The row and column sums and scalar convolution in $h,j$ give a uniform bound for $\sum_j\widehat R_{ij}v_j$ in the metric norm, hence in ordinary counting norm. The link map has norm $O(N_i)$ as in the real proof by absolute estimates. On the right of the covariance use the transpose of the map with the opposite scalar weight. The counting operator norm of a complex transpose equals that of the original operator. The same direct sum of one-step pivots as in (4) of the real proof now gives (1) with no marks. This proves a bound on a genuine complex neighborhood.

## 5. Differentiation and moving frames

Consider a single left displacement $v$ at a final link based at $z$. Chart derivatives differ by uniformly bounded local factors. Let $Z_l$ be the actual derivative of $U^l$ in left coordinates with all trees kept fixed, and set
$$
                W_l=P^U_{ls}v .
$$
Thus $W_s=Z_s=v$. In level-$l$ sites
$$
        |W_l(y)|\le C N_l^{-1} e^{-c d(y/N_l,z)} |v|                  \tag{12}
$$
by (2). The difference between these variations is vertical. With the gradient convention of [the lift proof (4)](WILSON_COVARIANT_LIFTS.md#21-a-vertical-correction), define site parameters $\omega_l$ by
$$
    \omega_s=0,\qquad
    \omega_l=\omega_{l+1}\circ\pi_{l,l+1}-B_l^U W_{l+1},\qquad
    Z_l=W_l+\nabla_{U^l}\omega_l.                                    \tag{13}
$$
Here $B_l^U$ is the finite corner sum in that formula, not a Hessian. To verify the last equality induct down from $s$. The actual derivative uses the tree lift. The lift of a pure endpoint gauge is its gradient copied through the trees by covariance. Subtract the added vertical term of the interpolated lift. The identities continue holomorphically. It follows from (12) and summing the geometric sequence that
$$
 \begin{aligned}
       |\omega_l(y)|&\le C e^{-c d(y/N_l,z)} |v|,\\
       |\omega_l(y)-\omega_j(\pi_{lj}y)|
                   &\le C N_j^{-1} e^{-c d(y/N_l,z)}|v|\quad(l\le j).
 \end{aligned}                                                       \tag{14}
$$
For the exponential, the successive physical positions along a chain differ by a bounded total distance in final units. Ratios of adjacent $N_l$ are two.

Let $\Omega_l$ be the multiplication operator of the infinitesimal color transformation from $\omega_l$, namely $\operatorname{ad}(-\omega_l)$ in these conventions acting at each initial site. It is skew under algebraic transpose. The maps are gauge covariant for a transformation of their **own** upper endpoint, extended to all earlier levels by copying along the trees. This holds for the tree derivative, the vertical correction, the face derivative and the free pivot: the tangent coordinates transform by the color of the initial site, and the tree constraints of the prefix are preserved. Differentiating this covariance in the vertical part of (13) gives
$$
 \begin{aligned}
 \dot L_{ij}^a &=\Omega_i L_{ij}^a-L_{ij}^a\Omega_j+E_{ij}^a,\\
 \dot C_j      &=\Omega_j C_j-C_j\Omega_j+E_j^C.                      \tag{15}
 \end{aligned}
$$
For the first line, initially the outgoing multiplication is by the parameter $\omega_j\circ\pi_{ij}$, replaced by $\omega_i$ using (14). For the pivot both multiplications initially use $\omega_{j+1}$ copied to level $j$. The nonvertical derivative is estimated by (3) with $W_j$ for the first line and $W_{j+1}$ for the second. A step's factor two in the scale is harmless. This gives
$$
 \begin{aligned}
  \|E_{ij}^a(x,Y)\|&\le C |v|\, n^{-1-a}N_j^{-1}
                e^{-c(d_j(x/n,Y)+d(x/N_i,z))},\\
  \|E_j^C(X,Y)\|&\le C |v|\, N_j^{-1}
                e^{-c(d_j(X,Y)+d(X/N_j,z))}.                        \tag{16}
 \end{aligned}
$$
The sums over endpoint marks in (3) converge by the exponential in that grid. In particular (16) uses a derivative of the **entire** prefix as a function of its own endpoint, not an estimate summing the norms of differentiated proper subproducts.

Insert (15) into the covariance sum (4) of the real proof. The interior rotations cancel exactly by transposition. The exterior terms are
$$
                    \Omega_i G^{ab}_{ik}-G^{ab}_{ik}\Omega_k .
$$
They obey (1) by the unmarked bound and (14) after decreasing the exponent. For the other terms the $j$th summand between cells has norm at most
$$
    C |v|\, (2^{j-i})^{1-a}(2^{j-k})^{1-b} N_j^{-1}
                       e^{-c(d(X,Y)+d(X,z))}.                         \tag{17}
$$
Indeed all three factors have exponential entries in level-$j$ units, with the extra localization to $z$ on the marked factor only. From their product keep the displayed exponential by the triangle inequality in final coordinates. On the remaining factors apply the row-column inequality separately: a response leg at ratio $n$ has row cost $Cn^{-1-a}$ and column cost $Cn^{3-a}$, while the pivot costs a constant. This proves (17). Since $\sum_{j<s}N_j^{-1}<1$, the sum has the required bound even for two differentiated curvature legs.

For higher derivatives, first take the mark farthest from $X$ and apply this first derivative estimate on the larger complex polydisk. The Cauchy bounds for the remaining fixed number of variables give (1) on a smaller common domain. Repetitions use the usual factorial bound. The empty-mark estimate held already on the larger domain. This completes the proof.

## 6. What is still outside this calculation

The metric in (7) concerns only the proof of a norm inequality. The holomorphic operator is the inverse quadratic form expressed by the analytic Schur factors, independent of that metric. Equation (1) controls variation of that inverse at the regular classical solution. Derivatives of the logarithm of a determinant involve traces over the integrated variables and their scale multiplicities. The estimate does not bound those traces by a constant independent of depth and does not estimate a non-Gaussian remainder of the Wilson integral.

