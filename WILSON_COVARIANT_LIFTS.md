# Covariant tangent lifts at all depths of the physical saddle

26 December 2026 · Proof for review · [Absolute minimum](WILSON_ISOTROPIC_MINIMUM.md) · [Flat row estimates](WILSON_HOLDER_CURVATURE.md) · [Route A MH1X](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1X_ALL_ALIAS_PROPAGATOR_AND_SADREG_CLOSURE.md)

## 1. The gauge of a variation matters

Use the physical isotropic 79-path Wilson stack with the normalized classical prices in [the stationary theorem](WILSON_ISOTROPIC_SADDLES.md#1-statement-and-scope). Work at the unique minimum for sufficiently small maximum final curvature. Keep the **background** in the simultaneous cell trees. For variations we construct another section of the linear gauge quotient. The point is that an infinitesimal gauge parameter copied unchanged on each cell has jumps at the cell boundary. Interpolating the parameter before taking the gradient avoids these jumps. The physical equations with fixed coarse links permit this change of infinitesimal gauge.

Use left link tangents, with colors in the frame of the initial vertex. Write $U^i$ for the background, $\delta_i=\max_p|1-U^i_p|$, $A_i$ for the exact regular classical action at level $i$, and $\mathfrak d_i$ for the derivative of the imaginary face vector at $U^i$. It is the ordinary curl $d$ at identity. For $i\le j$, put $n=2^{j-i}$ and $\pi_{ij}x=\lfloor x/n\rfloor$ componentwise. Let $\mathsf T^i_{x\leftarrow y}$ transport a color at $y$ to $x$ along a shortest path in $U^i$. Row norms at lower site $x$ use
$$
           |K(x,\cdot)|_{\rho,x}=\sum_Y e^{\rho d(x/n,Y)}\|K(x,Y)\|,
$$
summing over level-$j$ sites and the bounded component labels. On periodic boxes use the continuous scaled location and periodic distances. Write $[K]_{U^j}$ for a flat scalar-color kernel transported from $Y$ to $\pi_{ij}x$ by shortest paths in $U^j$ on the cover, then periodized. The ancestor's frame equals the one at $x$ by the background tree identification.

**Theorem.** There are compatible stationary lifts $P^U_{ij}$ of endpoint link variations at $j$ into link variations at $i$. Put $R^U_{ij}=\mathfrak d_i P^U_{ij}$. Denote the corresponding flat maps by $P_{ij},R_{ij}$. Then for constants independent of the depths, the periods and the choice of small-curvature endpoint,
$$
 \begin{aligned}
   n|P^U_{ij}(x,\cdot)|_{\rho,x}
           +n^2|R^U_{ij}(x,\cdot)|_{\rho,x}&\le C,\\
   n|(P^U_{ij}-[P_{ij}]_{U^j})(x,\cdot)|_{\rho,x}
       +n^2|(R^U_{ij}-[R_{ij}]_{U^j})(x,\cdot)|_{\rho,x}
                                               &\le C\delta_j .      \tag{1}
 \end{aligned}
$$
Moreover with $\eta=1-\log_2\sqrt{35/18}>1/2$, for any shortest displacement $h$ of length $t=|h|_1\le n$,
$$
 \boxed{\displaystyle
 \big|\mathsf T^i_{x\leftarrow x+h}R^U_{ij}(x+h,\cdot)
                  -R^U_{ij}(x,\cdot)\big|_{\rho,x}
                     \le C n^{-2}(t/n)^\eta .}                       \tag{2}
$$
The same estimates with $\eta$ and $\mathfrak d_i$ here concern derivatives of the classical curvature in this section. At nonzero curvature a pure gauge variation can rotate the curvature. We make the choice of section explicitly below.

## 2. One step

Lower the final radius once. Then every prefix endpoint is in the range of the [absolute minimum theorem](WILSON_ISOTROPIC_MINIMUM.md#1-results) since the full minimizer obeys the stationary curvature bound. Every prefix is minimizing at its endpoint by replacement. In particular
$$
                   \delta_l\le C 4^{-(j-l)}\delta_j,\qquad l\le j .   \tag{3}
$$
At the join $l,l+1$, $U^l$ is within $C\delta_{l+1}$ in link norm of the cell pullback of $U^{l+1}$. To see this, take the prefix ending at $l+1$. Its last fixed group has length at most the constant of the [word construction](WILSON_ISOTROPIC_SADDLES.md#4-keeping-the-same-radii-through-the-iteration). The estimates there give this at the top step of that group.

For this one step the reduced objective is $A_l(U^l)$ plus its pin prices at $U^{l+1}$. Its derivative on the fine field vanishes. Write $H_l$ for the Hessian in the free fine tree coordinates at this solution, $B_l$ for the mixed derivative in these and the endpoint. All derivatives are left exponential at the actual fields. The one-step stationary lift in the tree chart is $J_l^{\rm tr}=-H_l^{-1}B_l$, extended by zero on the tree links. The matrices $H_l^{\pm1}, B_l,J_l^{\rm tr}$ have uniformly exponentially local rows and columns. Their differences from their transported flat values are $O(\delta_{l+1})$ with an exponential weight. Here and below one-step constants are uniform even when the incoming action has arbitrary depth.

Indeed apply [the two-mark and transported inverse argument (10)](WILSON_ISOTROPIC_SADDLES.md#6-what-curvature-control-does-for-the-hessian) directly to this one step. For clarity the incoming series can be evaluated with a fixed spare radius: choose the final field so all prefix endpoints have chords at most $r/8$. Opening at most two insertions in the signed incoming words leaves at least one, and all but these marked factors have the spare radius. The remaining exponential in length bounds the distance between marks. In the reference and the pin terms use closeness to the pullback, then shorten paths around the two tangent factors by face swaps. The term without a face insertion or link error is exactly the adjoint lift of the flat derivative. This proves the Hessian and mixed estimates also for a one-step cut through a longer group. The uniform lower bound of the flat Hessian follows from [the fixed-stack result](WILSON_ISOTROPIC_CURVATURE.md#2-precision-and-the-complex-pole). A lift of its inverse is an approximate inverse in both orders by the path comparison. The small remainder is inverted by a geometric series, giving all assertions. In particular $H_l$ is positive, also by positivity of the full Hessian on the tree section and Schur elimination.

### 2.1 A vertical correction

Write $y=2X+\mathbf1_S$ with $S$ the odd coordinates. For a coarse scalar $\varphi$ let $L\varphi(y)$ be the uniform average over the coarse corners $X+b$ for $b_a=0,1$ on $S$ and zero elsewhere. For a coarse link field $a$ define $B^0 a(y)$ by averaging the oriented path sums of $a$ from $X$ to these corners, in a fixed coordinate order. Then
$$
        B^0 d_{\rm site}\varphi=L\varphi-\varphi\circ\pi,\qquad
                            B^0 a(2X)=0 ,
$$
where $d_{\rm site}$ is the ordinary forward gradient. Define $B^U a$ by transporting the summands to $X$ in the coarse field. For a site function $b$ put
$$
        (\nabla_{U^l} b)_{y,\nu}
                  =\operatorname{Ad}_{U^l_{y,\nu}} b(y+e_\nu)-b(y).
$$
This is a vertical variation for gauge parameter $-b$ in the convention of left multiplication at the initial site. Take
$$
                  J_l^U=J_l^{\rm tr}+\nabla_{U^l} B^U .              \tag{4}
$$
The added gauge vanishes on the roots. It is in the null space of the fine Hessian on the full links at this stationary point. Its mixed pairing with an output variation vanishes as well: differentiate invariance under this internal group in the output variable, with the vertical generator fixed on fine fields. Consequently (4) still solves the differentiated stationary equations and leaves the Schur complement unchanged. Denote the flat map by $J_l$. By the finite path formula and the bounds above,
$$
                 J_l^U=[J_l]_{U^{l+1}}+O(\delta_{l+1})                \tag{5}
$$
in a common exponential row and column norm. The same holds for $\mathfrak d_l J_l^U$ compared with $d J_l$. Multiplication of lifts in this statement incurs only a path comparison, with a polynomial length factor absorbed by the spare exponent.

Put $P^U_{ij}=J_i^U\cdots J_{j-1}^U$ with identity at $i=j$. It is an infinitesimal stationary lift for the entire prefix. At each step one can restore the background tree conditions on the tangents by internal gauge changes if required, acting also on all earlier levels. Only the representative of the tangent has changed.

## 3. The flat products

The tree lift of an endpoint gradient is the fine gradient of the parameter copied from each root. This follows by differentiating the endpoint gauge covariance in the tree frame at identity. Hence $J_l d_{\rm site}=d_{\rm site} L$ by (4). Define the flat link interpolation
$$
       (W a)_\nu(2X+\mathbf1_S)
             =\tfrac12\operatorname{avg}_{b\text{ on }S\setminus\{\nu\}}
                                         a_\nu(X+b).
$$
It commutes with gradients in the same way, for both parities in direction $\nu$. The difference $J_l-W$ kills gradients. By [one-slot exterior division](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders) on each of the finitely many offset rows,
$$
                        J_l=W+E_l d                                 \tag{6}
$$
with $E_l$ uniformly exponentially local. The division is on the cover. Use arbitrary periodic endpoint gradients to get the symbol identity. The constants are uniform from the one-step estimates.

The flat curvature response $R_{ij}=d P_{ij}$ is exactly (3) of [the flat row theorem](WILSON_HOLDER_CURVATURE.md#2-row-regularity-for-the-interpolation). Gradient changes from any intermediate section remain gradients at every lower level. In particular its rows obey (1)–(2) at identity. For links use
$$
               P_{ij}=W^{j-i}
                    +\sum_{l=i}^{j-1} W^{l-i} E_l R_{l+1,j}.           \tag{7}
$$
Each application of $W$ costs $1/2$ in unweighted row norm. The whole power is supported within a bounded distance of the projected base in its upper site units, independently of the power. Thus its weighted row cost is at most $C2^{-(l-i)}$. When multiplying the three kernels, a distance in a lower lattice projects with the appropriate scale ratio, so the exponential weights at the three native scales pay the final distance. Formula (7) gives
$$
        |P_{ij}(x,\cdot)|_{\rho,x}
          \le C2^{-(j-i)}
             +C\sum_{l=i}^{j-1}2^{-(l-i)}4^{-(j-l-1)}
          \le C'2^{-(j-i)} .                                        \tag{8}
$$
This avoids a product of one-step constants in the link norm.


## 4. Changing scales without changing the comparison frame

We use two elementary transport estimates. Distances in this section can be taken on the cover before the sums are projected to a periodic box.

* Let $K$ be a flat row from level $l$ sites to a color in the frame of an anchor $a_l$ there. Lift its coefficients by shortest paths from the anchor. Compare the product of that row with $J_l^U$ to the lift of the ordinary product anchored at $a_{l+1}=\pi_{l,l+1}a_l$. Then
  $$
        \big|[K]_{U^l,a_l} J_l^U-[K J_l]_{U^{l+1},a_{l+1}}\big|
                           \le C\delta_{l+1}|K| .                    \tag{9}
  $$
  The right norm uses a fixed exponential in level-$l$ distance from $a_l$. The left norm uses a smaller one in level-$(l+1)$ distance. Indeed apply (5), change each ordinary transport on $U^l$ to the pullback using the linkwise estimate following (3), then shorten the concatenation. The error for lengths $d,d'$ costs at most $C(1+d+d')^2\delta_{l+1}$. Use the spare exponents in $K,J_l$. This is a **linear** estimate in the ordinary row, including when it is a difference of rows. No smallness of an untransported background is used.
* A shortest lower path of length $t$ from $x$ to $y$ can be compared with any shortest path between their ancestors at level $m\ge i$. The cost in adjoint norm is at most
  $$
                C (1+t/2^{m-i})^2\delta_m .                          \tag{10}
  $$
  Indeed the projected path stays monotone in each coordinate after dropping stationary steps. Its length at level $l$ is at most $t/2^{l-i}+4$. Replacing each level by the next pullback costs in total at most $C\sum_{l=i}^{m-1}(t/2^{l-i}+4)\delta_{l+1}$, bounded by $C(1+t/2^{m-i})\delta_m$ by (3). Finish by swaps on the last level. The chosen paths are between the same lifts of endpoints. This restriction avoids any comparison around a large global holonomy.

Take $a_l=\pi_{il}x$. For links telescope
$$
  P^U_{ij}-[P_{ij}]_{U^j}
      =\sum_{l=i}^{j-1}
           \left([P_{il}]_{U^l} J_l^U-[P_{i,l+1}]_{U^{l+1}}\right)
                                                    P^U_{l+1,j}.      \tag{11}
$$
The parenthesis has weighted row norm at most $C2^{-(l-i)}\delta_{l+1}$ by (8)–(9). Its weight measures level-$(l+1)$ distance from $x/2^{l+1-i}$, equivalent up to a constant to distance from the anchor. In multiplying by the last product the triangle inequality in continuous site coordinates pays the final weight from these two factors without shrinking the exponent on the last product. Thus a **single** final exponent can be fixed for the induction, smaller than the spare exponents in (9).

Set $p_{ij}=2^{j-i}\sup_x|P^U_{ij}(x,\cdot)|_{\rho,x}$. This gives
$$
              p_{ij}\le C+C\sum_{l=i}^{j-1}\delta_{l+1}p_{l+1,j} .
$$
By (3) the coefficient sum is at most $C'\delta_j$, so $p_{ij}\le 2C$ on decreasing the initial radius. Substitution back into (11) proves the link comparison of (1). For curvature telescope in the same way with $R_{il}$ in place of $P_{il}$ inside the parentheses, adding the initial term $(\mathfrak d_i-[d]_{U^i})P^U_{ij}$. Its row norm is at most $C\delta_i 2^{-(j-i)}$ by the elementary plaquette comparison. The sum is bounded by
$$
       C\sum_{l=i}^{j-1}4^{-(l-i)}\delta_{l+1}2^{-(j-l-1)}
                            \le C'4^{-(j-i)}\delta_j .                 \tag{12}
$$
This proves the remaining estimates of (1).

## 5. Increments with a common anchor

An increment cannot be estimated by changing the two shortest paths independently at every scale. We use the same anchor even if the lower endpoints lie on opposite sides of a cell wall.

Take $t\ge1$ and $m$ minimal in $[i,j]$ with $t\le 2^{m-i}$. For $l\ge m$ use the flat difference row
$$
               K_l=R_{il}(x+h,\cdot)-R_{il}(x,\cdot)
$$
anchored for **both** terms at $a_l=\pi_{il}x$. The ordinary kernels satisfy $K_{l+1}=K_l J_l$ exactly. On the cover (4) of [the flat estimate](WILSON_HOLDER_CURVATURE.md#2-row-regularity-for-the-interpolation) gives
$$
              |K_l|\le C 4^{-(l-i)}(t/2^{l-i})^\eta                   \tag{13}
$$
with a fixed exponential weight around that anchor.

At $m$ compare the actual increment of $R^U_{im}$, transported at level $i$ as on the left of (2), with $[K_m]_{U^m,a_m}$. The cost is at most $C4^{-(m-i)}\delta_m$ by (1), (10) and the change of anchor at level $m$. Indeed the two ancestors are within bounded distance. Concatenating the path between them with a lifted row path and shortening costs $C(1+d)^2\delta_m$ at length $d$, absorbed by the spare row exponent. Multiply by $P^U_{mj}$. The resulting cost is at most
$$
           C4^{-(m-i)}\delta_m 2^{-(j-m)}
             \le C' n^{-2}\delta_j\,2^{-(j-m)}
             \le C''n^{-2}\delta_j(t/n)^\eta .                        \tag{14}
$$
For $l=m,\ldots,j-1$ telescope the common-anchor rows as in (11). By (9) applied **to $K_l$ itself**, each new error is bounded by
$$
       C4^{-(l-i)}(t/2^{l-i})^\eta\delta_{l+1}2^{-(j-l-1)} .
$$
Their sum is at most
$$
       C' n^{-2}(t/n)^\eta\delta_j
                    \sum_{k\ge1} 2^{-(1-\eta)k}
$$
by (3), finite since $\eta<1$. The endpoint row is controlled directly by (13). Together with (14) this proves (2), with a fixed final reduction in $\rho$.

For a torus choose a shortest lifted displacement for the comparison, with any order of its coordinate steps. In (9)–(14) all kernel sums can retain their cover endpoints until the estimates are taken. Equivalently lift the base fields periodically and apply the estimates to the matrix kernels on the cover. The one-step inverses used there are the convergent lifted inverse series, so periodizing commutes with taking the inverse. Repeated labels on a small torus only decrease the absolute row bound by the triangle inequality. This proves uniformity without an embedded large patch assumption.

