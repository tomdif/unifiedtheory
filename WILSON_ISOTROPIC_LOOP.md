# The normalized radial one-loop step in Wilson units

26 December 2026 · Proof for review · [Gauge interpolation](WILSON_SYM27_BETA.md) · [Stationary limit](WILSON_ISOTROPIC_APPROACH.md) · [Radial endpoint](WILSON_RADIAL_DETERMINANT.md) · [Bloch controls](scripts/wilson_isotropic_loop.py)

## 1. Result

In four dimensions use $SU(2)$ unit quaternions, $S_W=\sum_p(1-\mathrm{Re}\,U_p)$ and $b=4/g^2$. Use the 27 transverse offsets, including all 79 ordered paths of [the isotropic rule](WILSON_ISOTROPIC_ALIASES.md#1-what-changes-when-the-path-law-depends-on-the-link). This is the transverse law of the earlier sym27 background-field calculation. Here the pin precision is $12r(t)$ for
$$
      t=|M|,\qquad r(t)=t/\sqrt{c+(1-c)t^2},\qquad c=1/401.
$$
Use the **normalized** conditional density of [the marked rule (1)](WILSON_EXTERIOR_MARKS.md#1-result-and-which-transition-it-uses), on its unmarked branch. Use the regular classical stationary actions $A_i$ and the interpolation $U_i(V)$ from level $i+1$ to $i$. Write $K_i(V)$ for the positive pivot in the 49 free links per output site, using Haar tangent frames at $U_i(V)$, for input $A_i$ and the new pin. This is a different matrix from the Hessian in the final observed links.

Subtracting constants define the fresh action at order $b^0$ by
$$
    L_i(V)=\tfrac12\log\det K_i(V)-\tfrac12\log\det K_i(1)
                   -\tfrac32 \sum_h \log r(t_h(U_i(V))).               \tag{1}
$$
Use the bulk part, namely zero cover displacement in the determinant trace expansion, for all coefficient statements. Let $[B^2]$ extract the coefficient **per output site** on a constant abelian background of plaquette angle $B$ in plane 12. Let $\lambda_{i,0}=2[B^2] L_i$ be the increment in the action coefficient. Then
$$
 \boxed{\displaystyle
       \lambda_{i,0}=-\kappa+O((i+1)4^{-i}),\qquad
                \kappa=\frac{11\log 2}{3\pi^2}=0.257511806833\ldots .} \tag{2}
$$
The estimate is at **one loop** for successive nontrivial stationary backgrounds. The transient in (2) is important. It is not an $O(1/b)$ correction at any particular fixed early step. We do not presume the sign of the first step.

This gives two changes in the formulation of (Q-3) in [MH1Y §2.3](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1Y_QUANTUM_GROUP_PEIERLS_AND_REBLOCKING.md). The value $11\log 2/(12\pi^2)$ is for the inverse squared gauge coupling $1/g^2$. The factor of four for $b$ follows directly with the above plaquette normalization. Also an exact step formula without a transient uses a bounded change of the coefficient. For instance let
$$
  h_i=\sum_{l\ge i}(\lambda_{l,0}+\kappa),\qquad x_i=b_i+h_i .
$$
If $b_{i+1}=b_i+\lambda_{i,0}+O(1/b_i)$ with a **uniform** error, then $x_{i+1}=x_i-\kappa+O(1/b_i)$ and $h_i=O((i+1)4^{-i})$. From $b_0$ down to a fixed sufficiently large endpoint this prescription gives a number of doublings $b_0/\kappa+O(\log b_0)$ and a log length change $3\pi^2 b_0/11+O(\log b_0)$. Indeed the $x$ steps have size between $\kappa/2$ and $2\kappa$ and $\sum_i1/b_i=O(\log b_0)$. This counts scales of the prescription. Equating that length with a physical correlation length would require further estimates.

## 2. Which functional has this coefficient?

At a fixed regular input link mean of length $t$, the term to include in the negative log, beyond $b p_h$ and a field-independent normalizing constant, is
$$
       \log \frac{w(12b\,r(t))}{w(12b)},\qquad
       w(s)=\frac2\pi\int_0^2 e^{-su}\sqrt{u(2-u)}\,du .
$$
For large $b$ in a fixed regular neighborhood this is $-\tfrac32\log r(t)+O(1/b)$ with fixed-order derivative bounds. This follows by expanding $\sqrt{2-u}$ near zero, integrating monomials against $e^{-su}\sqrt u$, and using exponential decay on the rest. Haar tangent measure at the stationary point is independent of it. The Gaussian integration therefore gives (1). If $t$ is small this expansion need not apply. In the true integral $0<w(12b)/w(12b\,r)\le1$ even at $t=0$.

All terms in (1) have bulk representations in the regular word norm at common positive radii, of degree at least two after the constant subtraction. We give details of the continuity assertion we will use. The stationary solutions for inputs $A_i$ and $A_\infty$ differ by $O(\varepsilon_i)$ in the one-step word series, with $\varepsilon_i=(i+1)4^{-i}$, by [the stationary limit (1)](WILSON_ISOTROPIC_APPROACH.md#1-statement) and the once-marked implicit equation of §5 there. The pivot difference is of the same order in a two-endpoint series on smaller fixed radii, by marking twice. All mean lengths, their radial functions and the gauge-frame changes are analytic on this branch. Positive flat pivots have a common spectral interval in $(0,\infty)$ and a common exponential locality bound. Along $H=I+u(K_i-I)$, $0\le u\le1$, the lifted inverse construction of [the determinant proof §3](WILSON_SYM27_ONE_LOOP.md#3-one-new-determinant-as-a-local-action) gives uniform two-endpoint expansions. The difference of inverses is controlled by the exact resolvent identity using these two inverses. Integrate $\tfrac12\operatorname{Tr}H^{-1}(K_i-I)$ and take the zero-displacement part. Closing the two paths and subtracting the constant gains two insertions by the real-part identities there. These operations are linear and bounded with a fixed spare exponent. They give
$$
                 \|L_i-L_\infty\|\le C\varepsilon_i .                 \tag{3}
$$
The discarded winding terms on a torus of $M$ sites and shortest side $m$ have absolute sum at most $CM e^{-s m}$. At nonzero winding the paths must have length at least $m$ before identification. The expressions on the cover are symmetric in value under signed permutations by stationarity and invariance of the tree quotient measure, so they may be averaged. Extracting the abelian coefficient is bounded in the norm since two derivatives cost at most a polynomial in word lengths and insertion counts. In particular $\lambda_{i,0}$ has a limit at the rate in (2). It remains to determine the limit.

## 3. The gauge comparison including the length term

Use the background $U_{x,\mu}=\exp(\mathbf i B(x_1\delta_{\mu2}-x_2\delta_{\mu1})/2)$ on the cover. The stationary fine background has angle $B/4$. A transverse detour gives an extra phase with angle $\pm 2(B/4)$ times the corresponding partner offset. Averaging gives
$$
      t_1=t_2=\cos^2(B/4),\qquad t_3=t_4=1.
$$
The pins have zero mismatch, and the Wilson equations vanish by opposite staples. Induction by stationary composition gives the prescribed field and stationarity of each $A_i$ on the cover. Equivalently, first use periodic rational fluxes and take the large-period limit at each fixed depth as in [the background proof §2](WILSON_SYM27_BETA.md#2-stationary-background-and-hessians). In particular the new term $-\tfrac32\sum_h\log r$ contributes $+3c/16$ to $[B^2]$ **per site**, before the change of the pivot determinant.

Let $Q_i$ be the Hessian of $A_i$ on all links at that background, $D$ its covariant gradient, $G=D^*D$, $H_i=Q_i+DD^*$. Then $Q_iD=0$ and $H_iD=DG$. Introduce
$$
 w_i(m)=[B^2]\{\tfrac12\tau\log(H_i+m^2I)-\tau\log(G+m^2I)\}
$$
in a single lattice's own units. Here $\tau$ includes the trace per site over real colors, and $m>0$ is an auxiliary mass, unrelated to any physical mass. We claim
$$
             \tfrac12\lambda_{i,0}
                  =\lim_{m\downarrow0}\{w_i(m/2)-w_{i+1}(m)\}.         \tag{4}
$$

In the two-lattice Hessian the change from [the gauge interpolation (3)](WILSON_SYM27_BETA.md#2-stationary-background-and-hessians) is exactly
$$
       \alpha\|Pa-v\|^2\longmapsto
       \langle Pa-v,\mathsf M(Pa-v)\rangle,\qquad
             \mathsf M=\operatorname{diag}_h(12r(t_h)I_3).
$$
Here $P$ is the polar differential. No derivative of $\mathsf M$ enters the Hessian at alignment. The gauge identity $PD_f=D_cR$ for root restriction $R$ remains true. Apply equations (7)–(10) of [the interpolation](WILSON_SYM27_BETA.md#4-comparing-two-gauges-with-matched-masses) with this joint Hessian. We spell out the changes.

* At the coarse gauge endpoint the rooted translation and elimination give the same half-log tree pivot and coarse gauge determinant by the Schur identity. At the fine gauge endpoint shifting $v$ by $Pa$ now leaves $\tfrac12\tau_c\log\mathsf M$. Its nonconstant part is **exactly** $\tfrac32\sum_{h\ {\rm per\ cell}}\log r(t_h)$. Moving it to the pivot side yields (1). This cancellation is required even with identical flat Hessians.
* The gauge interpolation and the two regulating mass matrices are unchanged. Differentiating in the interpolation parameter at fixed flux uses only annihilation of joint gauge directions and gives the same Ward trace (10) there. At zero flux $\mathsf M=12I$. Thus the low/high direct and inverse estimates in [§5 there](WILSON_SYM27_BETA.md#5-vanishing-of-the-two-regulator-errors) apply. In detail the low-low symbol of the direct operator vanishes quadratically in momentum plus mass, mixed symbols at least linearly, and all flux derivatives needed through order two are bounded on removing the magnetic endpoint phase. The last property follows from (3) and the common regular series. The extra diagonal $\mathsf M$ has bounded derivatives too. In the order-$a$ inverse coefficient each low index costs one power of $(|p|+m)^{-1}$ and the flux index costs $2a$, by twisted inversion. The vanishing low-low mass differences and the exact low seam identity for the gauge row in §5 do not involve $\mathsf M$. Thus the errors after extracting $[B^2]$ are bounded by a constant times $m^2\int_{|p|\le1} (|p|+m)^{-5}\,d^4p+O(m^2)=O(m)$. The cell volume 16 cancels the square of the change in the angle. This proves (4) with the limit taken **after** the coefficient.


## 4. The singular term and the limit

The full nonlinear action affects only the integrable part of the small-mass expansion. In one lattice's units the common flat leading term of $H_i$ is $|p|^2 I$ by the transverse precision. The identity $H_iD=DG$ in magnetic symbols fixes the next term of weighted degree two to be $2\mathrm i q B J_{12}$, where $q=0,\pm2$ is the adjoint charge and $J_{12}p=p_1e_2-p_2e_1$. This uses the order $Bp$ coefficient of that identity. Uniform fixed phase and momentum derivatives follow by marking words, as above. Hence the calculation of [the singular term (13)–(14)](WILSON_SYM27_BETA.md#6-universal-singular-part-in-one-set-of-lattice-units) applies without a pin parameter. To track factors, put $\mu=m^2$ and $R=(|p|^2+\mu)^{-1}$. The angular average of the coefficient in $\partial_\mu w_i$ for one charge is
$$
     q^2(4R^3-\mu R^4)+O((|p|+m)^{-5}).
$$
The first term is from the square of the spin term with the vector half weight. The second is the orbital part after subtracting the ghost. The error uses the one extra weighted degree of the remaining direct symbol and is $O(1/m)$ after integration, uniformly in $i$. The normalized integrals of $R^3$ and $\mu R^4$ on $\mathbb R^4$ are $1/(32\pi^2\mu)$ and $1/(96\pi^2\mu)$. Since $\sum q^2=8$, integration gives
$$
       w_i(m)=\frac{11}{6\pi^2}\log m+C_i+O(m),\qquad
                             \sup_i|C_i|<\infty.
$$
The bound on the finite part follows from the common error constant and the common unit-mass bound. Inserting this in (4) gives
$$
                 \lambda_{i,0}=-\kappa+2(C_i-C_{i+1}).               \tag{5}
$$
Its averages tend to $-\kappa$ and by (3) its limit exists with the asserted rate. This proves (2). The argument does not need a convergence rate for $C_i$ as an input.

As a check, at any fixed length $j$ the normalized radial and polar stacks differ in their summed increments by
$$
        \sum_{i<j}(\lambda_{i,0}^{\rm rad}-\lambda_{i,0}^{\rm pol})
                                       =2c\,C_j^\pi
$$
where $C_j^\pi$ is [the matrix endpoint trace (11)](WILSON_ISOTROPIC_ALIASES.md#5-consequences-at-every-depth), distinct from $C_i$ in (5). This follows from alignment and the joint determinant identity. The left side counts the earlier terms at the interpolated field. The factor 16 and squared angle change cancel at each step. The right side has an exponentially converging limit. Omitting the normalizing term in every step would instead add a spurious linear term $-3cj/8$ in Wilson coefficient units.

## 5. Finite checks

The [program](scripts/wilson_isotropic_loop.py) uses magnetic Bloch cells of 3, 4 and 6 output sites, real positive masses $0.35$ and zero mass at nonsingular momenta, $c=1/401$ and $1$, and both a complex charged sector and an independently assembled neutral variation. It compares the two gauge endpoints with the direct joint expressions, the differentiated interpolation trace with the Ward form, and the normalized radial change with the endpoint determinant. All 156 finite checks in [24 cases](data/wilson_isotropic_loop.json) passed at absolute tolerance $10^{-9}$. For instance in the first charged case the half log pivot ratio is about $-0.00138054$, the normalizing correction $+0.00290658$, and the net change $+0.00152604$. Dropping the normalizer even reverses this particular sign. These finite tests check the formulas in a fiber. They do not test the singular integration or prove an interacting beta function.

