# A Wilson gap test with unweighted balls and random boundary updates

24 December 2026 AST · Proof for review · [Contour estimate](WILSON_SCALAR_FLOW.md) · [Earlier weighted patch](WILSON_PATCH_GAP.md) · [Exact scalar checks](scripts/wilson_ball_gap.py) · [Output](data/wilson_ball_gap.json)

## 1. Scope

For the ordinary isotropic four-dimensional $SU(2)$ Wilson law at coefficient $b>0$ multiplying the half-trace, consider two stochastic generators on gauge-invariant scalars. Each acts on the **four-dimensional Euclidean** measure. Use probability Haar and the unit $S^3$ metric. Write $Q_i=I-\mathbb E_i$, where $\mathbb E_i$ is conditional averaging in link $i$.
$$
 H=\sum_i Q_i\quad\text{(rate one heat bath at every link)},\qquad
 L=\sum_i \nabla_i^*\nabla_i\quad\text{(weighted diffusion)} .
$$
Denote either by $G$. The physical transfer gap $\gamma$ is measured per ordinary lattice tick. We use the finite-size method for positive local operators with a common ground state, as in [the general inverse-square criterion](https://arxiv.org/abs/2409.09685) and the [Wilson patch calculation](WILSON_PATCH_GAP.md). Here the local generators annihilate constants exactly. The obstruction to applying that method directly to a spatial Kogut–Susskind Hamiltonian in [Gemini C28 §2](mass_gap_swarm_20261221/route_c_crossover/WAVE28_OUTSIDE_THE_BOX_ACTION_CONE_FISHER_CLEARING_AND_SPIN_GRADIENT.md) does not apply to this Euclidean generator.

The new features are a conversion from the heat bath to physical decay using the angles of projections, a local hypothesis with **unit weights on every internal link**, and a way to pay for bad boundaries by using the unused mixed second derivatives. The local hypotheses below are unproved for large $b$.

Use a real ball radius $R\ge128$. The patch with center $z$ contains all links whose midpoints are at Euclidean distance $<R$ from $z$. Include all incident Wilson plaquettes, freezing the exterior variables. Call an exterior good if the conditional gap of the indicated $G$ is at least $\lambda_*$, on functions invariant under gauge transformations at vertices having all incident links in the patch. For $H$ this means $\sum_{i\text{ in patch}}\|Q_i f\|^2\ge\lambda_*\operatorname{Var}f$ in that conditional law. For $L$ use $\nabla_i$ in place of $Q_i$. The generators in these tests have no edge weights.

Here are two sufficient conditions, each needed at just one radius.

* **Every exterior.** If all exteriors are good then on periodic four-tori with sides $>4R+8$ the respective gauge-invariant gaps satisfy
$$
 \boxed{\displaystyle
        \Gamma_H\ge\tfrac23\lambda_*-\frac{2}{R^2-2},\qquad
        \Gamma_L\ge\tfrac23\lambda_*-\frac{24b}{R^2}.}              \tag{1}
$$
Use the relevant one of the two inequalities. Thus constants just above 3 for heat bath and 36 for diffusion in units $1/R^2$ and $b/R^2$, respectively, suffice for large $R$.
* **Randomized exterior.** Evolve just the exterior shell of midpoints at distances in $[R,R+1]$ by the corresponding conditional generator for the time in the table. The interior and more distant exterior are fixed during these updates. If the probability of reaching a good exterior from each initial configuration is at least $0.9$, the following bounds hold. The weaker averaged condition in §5 also suffices.

| Generator | $\lambda_*$ | Shell evolution time | Lower bound on $\Gamma$ | Lower bound on $\gamma$ |
|---|---:|---:|---:|---:|
| $H$ | $6/R^2$ | $R^3/10^6$ | $0.535/R^2$ | $0.595/R$ |
| $L$ | $72b/R^2$ | $R^3/(10^7 b)$ | $6.24b/R^2$ | $2.03/R$ |
| $L$ | $144b/R^2$ | $R^3/(10^7 b)$ | $34.1b/R^2$ | $4.70/R$ |

All tests use finite sets, including the links needed by the shell update. The transfer conclusions apply to all spatial rectangles with sides $>4R+8$. In a construction with spacing $a$, a bound $aR\le R_0$ makes the rates physical lower bounds after dividing the last column by $a$. A nontrivial continuum theory and control of the local hypotheses on such a trajectory are still required.

## 2. A local operator for the heat bath

The argument in [the scalar flow proof §§2–3](WILSON_SCALAR_FLOW.md) requires an operator $A\ge0$ on a direct sum of link spaces, with a map $d$ satisfying $d^*d=G$ and $Ad=dG$. It also requires the off-diagonal estimate (2) there. We construct these for the heat bath, with the same distance convention and $J=3$.

Let $\mathcal H=L^2(\mu)$ and use $\mathcal K=\bigoplus_i Q_i\mathcal H$, $df=(Q_i f)_i$. For each pair of distinct links let $P_{ij}$ project orthogonally onto $Q_i\mathcal H\cap Q_j\mathcal H$. Define
$$
      (Bv)_{ij}=P_{ij}(v_i-v_j)\quad(i<j),\qquad A=dd^*+B^*B.
$$
Since $P_{ij}Q_i=P_{ij}=P_{ij}Q_j$, $Bd=0$. On $\mathcal K$ the diagonal blocks of $A$ are $I+\sum_{j\ne i}P_{ij}$ and the off-diagonal blocks are $Q_i Q_j-P_{ij}$. Each has off-diagonal norm at most one by removing the common range. For links with no common plaquette the conditional expectations commute, so the off-diagonal block vanishes. This gives $J=3$ by the same midpoint count. If all the remaining off-diagonal norms are at most $c$ one can take $J=3c$. The diagonal can involve faraway links as operators on $\mathcal H$, but it does not change the link index and hence commutes with the exponential index weights. Positivity holds on the whole direct sum.

If on arbitrarily long rings over a fixed spatial torus the scalar gap is bounded below by $\Gamma>0$ in the physical subspace, the contour estimate gives
$$
       \gamma\ge
       \sup_{Q>\Gamma}\sqrt{\Gamma/Q}\operatorname{arcosh}
                             (1+(Q-\Gamma)/J),                    \tag{2}
$$
using $J=3$ for $H$ and $J=3b$ for $L$. Indeed $df$ for an observable of one slice is zero at every link outside that slice. In (5) of the scalar flow argument take $k=0$, use the spectral theorem and let the ring grow with the separation fixed. For the smooth ratio of first excited state to vacuum the scalar variance and gradient norms are bounded uniformly in the ring length by compactness of the fixed slice. The centered covariance tends to $e^{-\gamma D}$ by the ordinary transfer. Now let the separation $D$ grow and the resolvent slack decrease to zero. The same exponential rate for local observables holds in periodic local limits as all sides grow, using the uniform finite-ring estimate on fixed smooth gauge-invariant cylinder readings, followed by the spectral theorem on the dense reflected domain. Constants independent of the supports are unnecessary for this last assertion.

For instance, [the earlier patch hypothesis](WILSON_PATCH_GAP.md#1-a-concrete-sufficient-inequality) with $b_*=2$, side $N\ge1000$ gives $\Gamma_H\ge0.52/N^2$. Taking $Q=0.1$ in (2) gives $\gamma>0.586/N$ under the very same hypothesis. Only the infinite-clock rate is compared here. The earlier uniform prefactor for arbitrary growing slab observables is a different conclusion.

## 3. Averaging the balls

Use ordinary Lebesgue measure $dz$ over all centers of the continuous flat torus. Write $x_i$ for a link midpoint, $V$ for the volume of a radius $R$ Euclidean four-ball, and
$$
   a(x)=(1-|x|^2/R^2)_+,\quad a_{zi}=a(x_i-z),\qquad
   G_z=\sum_i a_{zi}G_i,\qquad C(h)=\int a(x)a(x+h)\,dx .
$$
We periodize the profile. Since the periods exceed $4R+8$, nonzero overlaps come from a unique Euclidean displacement, and we use its length as the argument of $C$. In particular $C$ decreases weakly with distance by integrating intersections of balls (slice along the displacement). Direct radial integration gives
$$
 B=\int a=V/3,\quad D=C(0)=V/6,\quad
   \int|\nabla a|^2=8V/(3R^2),\quad D-C(h)\le V |h|^2/(3R^2).       \tag{3}
$$
For the last estimate use half the squared translation difference, the integral along the segment, and one quarter of the total gradient energy by rotation invariance.

There is also a lower estimate. For $t=|h|/R$,
$$
             1-C(h)/D\ge \frac{2t^2}{2+3t^2}.                     \tag{4}
$$
If the balls intersect, integrate the difference of the two profiles centered at $\pm h/2$ against the coordinate along $h$. This gives $|h|B$. The squared coordinate integrated on the union is bounded by $2V(R^2/6+|h|^2/4)$, using both balls separately. Cauchy–Schwarz with squared profile difference $2(D-C(h))$ proves (4). For disjoint balls the assertion is immediate.

Fix a real smooth gauge-invariant $f$, write $v_i=Q_i f$ or $\nabla_i f$ and $E=\sum_i\|v_i\|^2>0$. Denote the good exterior indicator of the patch at $z$ by $g_z$. All such indicators are measurable, for instance by testing the gap on countably many dense smooth functions averaged over interior gauge transformations. Only finitely many link sets occur on a finite torus. Put
$$
    r=\frac{1}{BE}\sum_i\int a_{zi}\mathbb E[g_z|v_i|^2]\,dz .
$$
Then
$$
                       \int\|G_z f\|^2\,dz\ge
                  \lambda_* r^2 B^2 E/V.                          \tag{5}
$$
Indeed $\sum a_{zi}\mathbb E[g_z |v_i|^2]$ is the pairing of $G_z f$ with $g_z(f-\mathbb E_{\rm patch} f)$, where the expectation averages the patch given its exterior. Restrictions of $f$ have the required invariance. Apply Cauchy–Schwarz jointly in $z$ and the Gibbs law. The squared norm of the second factor is at most $VE/\lambda_*$ by the unweighted local gap on the good event and the fact that each link lies in patches whose centers have volume $V$. This step uses no bound on the smallest positive value of $a_{zi}$.

## 4. The unused mixed terms

Use $\eta=9/10$. Write $D_j$ for $Q_j$ or $\nabla_j$, and use **ordered** pairs in
$$
        S=\sum_{|x_i-x_j|\ge(1-\eta)R}\|D_j v_i\|^2 .
$$
For the two generators we prove
$$
  \frac{\|G f\|^2}{E}\ \ge\ \frac23\lambda_* r^2-D_0+\kappa\frac{S}{E},
 \qquad
 \begin{array}{c|cc}
      &D_0&\kappa\\\hline
   H&2/(R^2-2)&2/203-2/R^2\\
   L&24b/R^2&2/203
 \end{array} .                                                     \tag{6}
$$
The constants at distance $R/10$ come from (4). If every boundary is good, $r=1$ and discarding $S$ proves (1) by the spectral theorem. In finite volume both generators have only constants as kernel by equivalence with product Haar. For the diffusion one can apply the quadratic estimates directly to smooth eigenfunctions by ellipticity. For the bounded heat bath smooth invariant functions are dense.

**Weighted diffusion.** For distinct links $i,j$, integration by parts twice on the product gives
$$
 \langle L_i f,L_j f\rangle
 =\|\nabla_j\nabla_i f\|^2+
       \mathbb E\langle\nabla_i f,(\operatorname{Hess}_{ij} S_{\rm act})\nabla_j f\rangle .
$$
The second term is zero except on cofacial pairs, and there its block norm is at most $b$. In $D\|L f\|^2-\int\|L_z f\|^2\,dz$ the mixed terms have nonnegative coefficients $D-C(x_i-x_j)$. Keep the distant second derivatives using (4). Pay for the possibly negative Hessian terms by the row bound using (3), six opposite links at distance 1, and twelve perpendicular at distance $1/\sqrt2$. The cost is at most $bV(6/3+12/6)E/R^2=24bDE/R^2$. Combining with (5) proves (6).

**Heat bath.** Set $O=C(1)$, $A=C(1/\sqrt2)$, so $D\ge A\ge O\ge D(1-2/R^2)>0$. Split $H_z=\sum_{\alpha=1}^4 H_{z,\alpha}$ by link direction. As in [the directional square comparison](WILSON_PATCH_GAP.md#matching-both-types-of-noncommuting-pairs), increase the left side of (5) to
$$
       Y=\int\left(\|H_zf\|^2+(A/O-1)\sum_\alpha
                                     \|H_{z,\alpha} f\|^2\right)\,dz .
$$
After dividing by $A$, the coefficients in the ordered expansion in $\langle Q_i f,Q_j f\rangle$ are $C(h)/O$ for parallel and $C(h)/A$ for perpendicular pairs. On cofacial pairs these equal 1. On all other distinct pairs they are at most 1 by the minimum nonzero separations for the two types. The projections of those pairs commute and their inner product is $\|Q_j Q_i f\|^2$. On distant pairs the shortfall is at least $2/203-2/R^2$ by (3)–(4). The excess on the diagonal is $(D-O)/O\le2/(R^2-2)$. Finally $B^2/(VA)\ge2/3$. This proves (6) in the other case.

## 5. Randomizing a shell

For a center $z$ let $\mathcal J_z$ be the shell in §1 and let $P_{z,T}=\exp(-T\sum_{j\in\mathcal J_z}G_j)$ update that shell conditionally, holding everything else fixed. The following is the precise sufficient input on the reachability of good exteriors, for each link $i$ and almost every configuration $U$:
$$
       \frac1B\int_{|x_i-z|\le\eta R} a_{zi}(P_{z,T}g_z)(U)\,dz
                       \ge p .                                   \tag{7}
$$
There is no supremum over configurations remote from these patches to test. All exteriors and all transition kernels involved depend on finite incident sets. Uniform probability at least $9/10$ implies (7) with $p=0.81$, by integration of the inner profile fraction $3\eta^4-2\eta^6$. Other ways of proving the average are allowed. A bare equilibrium probability over exteriors would be a weaker assertion and does not by itself give (7).

Set $s_R=3((1+1/R)^4-1)\le13/R$. Then
$$
                 \sqrt p\ \le\ \sqrt r+
                     \sqrt{2Ts_R\,S/E}.                           \tag{8}
$$
Couple a stationary input $U$ to its output $U'$ through $P_{z,T}$. Use the squared norm integrated over $i,z,U,U'$ with weight $a_{zi}/(BE)$ on the restricted centers of (7). The norm of $g_z(U')v_i(U)$ is at least $\sqrt p$ by (7). Replacing $v_i(U)$ by $v_i(U')$ gives a norm at most $\sqrt r$ by stationarity. The replacement cost squared for a fixed $z,i$ without the indicator is at most
$$
  2\langle v_i,(I-P_{z,T})v_i\rangle
       \le 2T\sum_{j\in\mathcal J_z}\|D_j v_i\|^2 .
$$
In the diffusion case the variable $U_i$ is held fixed, so derivatives at the two configurations are in the same tangent space. Equivalently use an invariant orthonormal frame at $i$. The inequality uses $1-e^{-Tx}\le Tx$ on the nonnegative spectrum. Every contributing pair has distance at least $(1-\eta)R$. For fixed $i,j$ the allowed centers with $j$ in the shell have total weighted volume at most $V((1+1/R)^4-1)=Bs_R$. Summing and using the triangle inequality proves (8). This is where one power of $R$ is gained from the shell volume.

With $A_0=2\lambda_*/3$, $K=\kappa/(2Ts_R)$ and any $h>0$, (6)–(8) imply
$$
              \Gamma_G\ge
      \frac{2A_0 h p K}{K+2A_0 h}-A_0h^2-D_0.                     \tag{9}
$$
Indeed set $x=\sqrt{2Ts_R S/E}$ and use $r^2\ge2hr-h^2$ followed by the weighted Cauchy–Schwarz inequality for $2A_0h\,r+Kx^2$ at $\sqrt r+x\ge\sqrt p$. The table uses $h=0.8$. In units $1/R^2$ for heat bath, $K$ exceeds 374. In units $b/R^2$ for diffusion it exceeds 3780. The expression in (9) increases with $K$. The [rational check](scripts/wilson_ball_gap.py) substitutes these smaller values and checks (2) with $Q=0.1$ for the heat bath and $Q=0.1b$ for the diffusion, using an upper Taylor bound on the hyperbolic cosine. The [Lean calculations](UnifiedTheory/Audit/WilsonBallGap.lean) cover the scalar reductions and the [query file](scripts/CheckWilsonBallGap.lean) lists their axioms.

## 6. Limits of the method

The test has shifted the problem to the unweighted conditional gap and the finite-time probability in (7). The second requirement concerns the ability to escape bad exteriors even for a concentration of the tested derivative on unusual configurations. Local gauge invariance removes the need to test nonphysical functions at interior vertices. No rate is assumed for changing a protected topological sector globally. Slow sectors visible on the ball may still invalidate its gap hypothesis. In particular the scaling $R^{-2}$ alone carries no conclusion without the constants or strict inequalities in (1) or (9).
