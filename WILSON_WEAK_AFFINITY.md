# When the local observations detect a weak Wilson seam

25 December 2026 AST · Proof for review · [Swap correction](WILSON_SWAP_CORRECTION.md) · [Two-wiring interpretation](WILSON_TWO_WIRINGS.md) · [Weak-seam log](WILSON_WEAK_PURITY.md)

## 1. Two size thresholds

Use the same law as in [the weak-step calculation](WILSON_WEAK_PURITY.md#1-which-quantity-approaches-one), including only ordinary-arc links after integrating the spins on the two weakened temporal steps. Write $\mu_g$ for one copy, $p=\mu_g\otimes\mu_g$ and $q$ for the **normalized** law with one connection exchanged between the copies. Use $B=\sqrt b$, $V=(4L)^3$ and $0\le g\le0.7453$. For densities on the same space write $\mathcal H(p,q)=\int\sqrt{pq}$ for their affinity. Then for sufficiently large $b,L$ independently, with absolute $c>0$,
$$
 \boxed{\begin{aligned}
     \mathcal H(\mu_g,\mu_0)&\le \exp(-c g^8 V b^{-2}),\\
     \mathcal H(p,q)&\le \exp(-c g^8 V b^{-4}),\\
     \mathbb E_p d&\ge c g^8 V b^{-4}.
 \end{aligned}}                                                      \tag{1}
$$
Here $d$ is the unnormalized log straight-to-swapped ratio, so $q=p e^{-d}/P_g$. The first comparison turns **both** weak steps off in the second law. This use of $\mu_0$ differs from the auxiliary single-sheet reference in [the centered Ward argument](WILSON_CENTERED_WARD.md).

For $L\ge C b^{39/50}\log(2b)$, (7) and the last paragraph of [the mean log calculation](WILSON_SWAP_CORRECTION.md#3-the-mean-of-the-uncorrected-log-swap) give, for some $\epsilon>0$,
$$
       \mathbb E_p d\le C (g^8+g^4 b^{-\epsilon}) V b^{-4}.          \tag{2}
$$
Thus the direct Jensen price has order $V b^{-4}$ for fixed $g>0$ in this range. At $V/b^4\to\infty$ the wiring is locally distinguishable in the sense of (1). Yet [the corrected comparison](WILSON_SWAP_CORRECTION.md#1-a-gain-beyond-the-uncorrected-comparison) allows $P_g\to1$ for some such sequences. This separates a local statistical effect from the desired trace estimate.

We also obtain a lower bound on the exterior score $F_g$ of the original calculation,
$$
          \int_0^g\|F_u\|_2\,du\ge c g^4\sqrt V,\qquad
          \int_0^g\|F_u\|_2^2\,du\ge c g^7 V.                        \tag{3}
$$
The norms are under the actual laws at $u$. These estimates cover only the weak part of a proposed interpolation to strength $b$.

## 2. Strict curvature at the flat background

Fix a spatial edge $e=(i,j)$ on the seam. Put all boundary links equal to one except that slot, set to $x$ below and $y$ above. Write $K(x,y)=\exp W_g(X,Y)$ and normalize by $K(1,1)$. For a unit imaginary direction on each side, denote derivatives along $x=\exp(t a), y=\exp(s c)$ by $\partial_x,\partial_y$. At $x=y=1$ there is a uniform $c_0>0$ such that
$$
        h(g):=-\partial_x^2\log K\ge c_0 g^4,\qquad
                 \partial_x^2\partial_y^2\log K\ge c_0 g^4 .         \tag{4}
$$
Directions on the two sides can be unrelated. To verify the signs, remove the interaction on $e$ and use the remaining $O(4)$ ferromagnetic spin law. With spin variables $u_i,u_j\in SU(2)$ and normalized characters $\phi_n=\operatorname{Tr}\pi_n/(n+1)$ of the irreducibles of highest weight $n$, put
$$
                q_n=\mathbb E_{\setminus e}\phi_n(u_i^{-1}u_j).
$$
We have $q_n\ge0$. Reflect the even spatial torus across the bond midpoint and the opposite plane, cutting only edges. Omitting $e$ preserves this reflection. Each remaining cut-edge factor $e^{g u\cdot v}$ is a positive definite kernel since the exponential has nonnegative power coefficients. The internal weights are mirror copies. Thus the expectation of each matrix element at $j$ times its conjugate at $i$ is nonnegative by Gram expansion. Sum these expectations to get the assertion.

There is a crude strict lower bound $q_1\ge e^{-24g}g^3/64$. In the numerator of $\mathbb E_{\setminus e} u_i\cdot u_j$, keep a single three-edge path around one elementary square from $i$ to $j$ at degree one, and set every other edge incident on the four path vertices to degree zero. Every term of the real coordinate power expansion has nonnegative integral since each spin moment is zero with an odd coordinate power and nonnegative otherwise. Integrating on the four vertices gives $g^3/4^3$ since $\mathbb E u u^t=I_4/4$. The remaining partition cancels against the denominator up to $e^{24g}$ by bounding the removed edges individually. This proves the lower bound.

The class function $e^{g\operatorname{Re}z}$ is $\sum_n b_n(g)\phi_n(z)$ with $b_n\ge0,b_0\ge1,b_1\ge g$. Indeed $\operatorname{Re} z=\phi_1(z)$ and each power of this normalized character is a convex combination of normalized characters by the tensor product rule. The weights sum to $e^g$, and the factorial series controls their moments of all fixed orders because only $n\le k$ occurs at degree $k$. In the removed-edge law, the pair of spins is invariant under simultaneous left and right multiplication. Averaging these two rotations independently and using the scalar matrix average in each irreducible therefore gives
$$
         \frac{K(x,y)}{K(1,1)}
                 =\sum_n p_n\phi_n(x)\phi_n(y),\qquad
            p_n=\frac{b_n q_n}{\sum_j b_j q_j}.                    \tag{5}
$$
Indeed the inserted character is that of $u_i^{-1}x u_j y^{-1}$, so the two averages replace the $x$ and $y^{-1}$ matrices by scalar matrices with the indicated normalized traces. The $p_n$ form a probability distribution with $p_0\ge e^{-g}$ and $p_1\ge e^{-25g}g^4/64$. Along any unit direction, $\phi_n(\exp(t a))=\sum_{j=0}^n e^{i(n-2j)t}/(n+1)$ has first derivative zero and second derivative $-\lambda_n=-n(n+2)/3$ at zero. The two quantities in (4) are therefore $\mathbb E_p\lambda_n$ and $\operatorname{Var}_p(\lambda_n)$. The latter is at least $p_0p_1$ since $\lambda_1-\lambda_0=1$. This proves (4). This use of reflection is only for the exactly flat deleted-edge spin integral.

## 3. Many ordinary neighborhoods

We first prove a simultaneous bound for arbitrary finite sets $\mathcal B$ of distinct **strong** faces in the one-copy law,
$$
      \mathbb E_{\mu_g}\exp\left(\frac b{12}
               \sum_{f\in\mathcal B}|1-U_f|^2\right)
                                                \le4^{|\mathcal B|/3}. \tag{6}
$$
Assign each face to one of its spatial axes. For a single family use that spatial clock and multiply the exponent by three. On each affected step this changes the corresponding Gaussian crossing strengths $b$ to $b/2$, using weights normalized as $e^{-b|1-U_f|^2/2}$. A wider crossing Gaussian is bounded above by four times the old one in positive operator order by the [ambient Fourier comparison](WILSON_CURVATURE_AVERAGES.md#2-a-moment-bound-for-a-skew-insertion-in-a-transfer). The Schur product with the other positive factors, static half weights and gauge projection preserve this comparison. The modified transfer on each step remains positive and commutes with the gauge average, even for different changes on different steps. Hence its Schatten norm of order the period is at most $4^{m_i}$ times the original norm, with $m_i$ the number of changes on that step. Apply Hölder to the product of these operators over the period and divide by the original trace. Applying ordinary Hölder over the three families proves (6). Temporal plaquettes incident on an **ordinary** step are included. All these readings use only ordinary-arc links.

Select one spatial orientation and a grid of at least $c V$ slots of that orientation, with a sufficiently large fixed separation. One can greedily remove fixed-radius neighborhoods. For (1) in its two-copy comparison we will leave free only the variables $X_1(e),Y_1(e)$ in these slots, freezing every other variable in the arcs, including all variables in the second copy. For the one-copy comparison leave only $X(e)$ free across the grid. In both cases work at the first seam.

For each free link its strong log weight, keeping the others fixed, has the form $b z\cdot a$ where $a$ is the sum of five unit staples, four spatial and one inward temporal. No such face contains two free links. Define the center as $a/|a|$ when defined. Choose a fixed spatial cube radius $m$ and a sufficiently small fixed tolerance $\delta>0$, to be specified in §4. A grid slot is good if each free-link sum has $|a|\ge4$, and the incident spatial layers on the cube of radius $m$ around that slot can each be gauged within $\delta$ of the identity on all links, after filling the free slot with its center. Goodness is measurable from the frozen data. In the one-copy comparison require it on both layers including the fixed one. The grid separation is chosen larger than $4m+10$.

For this choice of $m,\delta$ there is a fixed $\eta>0$ such that the slot is good whenever all spatial face chords on these cubes and the inward temporal face chords at the free slots are below $\eta$ in the original configuration. Indeed each staple then lies within $\eta$ of the observed link and its center within $2\eta$. A coordinate tree on the cube expresses each gauged link as a product of at most $C_m$ face holonomies up to conjugation. Thus reducing $\eta$ suffices. The witnessing sets of faces can be taken disjoint between slots. By (6), under the original law, except on a set of probability $\le e^{-c b V}$ at least half the selected slots are good. To see this, the union of the sets has at most $C_m V$ faces. A failure of the fraction condition would give a sum of squared chords at least $c_m\eta^2 V$. Exponential Markov with (6) proves the assertion for sufficiently large $b$. No estimate for bad neighborhoods in the swapped law is needed.


## 4. A test stable under sequential exposure

Fix the exterior data of §3, and expose the free slots one at a time in an arbitrary fixed order. A slot in the two-copy calculation includes its pair of free links. At each step include the previous observations in the conditioning and **integrate** all not yet exposed. We show that the conditional affinity at every good slot is bounded by
$$
  \begin{cases}
      1-c g^8 B^{-4} & \text{in the one-copy comparison},\\
      1-c g^8 B^{-8} & \text{in the two-copy comparison}.
  \end{cases}                                                       \tag{7}
$$

For the original law, strip off the single-slot strong factors. The remaining dependence on the current variables comes from $W_g$ at the first seam. Use the two fixed local gauges of a good slot. Use geodesic coordinates about its centers, transported to these gauges. Subtract the value of the log weight at the centers. The resulting function, through four derivatives in a fixed neighborhood of the origin, is within
$$
                    g^4(C e^{-c m}+C_m\delta)                       \tag{8}
$$
of the corresponding difference in the flat log integral of §2, where the reference center is one and the axes are transported by the fixed local gauges. To see this, retain the terms of [the cube decomposition with derivatives](WILSON_WEAK_PURITY.md#2-a-local-decomposition-including-derivatives) meeting the slot and contained in the chosen cube. All omitted terms that vary with the slot have radii at least $c m$, or belong to the exponentially small final torus difference. For the retained terms use their separate gauge invariance on the cube and bounded one-higher derivatives. Center subtraction also bounds the order-zero difference. The same argument on the flat torus estimates the tails there. This proves (8) uniformly over the other free variables and all earlier observations. The statement uses unscaled charts, before multiplying the geodesic variables by $1/B$.

Here is why integration over the unobserved links preserves this estimate. In the conditional log density take the measure on these links with the current slot at its center and normalize it. The varying factor after extracting the fixed flat reference is the expectation of $\exp E$ in this measure, where $E$ obeys (8) through four derivatives. The integral of the exponential is bounded below by the exponential of minus its uniform error. Differentiation under the integral and the product and quotient rules give the same estimate for the log of the expectation up to a fixed factor for errors at most one. The strong factors of the current slot are independent of all the other free variables. Thus neither the number of subsequent slots nor $b$ enters this bound. An additive constant in the marginal log density has no effect on these derivatives.

Choose $m$ large and then $\delta$ small so that the errors in the derivatives at the centers are less than $c_0g^4/4$. The corresponding flat derivatives stay within $c_0g^4/4$ of their central values on a fixed sufficiently small ball, by the uniform order-five bounds on the varying part of the flat log. For the two-copy **swapped** law, after freezing the indicated exterior, the remaining $X_1$ and $Y_1$ arrays are independent. They interact only with the fixed second-copy sheets. Thus even after partial exposure its mixed derivative is zero. For the one-copy comparison at strength zero the log of the factor after removing the strong weights is constant. The strong weights cancel in both comparisons.

Now scale the coordinates by writing the links as $\exp(z/B)$ times their centers, on a fixed small tangent cube, using $z$ for all three or all six real coordinates. Let $u,v$ be the two conditional densities there with respect to Lebesgue measure in $z$. Both are bounded above and below by absolute positive constants. Indeed the strong density for each free link relative to its value at the center is $\exp(b|a|(\cos(|z|/B)-1))$. With $4\le |a|\le5$ its Haar integral is comparable to $B^{-3}$ by the polar sine formula and the quadratic bounds on $1-\cos t$ for $0\le t\le\pi$. The weak factors change by at most a fixed ratio over **all** values of a free link since each enters one seam edge. This persists after integration of the later slots. The local Haar Jacobian is comparable to $B^{-3}$ on the fixed cube per link.

For the log density difference $\log u-\log v$ we therefore have on the cube a derivative of constant sign and absolute value at least $c g^4 B^{-\ell}$, where $\ell=2$ with derivative $\partial_{z_1}^2$ in the one-copy case and $\ell=4$ with $\partial_{z_1}^2\partial_{z_4}^2$ in the two-copy case. Integrate against a nonnegative smooth bump of integral one inside the cube and move all derivatives onto the bump. Since the log is Lipschitz on the range of $u,v$ there, this yields
$$
        c g^4 B^{-\ell}
            \le C\int_{\rm cube}|\log u-\log v|
            \le C'\int_{\rm cube}|u-v|
            \le C''\sqrt{1-\mathcal H(u,v)} .
$$
The affinity in the last expression uses the entire conditional laws. The last inequality follows by factoring $u-v$ through square roots and applying Cauchy–Schwarz. This proves (7).

## 5. Combining the tests

The joint conditional affinity given the exterior is at most the product of the bounds in (7) for the good slots. Indeed write each density as a product of sequential conditional densities and integrate from last to first, using the bounds uniform over earlier observations. On bad slots use one. Let $\lambda=c_1 g^8 V B^{-2\ell}$ for a small enough absolute $c_1>0$. The resulting conditional affinity is at most $e^{-\lambda}$ on the exterior event with at least half good, and at most one otherwise. For the total affinity, apply Cauchy–Schwarz to the exterior integral of this conditional affinity times the square root of the two exterior densities. Its square is at most the mean **under the first law alone** of the conditional affinity squared. With $\beta\le e^{-c b V}$ the bad-exterior probability, this is bounded by
$$
                      (1-\beta)e^{-2\lambda}+\beta
                                                   \le e^{-\lambda},
$$
since $\beta\le1/(e^\lambda+1)$ for sufficiently large $b,L$, uniformly even at small $g$. This proves the first two estimates of (1). Finally
$$
          \mathbb E_p d
              =\operatorname{KL}(p\Vert q)-\log P_g
              \ge -2\log\mathcal H(p,q)
$$
by Jensen and $P_g\le1$. This proves (1).

For a wiring sign with equal **unnormalized** prior weights the posterior mean is $F=\tanh(d/2)$. In the mixture with density $(p+P_g q)/(1+P_g)$ one has
$$
          \mathbb E(1-F^2)\le
                      \frac{2\sqrt{P_g}}{1+P_g}\,\mathcal H(p,q).
$$
This follows from the arithmetic-geometric mean inequality in the denominator of the posterior variance. The same estimate holds if the other seam sign is also summed, by exchanging the labels on a whole arc and noting that the posterior given all the arcs is unchanged by knowledge of the other sign. Conversely when $g>0$ is fixed, the period condition of (2) holds and $V/b^4\to0$, (2) and Jensen imply $P_g\to1$ and $\mathcal H(p,q)\to1$. In this range the mean posterior variance tends to one by the square-root bound on total variation. Thus the power threshold in this comparison is sharp.

## 6. An integrated lower bound for the exterior score

Let $U$ be the sum of the two integrated seam log factors, so $F_g$ is $b\,\partial_g U$ centered in the one-copy law. Choose a fixed imaginary unit on one spatial link per site on the first sheet, of the orientation used above. Let $D_i=B^{-1}\nabla_i$ denote that single direction and $D_i^*$ its adjoint in the actual law. Use
$$
               T=\sum_i (D_i^*)^2 1,\qquad
               \mathbb E T=0,\qquad \|T\|_2\le C\sqrt V.             \tag{9}
$$
To prove the norm bound write $s_i=D_i\log\mu_g$ for the derivative of the log density. Then $(D_i^*)^2 1=s_i^2+D_i s_i$. The strong part of $s_i$ is bounded in every fixed moment by the single-face bound (6), or its one-face specialization, and its next derivative is bounded uniformly. The weak terms are bounded by the local derivative estimates. For a distant link $j$ with no shared strong plaquette, move the two adjoints at $j$ onto $s_i^2+D_i s_i$. Every nonzero term contains a mixed weak derivative, bounded by $C e^{-c d(i,j)}$ since a varying cube has to reach both links. By Cauchy–Schwarz the pairing is bounded by the same exponential up to constants. For nearby links use the moment bounds. Summing proves (9).

In the pairing $\langle T,F_g\rangle$ both derivatives move to $b\,\partial_g U$, with the two inverse factors of $B$ canceling $b$. Tree gauge on the local cubes shows
$$
          \left|V^{-1}\langle T,F_g\rangle + h'(g)\right|
                         \le C g^3 (1/B+e^{-c L}).                   \tag{10}
$$
For detail, at each fixed configuration and each cube gauge the spatial fields on that cube by transformations held fixed during differentiation. The rotated unit derivative direction on the varied link can depend on the cube. At identity the twice-differentiated cube term is independent of the unit direction by global conjugation. Thus the sum of those flat readings, including the corresponding residual term on the torus, equals $-h'(g)$. The mean discrepancy on each cube is bounded by the one-higher derivative estimate $C g^3 e^{-c m}$ times the expected sum of chords from one there. The latter is at most a polynomial in $1+m$ times $1/B$ by finite fillings. Use the uniform exponential estimate on the last torus difference. This proves (10).

Use Cauchy–Schwarz and (9), integrate (10) in strength from zero and use $h(0)=0$ and (4). The integrated error is $\le C g^4(1/B+e^{-cL})$ and can be absorbed uniformly. This gives the first inequality of (3). The second follows by Cauchy–Schwarz on $[0,g]$. No pointwise monotonicity of $h$ has been assumed.


## 7. Checks

[The exact finite checks](scripts/wilson_weak_affinity.py) with [recorded output](data/wilson_weak_affinity.json) include a second-moment design giving $1/64$ on the three-edge path with its closing reading, 1,035 independent binomial coefficients, 144 mixed derivatives and 30,300 exterior combinations. The [Lean module](UnifiedTheory/Audit/WilsonWeakAffinity.lean) and [axiom list](scripts/CheckWilsonWeakAffinity.lean) compiled with eleven finite deductions. They include the two-character variance floor and the passage from a conditional to an exterior bound. The reflection, locality and conditional integral arguments above are for mathematical review.

