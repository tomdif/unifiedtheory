# The regular fluctuation map on smooth densities

23 December 2026 · Research proof for review · [Transport](WILSON_SYM27_SMOOTH_TRANSPORT.md) · [Real integral](WILSON_SYM27_REAL_LAPLACE.md) · [Fixed order](WILSON_SYM27_FINITE_ORDER.md)

## 1. Setting and norms

We give the local response estimates needed for [the grouped transport argument](WILSON_SYM27_SMOOTH_TRANSPORT.md#5-higher-derivatives-and-the-finite-component-recursion). The output is a function of regular background links. Incoming error densities only have four controlled derivatives. In particular estimating a fifth derivative of an incoming interaction by its Taylor coefficients is not part of the argument.

Use the cover and the oriented cell-tree chart of that argument for **one** doubling of the spacing. Distances are in output coordinates except in the incoming norms. Write $b$ for the current coupling and $t=b^{-1/2}$. The regular reference is the classical action $b A_i$ with pin strength $\alpha b$ and the finite-order correction $D_i(\cdot;b)$ determined in [the recursion](WILSON_SYM27_FINITE_ORDER.md). Here the index $i$ is arbitrary. Actual input densities will include an additional small gauge-invariant translated term $\sum_y f_y$ based on the **input** lattice. We work on closed product-compact regular field sets. There is a fixed uniform margin for varying each output in a uniform ball and for evaluating $f$ on all its indicated arguments. The sets for the next application can be smaller. The grouping at the end of the proof explains how such margins can be used without exhausting the regular domain.

Use $N=N(f)$ of (1) of the transport proof with a small exponent $s$. In addition use
$$
 J=J(f)=N+\max_{1\le j\le2}\sup_{e_1,\ldots,e_j}
                 e^{S\,\mathrm{diam}(0,e_1,\ldots,e_j)}
                          \sup |D_{e_1}\cdots D_{e_j}f| ,              \tag{1}
$$
where $S$ is small and $s=S/1000$. The stronger weight uses the diameter including the base. In particular it controls separations **between** two slots of a single density. We will assume $J\le1$ and $b$ sufficiently large. Constants may depend on $S$, the finite order, radii and margins, but are uniform in volume and level. All claims about $J,N$ for derivatives mean the entrywise norms, with suprema taken before any sums. The choice of $S$ will depend on reference exponents and the uniform lower bound on the real pivot. It can be made before the grouping parameter of the transport proof is chosen.

Use the globally defined scaled reference potential
$$
   \Psi(V,Y)=\tfrac12 Y^t H(V)Y+R_t(V,Y)
$$
from [the real integral, §2](WILSON_SYM27_REAL_LAPLACE.md#2-a-real-extension-and-moments-independent-of-volume), including the finite-order action and the negative log Haar Jacobian. The constant at $Y=0$ is subtracted. The centered classical part has no first-order term in $Y$, identically in $V$. The extension uses a sufficiently small fixed smooth radial cutoff. We can interpolate the coefficient of $R_t$ in $[0,1]$. For the error interaction alone use a radial diffeomorphism $C:\mathbb R^3\to\{|X|<r\}$, identity up to $r/3$, all derivatives of positive order bounded and inverse differential at $C(x)$ of size at most $C_r e^{C_r |x|}$. Its derivative as a function of $x$ satisfies the same estimate with enlarged constants. For example integrate a positive smooth radial speed equal to 1 up to $r/3$ and eventually decreasing exponentially, scaling its tail to give the remaining integral $2r/3$. Use on each free link
$$
       U_h(V,Y)=\exp(C(tY_h))\,\widehat U_i(V)_h .                     \tag{2}
$$
Tree links stay fixed. All cutoffs agree with the intended action in a common smaller tube. The distinction between the cutoff of the reference and (2) only matters for the tails. We use invertibility in §4.

Let $\langle\cdot\rangle_\rho$ be expectation in $Y$ with potential $\Psi+\rho\sum_y f_y(U)$, $0\le\rho\le1$. In infinite space use the limits described below. Define a density at output base 0 by
$$
 \begin{split}
   K f(V)&=\sum_{\xi\in B_2}\int_0^1\langle f_\xi(U)\rangle_\rho\,d\rho,\\
   K^0 f(V)&=\sum_{\xi\in B_2}\langle f_\xi(U)\rangle_0,\qquad
   \mathcal P f(V)=\sum_{\xi\in B_2} f_\xi(\widehat U_i(V)).
 \end{split}                                                         \tag{3}
$$
The map $K$ is nonlinear. On a finite torus with the finite versions, the **sum** of the translates of $K f$ is exactly the change in the negative log integral by the fundamental theorem of calculus. We do not subtract the identity value yet. The maps are gauge invariant since changing $V$ by a gauge transformation rotates the free exponential coordinates by the adjoint actions at their cell roots, the transformations on tree links agree, and all cutoffs are radial.

Here are the needed estimates, where $N_{\le k}$ denotes the sum of the indicated components through $k$. In an expression with just $D^j$ the same weighted sums on the $j$ slots are meant.
$$
 \begin{aligned}
 N(K f)&\le C N+C b J^{5/4},\\
 J(K f)&\le C J^\gamma N^{1-\gamma}+C b J^{5/4}
                                  &&\text{for some fixed }\gamma<1,\\
 N(K f-K^0 f)&\le C b J^{5/4},\\
 N_{\le2}(K^0 f-\mathcal P f)&\le C t^2 N,\\
 \left|D^j K^0 f-\sum_{\xi\in B_2}
                   \langle D^j[f_\xi(U(V,Y))]\rangle_0\right|_s
                      &\le C t N  && (1\le j\le4).                    \tag{4}
 \end{aligned}
$$
Inside the last expectation the derivatives are at fixed $Y$. In the second line we may take $\gamma=9/10$. In (4), the norm $J(K f)$ includes the weak $N$ norm of the result as in (1). No uniform expansion in the total perturbation of the integral is used.

## 2. Real measures and two kinds of localization

### 2.1 Bounds on the potential

Initially let only a finite set of the $Y$ vectors vary, setting all others to zero. On the cover subtract the value at zero in any infinite action sum. Absolute integrability of the differences for a finite variation follows from the derivative row sums. Allow also a term $\sigma f_\xi(U)$ in the potential with $|\sigma|\le 1/J$, omitting it for $J=0$.

The reference has, uniformly for sufficiently small cutoff radii and large $b$, a lower Hessian bound $hI$ in $Y$ and an upper exponential absolute row bound on that Hessian at some fixed rate $\lambda>0$. Indeed the pivot has these bounds, and the perturbation has row sums $O(r_{\rm ref})+O_{r_{\rm ref}}(t^2)$ at a common smaller rate by the real extension. The $Y$-gradient at zero is $O(t)$ per slot. Derivatives in one or more external $V$ links have uniformly bounded fixed moments for fixed slots. Before taking moments they are sums of local terms bounded by constants times fixed powers of $Y$ entries, with exponential summability in the diameter including the external slots. Their $Y$ derivatives satisfy the same assertion at every fixed order used here. To verify this, differentiate the centered classical action with its zeroth and first orders subtracted identically in $V$. The factor $t^{-2}$ is paid by the two $tY$ factors in the integral remainder. For $R_t$ alone there is a third such factor and hence an extra $t$, also for every fixed external derivative and for the first $Y$ derivative. This uses the convergent regular words of the stationary and fixed-order constructions and the uniformly bounded derivatives of the cutoffs. The total action is differentiated at a specified slot or represented by centered densities with the base included. The stationary shifts, Hessian entries and Taylor arrays have the same locality after any fixed reductions of their exponents.

In the perturbation a $Y$ derivative has a factor $O_r(t)$ and one coordinate, whereas one external derivative propagates through the stationary shifts with exponential tails. For $j=1,2$ the strong bound (1) therefore gives, for the **sum** of the perturbing densities, a two-slot bound (any pair of $Y,V$ slots) of the form
$$
                  C J\, t^{\#Y}\exp(-1.95 S\,\mathrm{dist}(p,q)).
                                                                         \tag{5}
$$
Here $p,q$ are located in output units. For one local density the diameter includes its base divided by two. In fact the input slots are in fine units, and the distance between any two differs from twice the output distance by at most a constant plus twice the displacements charged to the stationary kernels. For summing over the anchor retain a small part of the diameter exponent. Terms differentiating a single interpolation twice have the stronger decay of that kernel between the external slots. This proves (5) with total constants depending on $S$. It also bounds the extra local tilt after multiplying its right side by $|\sigma|$. The one-slot versions use one fixed slot or include the anchor as appropriate. For up to four external derivatives, without the strong rate, the analogous **fixed-slot** bound on the sum is $C N$ using (1) of the transport proof. With at least one derivative specified, summing the remaining unspecified fine slots and the base of an input density is allowed. For example before pullback, at a fixed absolute first slot, the base runs over all positions of that slot relative to the base, once each. Pullback of the first slot uses a bounded column sum and the others use row sums. A fixed local density has the stronger summation with the anchor kept.

Consequently the perturbed Hessian is still bounded below, say by $hI/2$, and its nonreference row contribution at rate $1.9S$ is $O_{S,r}(t^2)$. The proof of [the moment bound (5)](WILSON_SYM27_REAL_LAPLACE.md#2-a-real-extension-and-moments-independent-of-volume) applies without change, using the pivot inverse. In particular each $Y$ vector has a uniform exponential square moment. This justifies the moment assertions above. Centered integrals, controls on these derivatives and convergence of normalized expectations are what is needed. There is no infinite-volume normalizing constant.

### 2.2 Mixing estimate

For either measure and a log-Lipschitz weight $w_p>0$ on the varying vectors with $|\log w_p-\log w_q|\le \nu\,\mathrm{dist}(p,q)$, we use
$$
       |\operatorname{Cov}(F,G)|
         \le C\|w^{-1}\partial_Y F\|_2\,\|w\partial_Y G\|_2.           \tag{6}
$$
For the reference take $\nu\le\nu_0$ with $\nu_0>0$ fixed independently of $S$. For the perturbed measure, including the extra tilt, take $\nu\le1.85S$. To see this, the symmetrized weighted Hessian differs by at most the maximum absolute row sum with multiplier $\cosh(\nu\,\mathrm{dist})-1$. Choose $\nu_0$ small using the uniform reference bound, $S\ll\nu_0$ and $t$ small using (5). The resulting Hessian stays above $hI/4$. For the centered Poisson equation of the gradient diffusion, differentiating and pairing with $w_p^2\partial_p u$ gives (6), as in [the weighted inverse argument](WILSON_SCORE_WARD.md#5-weighted-inverse-for-a-signed-matrix). On Euclidean space one may first use the positive resolvent with parameter $\epsilon>0$. The integrated Hessian-of-$u$ square justifies the differentiation by approximation, or by first integrating with compact cutoffs and taking the radius to infinity. In finite dimension the potential has globally bounded Hessian, at most linear gradient growth and Gaussian tails. The unweighted estimate follows by the same differentiated identity for the diffusion semigroup, giving contraction of the gradient by $e^{-h t'/2}$ at time $t'$. Integration in time gives the Poincaré inequality and permits $\epsilon\downarrow0$. All these arguments apply to polynomial growth tests and to the exponential-linear factors used below by truncation.

We recall a useful finite-cumulant consequence of (6). Use a bounded number of observables with all fixed moments needed below. If the observables split into two nonempty families whose product moments factor up to error $\epsilon$ for every subfamily meeting both sides, the joint cumulant is $O(\epsilon)$ with a constant depending on the order and moment bounds. This follows by replacing each mixed moment by its factored value in the finite moment-partition formula. The resulting cumulant vanishes by independence. Individual sizes can first be divided out. Product gradients are estimated by Hölder in (6). Thus observables localized with their first $Y$ derivatives in fixed balls separated by $R$ have this property with exponential decay in $R$, also for finite unions, with polynomial volume factors allowed. Exponentially localized polynomial observables can be truncated to smaller balls at exponential cost in the needed moments. Equivalently one can sum (6) with the gradient estimates at each slot. A finite collection of marked sites of diameter $R$ can be split at distance at least $R/k$ for $k$ sites, by cutting a longest edge in a minimum spanning tree. If an observable itself has far-apart specified slots, its diameter bound can be used directly. Whenever this argument uses a rate divided by a fixed order it will either concern only the reference with large exponent or a bound without a prescribed output weight.

### 2.3 Infinite-volume interpretation

For a fixed regular $V$ the laws on increasing finite subsets converge locally. Here is a comparison that also handles changes of period. Enlarge a set of active variables by including a second set. At one end of an interpolation use the full potential, at the other the sum of its two restrictions with the complementary variables at zero. Both have the same lower Hessian and localization estimates, and so do their convex combinations. The change in a gradient entry on either set has $L^p$ norm at most $C_p e^{-c d}$, where $d$ is its distance from the other set. Integrate the mixed Hessian against the complementary coordinates on the segment from zero and use the moments. Apply (6) to the derivative of a local expectation in the interpolation parameter. This compares a local test a distance $R$ from the cut with error $O(e^{-c' R})$ by choosing a smaller weight exponent. One may take the first set to be a ball around the test. Product-compact continuity and the uniform moments extend convergence to the quasi-local functions used here, first truncating to large balls. Dependence of $f_\xi(U)$ on $Y$ has an explicit exponential truncation bound from (1) by integrating changes of those coordinates, even though the whole background can have nontrivial holonomy.

Differentiating an expectation through four external slots gives a finite sum of joint cumulants, with the distinguished observable differentiated in some slots and nonempty groups of the other slots placed on minus the potential. This follows by repeated differentiation of a normalized integral. The differentiated scores in these formulas are local in the sense of §2.1, with uniformly summable tails in their *indices* for fixed external slots. For the input fourth derivatives mere continuity in the product topology suffices for convergence of each fixed-slot moment. In the product-compact setting it is uniform, since $U$ always lies in the prescribed compact sets. For example truncate sums of derivative indices, then approximate the remaining finite list of continuous functions uniformly by functions of finitely many links, and finally truncate the $Y$ vectors in those links by the moment bound. These comparisons are uniform on the allowed backgrounds. The finite-dimensional derivative formulas thus pass to the limit as $C^4$ formulas on finite external variations. Continuity with respect to the background follows by the same argument and the local comparison of the potentials in the cutoff ball. For the latter one can fix the ball first, where all changing gradients have bounded moments and continuous dependence on the background by the same summation. Estimates on sums of the external derivatives below give the asserted chain rules.

For a periodic background one may also compare the limit with the torus expectation using the periodized densities defined by evaluation on the lifted periodic field. Use a ball of radius less than one eighth the shortest period in output units. After the cut comparison, repeat the ball variables periodically in one evaluation and keep the other copies at zero in the cover evaluation. All changes in first derivatives on the ball due to the other copies are exponentially small by the mixed Hessian sums. More explicitly, in a derivative of the periodic sum one can unfold the differentiated slot to one representative and sum all translates of the densities on the cover. Terms with another argument in a different copy pay the distance to that copy. The same argument applies to changing the local observable, with its base fixed. Thus the error on a local value in (3) is $O(e^{-c m})$ for shortest period $m$. Uniform positivity for the periodized pivot follows from the tree estimate or from the cover by testing large cutoff repetitions. No claim of exponential agreement of arbitrary highest derivatives is needed.


## 3. Response at the reference law

For this section only, use $\rho=\sigma=0$. Direct differentiation at fixed $Y$ through four orders costs at most $C N$ in the weak norm, by the local stationary derivatives and the two-to-one change in distances. In all the other terms of the differentiated expectation there is at least one score observable and the distinguished $f_\xi$ receives at most three derivatives. In these cumulants we may subtract from that factor its value at $Y=0$. The result, including its $Y$ gradient, has fixed moments $O(t N)$ by one further derivative of $f$ and the bound on (2). More precisely the absolute moment estimates have exponential summability in the maximum distance of its specified external and varying slots from the anchor, at any rate up to $1.9s$ in output units. For the value difference use the first $Y$ derivative on the path from zero, multiplied by $Y$. Differentiating a stationary pullback factor costs only the fixed reference exponents. Freezing the arguments $Y$ outside radius $R$ in this observable thus gives an $L^p$ error at most $C_p t N e^{-1.9sR}$ on a smaller fixed exponent if needed.

We detail the weight in this use of cumulants. Let the largest output slot radius be $R$. If a slot on the distinguished factor is beyond $3R/4$, use its absolute bound. Otherwise truncate that factor in $Y$ at $3R/4$. Truncation uses only the preceding moment bound. The reference scores for the other groups of slots have exponential decay in the diameter of their own slots and exponential gradient localization, at rates fixed independently of $s$. If one such diameter exceeds $R/100$, use this decay. Otherwise the farthest slot lies on a score outside the truncation ball. The interval $[3R/4,R]$ contains an empty radial interval of width at least $R/20$ between the ball and the farthest slot, counting all at most four external slots including the farthest. Split the scores across this interval. The products with the truncated distinguished factor still have the $O(tN)$ bound for their values and gradients in fixed moments. Apply §2.2, using a smaller part of the gap for gradient tails. By taking $S$ small compared with the reference rates, all errors are at most $C t N e^{-1.3sR}$, allowing a fixed enlargement for small $R$. Summing over the polynomial number of tuples now gives the last estimate of (4). In particular $N(K^0 f)\le C N$.

For the sharper two-derivative comparison expand the distinguished observable, at fixed $V$, in the scalar $t$ in (2), holding the law fixed while expanding the observable:
$$
    f_\xi(U)=f_\xi(\widehat U)+t\sum_h L_{\xi h}(V)Y_h+E_\xi(V,Y).
                                                                        \tag{7}
$$
The vector rows $L_{\xi h}$ have bounded weighted sums including $h$ and up to two external derivatives, with bound $C N$. The remainder for those derivatives has moment bound $C_p t^2 N$ with the same localization as above, by Taylor's formula through the linear term. Its first $Y$ derivative also has this bound. Indeed differentiate the left side once in $Y$, factor out $t$ and subtract the value of the remaining differential at $t=0$. One further derivative suffices. Thus four derivatives of the input suffice, including in the mixed terms with two external slots. The preceding cumulant argument bounds the expectation of the remainder and its first two derivatives by $C t^2 N$ in the weak norm.

For the linear term use the exact real integration by parts identity
$$
             \langle Y_h\rangle_0
                =-\sum_k (H^{-1})_{hk}
                            \langle\partial_k R_t\rangle_0 .            \tag{8}
$$
The inverse and its derivatives have uniform exponential sums at some fixed rate. This follows by exponential conjugation and differentiation of the inverse. The last expectation, with up to two external derivatives, has exponential anchored sums of size $O(t)$ by §2 and the same cumulant argument, now with only reference factors. These estimates pass from finite subsets to the cover by §2.3. Equation (7) therefore gives $O(t^2 N)$ for the averaged linear term as well. This proves the fourth estimate in (4). It is important to differentiate the mean in (8) or otherwise account for differentiation of the law.

## 4. A one-derivative smoothing estimate

Here and below the observable can be an individual $f_\xi$ in (3). At fixed external slots, all derivatives of its expectation up through order four have absolute bound $C N$, even when tilted by $\rho$. This follows directly from the normalized derivatives, §2.1 and Hölder. We need a Lipschitz bound on the fourth derivative in one more external coordinate. It is enough to prove
$$
       \operatorname{Lip}_{e} D^4_{\boldsymbol l}
                          \langle f_\xi(U)\rangle_\rho\le C t^{-1} N.  \tag{9}
$$
The right side need not have any spatial weight. We use variations in a left-invariant orthonormal frame. The estimate holds also for coordinate combinations in fixed bounded frames with bounded derivatives.

In a derivative formula through four external slots the only factors that cannot be directly differentiated once more are fourth derivatives of $f_y$ itself. If such a term occurs all four slots have gone to this single factor. It is either on the distinguished observable or in a single differentiated score, the latter paired with the undifferentiated distinguished observable. Expand it in ordered fine derivatives. Each has four fixed pullback rows as coefficients, with the absolute sums bounded as in §2.1. Changes of these coefficients, the other factors, and the law under the extra external variation are bounded by $C N$ at fixed slots by the same estimates. It remains to vary the argument of $D^4 f_y$.

For a variation of external link $e$ the variation of a free link in (2) is realized exactly by a vector field $Z_h$ on its $Y_h$ coordinates. The link exponential has uniformly invertible differential on the chosen small ball, and the compression is a diffeomorphism. Thus
$$
 |Z_h|+|\partial_{Y_h}Z_h|
          \le C t^{-1} e^{-c\,\mathrm{dist}(e,\pi h)}
                                       e^{C t|Y_h|}.                  \tag{10}
$$
Here $\pi h$ is the output cell and the constants may depend on $r$. This follows by applying the inverse differential to the stationary variation, using the inverse-differential bound and its derivative. Tree links have zero variation. Integrate the variation of the argument by parts against the real measure. With $B$ the remaining factors and $\Psi_\rho$ the full potential, the terms in absolute value are bounded by expectations of the absolute fourth derivative times
$$
       \sum_h\left\{(|\operatorname{div}_{Y_h} Z_h|
                 + |Z_h|\,|\partial_{Y_h}\Psi_\rho|)|B|
                         + |Z_h|\,|\partial_{Y_h}B|\right\}.           \tag{11}
$$
All pullback rows remain summable and their first $Y$ derivatives have the same bounds. The score $\partial_{Y_h}\Psi_\rho$ has bounded moments by the Hessian and moments in §2.1. Summation in (10)–(11) gives $C t^{-1}N$, also when summing over $y$ in a score, because the four fixed pullback rows locate that sum. Centering an action on a finite set by subtracting its value at $Y=0$ adds deterministic score constants, which can be discarded in every mixed cumulant before this argument.

Here are details for continuity rather than classical fifth derivatives. Work on a small external one-parameter arc in a finite set of active variables. In just the arguments of $D^4 f_y$ hold the free links outside this set at their values at the start of the arc. They differ from the true ones by at most $C$ times the length of the arc, so that on short arcs the hybrid argument stays in the margin of the domain. At an active link make the change of variable (2) to the physical link. The transformed density is supported on a moving ball and vanishes at its boundary with all powers due to the Gaussian tails and the exponential inverse bounds. Differentiation now falls on this density and the other factors while the fourth derivative is merely a bounded continuous function of the physical variables. The transport formula is exactly the integrated version of (11), as follows also by truncating the $Y$ variables smoothly and then letting the truncation increase. This proves the Lipschitz bound for the hybrid term. For each fixed arc and each fixed set of the derivative indices, the change from the hybrid term at the end of the arc to the true term tends to zero as the active sets exhaust the cover, by product continuity. The tails of the indices are uniformly summable at the four fixed external slots. Thus we may pass to the limit first at fixed arc length. This establishes (9), without needing a bound on a fifth derivative of $f$ or a volume factor from changing every free link simultaneously. In applying this argument to differences of the terms, the changes of measure and of factors other than the fourth derivative can equivalently be taken first with that derivative held fixed.

## 5. Recovering the stronger spatial bound

Let $q=1.8S$. For $A_\rho(V)=\langle f_\xi(U)\rangle_\rho$ the one-slot estimate is
$$
                   |D_e A_\rho|\le C J e^{-q |e|}.                    \tag{12}
$$
The direct term has this bound by the strong norm. For the other term use (6) on the distinguished factor and the differentiated potential. Their $Y$ gradients have moments exponentially localized about the anchor and the specified external slot, respectively, by (5) and the reference bounds. The offsets $\xi\in B_2$ move the assigned base by at most a constant.

We need two-slot decay also in the separation of the external slots. For a finite active set take the negative log integral with the additional tilt $\sigma f_\xi$, keeping that local term uncentered. Its derivative with respect to $\sigma$ at zero is $A_\rho$. The second derivative of the log integral in $e,l$ is bounded by $C e^{-q\,\mathrm{dist}(e,l)}$ for all $|\sigma|\le 1/J$. Indeed it is a two-slot potential expectation minus a covariance of one-slot scores, estimated by (5)–(6). This also applies with deterministic subtractions at zero in the potential. Its third $\sigma$ derivative has fixed-slot bound $C J^3$ by the normalized moment formulas. Each $\sigma$ derivative inserts one local $f_\xi$ or its derivative, and any other term is uniformly bounded. Use a central difference for the first $\sigma$ derivative with increment $J^{-1}e^{-q\,\mathrm{dist}(e,l)/3}$. The Taylor remainder is bounded by the third-derivative bound times the squared increment. This proves decay $C J e^{-2q\,\mathrm{dist}(e,l)/3}$ for $D_eD_l A_\rho$ in the limit.

For distance of either slot to the anchor apply the same central difference to (12) in the other slot, using the unweighted fourth-derivative bound $C N$ and increment $c e^{-q |e|/3}$ for a sufficiently small fixed $c$ within the output margin. This gives
$$
              |D_eD_l A_\rho|
                     \le C J e^{-(2q/3)\,\mathrm{diam}(0,e,l)}.        \tag{13}
$$
If the slots coincide, exchanging ordered derivatives may add a first derivative in the bracket direction, which has (12). Interpolate (12)–(13) with the unweighted $C N$ bound. Since $(9/10)(2q/3)>S$, the strong components on the output cost at most $C J^{9/10} N^{1/10}$. All increments at exterior links are at fixed $b$. The argument for $\sigma$ permits large increments when the input density is small since the size of the corresponding *local* perturbation and its derivatives remain bounded.

We record a coarser consequence in higher orders:
$$
        |D^j_{\boldsymbol e} A_\rho|
             \le C t^{-1} J e^{-(q/4)\max |e_l|}
                \qquad(1\le j\le4).                                   \tag{14}
$$
Move a farthest slot next to the observable, commuting derivatives at the same link if required. For order $j$ differentiate (12) another $j-1$ times with increments $c e^{-q \max |e_l|/4}$, using (9) and the fixed-slot bounds. More precisely, in coordinates given by successive group multiplications, interpolate the scalar function $D_e A_\rho$ on a fixed finite product stencil of mesh $h'$. Its mixed derivative of order $j-1$ at zero is bounded by $C(h')^{1-j}$ times the local supremum and $C t^{-1} N (h')^{5-j}$ for the remainder. This follows by using a stencil exact on polynomials through total degree three and Taylor's formula with a Lipschitz third derivative. Ordered products supply the desired ordered derivatives at zero. Lower commutator terms satisfy the same bound by induction. This proves (14).


## 6. The nonlinear part

For every fixed tuple of at most three external slots we claim
$$
            |D^j_{\boldsymbol e}(A_\rho-A_0)|\le C N^2.                \tag{15}
$$
Differentiate in $\rho$ first. The result is a sum of covariances with $f_y(U)$. After the external differentiations any term in which the summed insertion receives at least one specified slot has a summable bound $C N^2$ by the absolute coefficient sums and Hölder. For the remaining terms the summed insertion is undifferentiated. They are joint cumulants with the other factors localized at the distinguished anchor and at the fixed derivative slots. Each of those factors, including the scores for the perturbed law, has a gradient in $Y$ with summable exponential tails about one of those points in fixed moments. Indeed at most three derivatives have been taken, so one more derivative is available. In a score with a specified slot, choose that slot as the anchor, summing over the input bases. The weak radius bound implies decay in distance from that slot at a possibly smaller positive exponent by the triangle inequality. No prescribed output exponent is needed here.

Use the split in §2.2 isolating $f_y$. Explicitly the mixed moment error for any subproduct of the other factors is its covariance with $f_y$. By (6) this is bounded by $C N^2 e^{-c\,\mathrm{dist}(\pi y,D)}$ when the distinguished factor is included, and $C N e^{-c\,\mathrm{dist}(\pi y,D)}$ otherwise, where $D$ consists of the anchor and at most three fixed slots. In the latter case the distinguished factor in the remaining product supplies the other $N$. The unperturbed product with the insertion independent has zero joint cumulant. Sum over $y$ and integrate in $\rho$ to get (15), uniformly in the fixed slots and the volume. This argument is also valid on the finite subsets, since subtracting the value at $Y=0$ does not affect the mixed cumulant.

For a fourth derivative take a first difference of a third derivative in (15), using its Lipschitz derivative bound $C t^{-1} N$ from (9). An increment of size $c\sqrt{t N}$ gives a bound $C t^{-1/2}N^{3/2}$. Combining it and (15) with (14) by a geometric mean gives for $1\le j\le4$
$$
        |D^j_{\boldsymbol e}(A_\rho-A_0)|
                \le C t^{-3/4} J^{5/4}e^{-(q/8)\max |e_l|}.           \tag{16}
$$
For $j=0$ use (15). Since $s<q/8$, summation, integration and the finite cell sum give the nonlinear bound in (4) with room in the power of $b$. Equations (12)–(13) and the reference estimates now give the first two lines of (4) as well.

## 7. Consecutive steps

Fix a group of $a$ steps, $L=2^a$, as in [the transport proof](WILSON_SYM27_SMOOTH_TRANSPORT.md). At the entrance take input densities defined on a regular domain slightly larger than $\mathcal R(d)$. At the exit allow $\mathcal R(C_*d)$ and a little more. Read the interpolations backwards. By the strict margins of (7) there, all compositions with displacements bounded by $r$ have bottom chord strictly inside $d/C_0$, and all intermediate chords are inside the stationary domains. These statements are uniform in the fields. For the finitely many phases allow an additional arbitrary change of all output links at each phase by at most a fixed sufficiently small $\zeta>0$ before interpolating to the next finer phase. This is possible by the uniform derivative row bounds on the intervening maps. For precision one can start with slightly larger closed terminal sets, include all such backwards choices, and use the resulting compact image sets with an extra $\zeta$ neighborhood at each successive finer stage. Use $\zeta/2$ for actual differentiation and retain the other half for margins. The sets may be closed under gauges since the displacement balls are rotation invariant. Include also the images from a sufficiently small full regular domain at each phase, starting a partial composition there. These images satisfy the same strict conditions by the fixed number of steps. The construction gives exactly the neighboring domains needed at each invocation of (4), with a common small regular domain for comparisons with holes. The group exit bounds are again available on a larger domain than the next group needs. No step-by-step invariance of $\mathcal R(d)$ is presumed.

For each phase let $K_i^0$ be its linear averaging map, and $\mathcal P_i$ its deterministic pullback. The composition of the $K_i^0$ differs from the composition of $\mathcal P_i$ by $O_L(b^{-1}N(f))$ in the first two derivatives, when all parameters in the group are comparable to $b$. Indeed telescope with the deterministic operators on the input side of the difference, using the fourth line of (4). The following linear averages are bounded in the norm through two derivatives, without a small error factor, by the normalized derivative formulas with the reference scores. To see the latter bound, the direct term uses at most two slots and each nondirect term uses at most one distinguished derivative, so the proof of §3 uses at most two derivatives of the tested density. Deterministic pullbacks on the input side are bounded through four derivatives. All compositions preserve constants as constants with the cell multiplicity.

Similarly the derivatives in orders 1 to 4 of the composed linear average equal the averages of the **direct** fixed-displacement derivatives through the group, with error at most $C_L b^{-1/2}N(f)$ in the slot sums. Use the last line of (4) at each stage. In the direct term expand the chain rule and substitute the lower-level derivative formulas at the evaluated intermediate fields. An error at an earlier phase is then multiplied only by bounded direct derivative rows in the later phases. The terms without any error are the chain rule for the whole tree of displacements, with the conditional averaging laws at the corresponding backgrounds. The base offsets enumerate the $L^4$ input bases once each. These estimates do not differentiate any derivative-error bound again.

Finally let a fresh source of norm $J$ at most $C b^{-P}$ be added on every step and subtract the value at identity on each step. On a group, by writing $K=K^0+(K-K^0)$ and propagating the differences linearly through the remaining phases, the errors in (13) and (14) of the transport proof are therefore valid with
$$
        C_L\big(b\,J_{\max}^{5/4}+b^{-P}\big)
                    \quad\text{in place of}\quad
        C_L\big(b^C N(f)^2+b^{-P}\big),                              \tag{17}
$$
where $J_{\max}$ is the maximum of the input $J$ over the phases. Centering is a bounded linear operation on these norms and does not affect derivatives of the linear images. The nonlinearity is evaluated on the actual centered inputs. For values, (4) of the transport proof at the output uses the first derivative on the enlarged domain.

For clarity, here is the simultaneous smallness induction. Take $P\ge24$ and all $b_i$ comparable to $B$ for at most $c_0 B$ steps. Provisionally suppose $J\le A B^{1-P}$ on all inputs so far, with $A$ fixed. Then $b J^{5/4}\le B^{-P}$ once $B$ is sufficiently large depending on $A$, since $1+5(1-P)/4<-P$. The grouped recurrence (15) of the transport proof and its summation now give $N\le C_1 B^{1-P}$ at all completed group boundaries with $C_1$ independent of $A$. Use the first line of (4) on the bounded number of remaining phases to obtain $N\le C_2 B^{1-P}$ also just after the last step considered. The second line of (4) and centering, including the source, bound the next $J$ by
$$
                C_3 A^{9/10} C_2^{1/10} B^{1-P}+ C_4 B^{-P}.
$$
Fix $A$ large enough, then $B$ large. This closes the induction from zero. Constants need only be uniform at a fixed order, and no power loss from (9) is applied to the leading linear transport.

The result concerns the smooth regular map. To apply it to the original integral we still need to identify the fresh source with a small *density* and compare the regular integrals with the integrals on configurations with marked regions. These two issues cannot be decided by differentiating formal coefficients alone.
