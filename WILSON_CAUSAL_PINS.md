# A Gaussian lower rate for the interacting conditional information test

25 December 2026 AST · Proof for review · [One-step exchange](WILSON_PIN_TRANSMISSION.md) · [Gaussian mass](WILSON_SPATIAL_POLE.md) · [Information test](WILSON_PIN_INFORMATION.md)

## 1. Statement

Take the ordinary four-dimensional $SU(2)$ Wilson measure of coefficient $b$ on the stationary cylinder with even spatial periods sufficiently large for the fixed stencils. Use the [79-path time-plane observation](WILSON_SPATIAL_POLE.md#1-rule-and-result) with fixed spatial and temporal strengths $s b,t b$, $s,t>0$. Here is the *interacting* assertion. Let $M$ denote the Gaussian answer
$$
  2\cosh M-2=\min\{12,s,s(1/4+4/t),s(1/8+8/t),s(1/16+12/t)\}.
$$
Use the [two-ended definitions](WILSON_PIN_INFORMATION.md#1-one-averaged-test-per-change-of-scale) with a tick of two fine times. Thus $A,B_n$ are the fine windows at opposite ends including their end observations and $C_n$ is the intervening word of $n$ observed slices. Denote by $T_n$ the variation from product of the two end laws **at that word**, before averaging. Write $V_{\rm sp}$ for the number of spatial coarse sites.

For each fixed $1\le p<\infty$, at sufficiently large $b$ there are constants independent of the spatial periods, $n$ and the end widths such that
$$
          \|T_n\|_{L^p(C_n)}
              \le C_p V_{\rm sp}\, b^{C_p}
                   \exp\left[-\left(M-C_p\frac{\log\log b}{\log b}\right)n\right].
                                                                      \tag{1}
$$
For any fixed loss $\epsilon>0$ one can instead use exponent $M-\epsilon$ with prefactor $C_{p,\epsilon} V_{\rm sp}$ uniformly for $b\ge b_{p,\epsilon}$. In particular the actual two-ended information rate and the original transfer gap satisfy
$$
 \boxed{\displaystyle
      a_0\ge M-C\frac{\log\log b}{\log b},\qquad
      2\gamma\ge\min\left\{M-C\frac{\log\log b}{\log b},\,g_1\right\}.} \tag{2}
$$
Here $g_1$ is the exponent of correlations of the **observations** per coarse tick. At $(s,t)=(12,16/3)$ the lower bound for the conditional rate tends to $\operatorname{arcosh}7=2.6339157938\ldots$. These are one-sided inequalities. In particular we have neither a lower bound of this size on $g_1$ nor a quantified onset at a specified moderate $b$.

Two points matter for the rate. Use a causal triangular inverse to make the time diameter of a residual of order $e^{-M K}$ only $K+O(1)$. Also keep the full product probability for active factors on good stencils. The overlapping *bad* stencils can afford a much larger loss. Finally a positive step outside each end of an inner word squares the variation estimate for relative entropy. All bad-set estimates are averaged over the true record.

## 2. Preparations

We use [§§2–4 of the one-step proof](WILSON_PIN_TRANSMISSION.md#2-exponential-moments-for-scattered-local-variables). Here are the needed inputs. Work first on a finite open interval with its two stationary endpoint weights and sufficient extra space for all readings. Given the observed word take two independent posterior samples. In each $2^4$ cell choose the 15 edges of a fixed tree and use internal gauge to make them identity. Retain the red links. Each change uses only site rotations inside a cell and the tree coordinates have independent Haar rotations. For a red link use reference $R_i=1$ inside its cell and $R_i=V_f$ on a crossing to the next anchor. Use any fixed reference outside the region covered by observations. In the product of the two principal charts write
$$
         U_i^\pm=\exp((z_i\pm x_i)/\sqrt{2b})R_i .
$$
Take $I$ to be the red links in a full sequence of cell layers inside the word after removing a fixed margin at both ends. All their required observation stencils are present. For any finite lists of distinct red positions $J\subset I$ and interior coarse plaquettes $P$, putting $h_f=\sqrt b\,|1-V_f|$ for coarse face holonomy,
$$
 \mathbb E \exp\left[c\left(\sum_{i\in J}(|x_i|^2+|z_i|^2)
                          +\sum_{f\in P}h_f^2\right)\right]
                    \le e^{C(|J|+|P|)} .                            \tag{3}
$$
This uses the ordinary Wilson scattered-plaquette estimate in the original even boxes, the independent radial pin errors and the fact that a posterior sample with its record has the true joint law. Every path here is a bounded square deformation of the straight link, including paths with a parallel step. Thus a red discrepancy is bounded by a finite sum of fine face chords and pin mismatches with bounded overlap. The same is true of each coarse face chord. Cauchy–Schwarz combines the two samples. This proves applicability of (3) to this rule with constants depending on $s,t$.

Use the following matrix on $I$, depending solely on the observed word,
$$
      H=\sum_\ell a_\ell D_\ell^* D_\ell+\sum_{i\ {\rm exceptional}}{\rm pr}_i ,
             \qquad c I_{\rm id}\le H\le C I_{\rm id}.               \tag{4}
$$
Include each fine face and each observed pin whose red support lies in $I$, with $a_\ell=1,s,t$ as appropriate. $D_\ell$ is the unscaled differential at $R$ of the face transport or of the unnormalized path mean. A position is exceptional near the edge or when a necessary coarse plaquette chord exceeds a fixed sufficiently small constant. The bound follows from the differentiated local tree estimate at flatness and the frame comparison on each fixed stencil, as in the linked proof. Projections cover all other positions. This works for **every** word. The matrix has fixed spatial range and is block tridiagonal in coarse time. Indeed a fine square uses at most two adjacent cell layers, a spatial pin a single layer and a time pin only its own slab including the next spatial plane. Setting tree links to identity creates no additional variable dependencies.

For an interior price $W_\ell$ including $a_\ell$ put
$$
 \Delta_\ell=b\left[W_\ell(U^+)+W_\ell(U^-)
                -2 W_\ell(\exp(z/\sqrt{2b})R)\right].
$$
On stencils with $|x|,|z|,h\le L$ and sufficiently small $L/\sqrt b$, $L\ge1$,
$$
        |\Delta_\ell-a_\ell |D_\ell x|^2/2|\le C L^3/\sqrt b .          \tag{5}
$$
The paired Taylor expansion cancels first derivatives, the price Hessian at alignment is the row square and the local frame reduces the changes from alignment to $O(L/\sqrt b)$. The Haar logarithms on the pair sum to $O(L^2/b)$ per position after discarding the chart constants. At bad stencils keep the original exact measurable prices.

## 3. A causal inverse with uniform stability

Index blocks of (4) by time $j$. For the principal restriction to all layers starting at $j$, put
$$
  G^{(j)}=H_{[j,\infty)}^{-1},\qquad
  D_j=(G^{(j)}_{jj})^{-1},\qquad
  (L x)_j=D_j^{1/2}x_j+D_j^{-1/2} H_{j,j-1} x_{j-1}.
$$
In a finite experiment the interval ends at the last layer of $I$ and missing terms are zero. The letter $D_j$ here denotes a positive diagonal **block** in the elimination, distinct from the price rows $D_\ell$ above. Completing squares from the right gives
$$
 \begin{split}
 D_j&=H_{jj}-H_{j,j+1}D_{j+1}^{-1} H_{j+1,j},\\
 H&=L^*L,\qquad S=L^{-1},\\
 S_{ij}&=\mathbf1_{i\ge j}\ G^{(j)}_{ij}D_j^{1/2}.
 \end{split}                                                        \tag{6}
$$
For the last identity restrict the factorization to the future of $j$ and take its first inverse column. These claims hold on the infinite grids as well by exhaustion with finite intervals and boxes. Indeed every restriction has the bounds (4), and polynomials approximate each inverse uniformly on that spectral interval.

All row and column sums of norms of $L,S$ with a fixed small exponential distance weight are bounded by a constant independent of the word, time length and periods. The inverse of any restriction has this estimate by the geometric series, since a degree $m$ polynomial has range $O(m)$ and lattice ball growth is polynomial. The diagonal blocks $G^{(j)}_{jj}$ have this bound and common spectral bounds. To take powers $\pm1/2$ or inverse, conjugate by the diagonal weights $\exp(\rho\min(d(\cdot,y),R))$ for any center $y$. The perturbation of the conjugated matrix is $O(\rho)$ in operator norm by row and column sums. A fixed contour about the positive interval thus has bounded resolvent also for the conjugated operator. The contour integral gives exponential entry bounds by taking $R$ large, and summation at a smaller exponent gives the assertion. This proves both row and column estimates for the assembled blocks of (6).

We use two further consequences.

* A matrix entry of $S$ is local up to $Ce^{-cR}$ if its endpoints are at least $R$ inside a region of agreement of the matrices $H$. An operator error $\delta$ in the entries throughout that region adds $C\delta$ for fixed-range matrices with bounded overlap. More precisely, one may restrict to a common box containing the endpoints with a margin, apply the resolvent identity and the exponential bounds on each side of the box boundary, then compare the two restricted matrices by the same identity. For $G^{(j)}_{jj}$ apply this first on the time half-box, leaving its common left boundary in place. Its powers use the contour argument just given, with a smaller interior box to bound the intervening sums. Products in (6) have the same property. At every stage boundary errors can be summed using the exponential weights even for an infinite boundary. One may first align local coordinates by orthogonal changes at red links.
* For the full, flat aligned matrix on the infinite lattice,
$$
              \sup_{\boldsymbol x,\boldsymbol y}
              \|S^0_{(j+h,\boldsymbol x),(j,\boldsymbol y)}\|
                         \le C e^{-M h}\qquad(h\ge0).                \tag{7}
$$
  To see this, the full inverse $(H^0)^{-1}$ is the covariance in the Gaussian proof. At each real spatial momentum the propagating chain there has nonconstant norm at most $e^{-M}$. Red links are linear readings on a bounded number of adjacent time layers and independent interval innovations. Thus their covariance at time separation $h$ is bounded in operator norm by $C e^{-M h}$. A possible fixed shift in $h$ costs a constant. The variance factors are uniformly bounded by (4), even if a spatial gauge formula used to describe the readings is poorly conditioned near zero momentum. This gives the full bound by Fourier transformation. For a half-line inverse applied to a source in its first layer $j$, extend the solution by zero to the past. Applying the full matrix adds only a source at $j-1$ of bounded operator norm by (4). Use the full estimate on both sources and multiply by $D_j^{1/2}$ in (6). This proves (7), in fact in spatial operator norm.

For finite periodic spatial directions these local comparisons can be made on their universal cover. Lift coefficients, including the exceptions, periodically. The tree argument proves (4) also on the lift. Every inverse, product and analytic matrix function just used periodizes to its finite version. This follows first for finite products by summing translates and then for inverses by multiplication with the periodized inverse. Positive square roots follow by the same resolvent argument. The exponential entry bounds guarantee absolute summability. This procedure avoids a global flat gauge requirement on a small torus.

## 4. Truncation and the locally improved error

Fix a large integer $K$. On the spatial lift retain in $S$ only time lags $0,\ldots,K$ and spatial distances at most $A K$, then periodize. Write $S_K$ for the result and set
$$
      x_I=S_K u_I,\qquad x_{I^c}=u_{I^c},\qquad
      J=S_K^* H S_K-I_{\rm id}.
$$
Use $A$ a sufficiently large fixed constant. Even on arbitrary records $S_K-S$ is $O(e^{-c'K})$ in the maximum of exponential row and column sum norms at a reduced weight. This norm is submultiplicative. Thus $S_K$ is invertible and $S_K^{-1}$ is uniformly bounded in that norm by the Neumann series about $L$. The change has a word-only Jacobian. In particular (3) holds also for $u$ on $I$. Indeed a deterministic summable envelope gives
$\sum_{i\in J'}|u_i|^2\le C\sum_j w_j|x_j|^2$
with weights in $[0,1]$ of sum at most $C|J'|$. Jensen's inequality with independent Bernoulli selections of these means and (3) prove the assertion as in [the one-step proof, §5](WILSON_PIN_TRANSMISSION.md#5-one-linear-change-on-the-difference).

The matrix $J$ has time bandwidth at most $K+1$ and spatial range at most $2AK+C$. At any row $i$ whose sufficiently large $A'K$ neighborhood is in the pinned interior and has $h_f\le L_0=K^4$ on all its coarse faces, we have
$$
      \sum_j \|J_{ij}\|
          \le C K^{C_1}\big(e^{-M K}+ b^{-1/2}\big),                 \tag{8}
$$
provided $K^{C_2}/\sqrt b$ is sufficiently small for a fixed $C_2$. The constants are independent of $K$. Here and below $A'$ may be increased by a fixed amount after choosing $A$.

For details, work in the lifted neighborhood. Choose coordinate paths on the coarse grid to align the record. Each link differs from identity by at most $C A' K L_0/\sqrt b$ in this frame, by commuting a unit step through the later parts of a coordinate path. Extend the frame to red variables by constant rotation on each cell. The reference links transform accordingly and the corresponding Hessian comparison matrices (4) are within $C A' K L_0/\sqrt b$ of flat in the local stencil norm. There are no exceptional terms there. The first consequence of (6) now compares all retained entries needed for this row and the product $S_K^* H S_K$ with their flat versions, at cost $C(K L_0/\sqrt b+ e^{-c A'K})$ per entry after allowing a fixed fraction of the neighborhood as margin. Only polynomially many entries and sums per row are involved. In the flat calculation the discarded time tail has absolute row and column sums at most $C(1+K)^C e^{-M K}$ by (7) and the independent spatial exponential bound. For example at lag $h>K$ sum (7) inside spatial radius $A h$ and the ordinary exponential estimate outside, taking $A$ so large that the latter decays faster. The discarded spatial tail at lags at most $K$ has the same bound. The full flat identity $(S^0)^*H^0 S^0=I$ gives (8) on increasing $A'$ as needed. Summing translates cannot increase this absolute bound. Local frames in this argument need not agree between different rows.

## 5. Factor supports with one time diameter

At fixed $z$ and record use a standard product Gaussian reference for $u_I$, with the other coordinates treated as in [the exchange proof, §6](WILSON_PIN_TRANSMISSION.md#6-positive-decomposition-into-local-factors). Use separate factors
$$
 \exp(-\Delta_\ell+a_\ell|D_\ell x|^2/2),\qquad
 \exp(|x_i|^2/2)\quad(i\ {\rm exceptional}),
$$
the chart indicators and paired Haar factors, and the quadratic factors for $-\langle u,J u\rangle/2$. For the latter take **one factor per endpoint row** using only pairs with the other endpoint no later than the row, counting each pair exactly once with full symmetric coefficient off the diagonal. Break ties at a common time in any fixed order. This is essential for the time diameter. The Gaussian, quadratic terms and exceptional factors give the negative of the comparison row squares, so all factors multiply to the exact pair law up to constants. Keep the original pair factors on prices involving any outside variables.

Index by the final time and a cell of each row. There are a bounded number of factors per cell. Each interior factor uses $u$ within a time interval $[i-K-C_0,i]$ and spatial radius $C_0 K$. Indeed $S_K$ is causal and (4) has time bandwidth one. For a quadratic row use the split just specified. All factors are invariant under simultaneous negation on their respective supports. Reserve the two end regions of thickness $O(K)$, with all boundary factors and the endpoint lists, as always active. If too little space remains we use the trivial variation estimate. This setup includes the tree rotations if needed by independent endpoint channels. Only the width inside the observed word matters.

For an interior factor use a good test on a sufficiently large $C_3 K$ neighborhood, requiring all $|u_i|, |z_i|,h_f\le L_0$. The entire test fits in the interior for estimated factors. By (5), (8), the Haar estimate and the uniform absolute row sums of $S_K$, every such factor $F$ has
$$
     |\log F|\le a_K=C K^{C_4}(e^{-M K}+b^{-1/2})
                                 \quad\text{on its good set}.       \tag{9}
$$
Indicators are one there. An exceptional factor can be taken as one unless exceptional. For large $K$ require $b^{-1/2}\le e^{-M K}$ and the polynomial conditions above. Split each factor into
$$
      e^{-a_K}\mathbf1_{\rm good},\qquad F-e^{-a_K}\mathbf1_{\rm good}.
$$
Both are nonnegative. The second choice is called active and has conditional probability at most $2a_K$ on the good set, with probability at most one elsewhere. Given the variables, choose independently over factors using their relative weights.

**Sign supports and tests play different roles.** The good test is invariant under arbitrary changes of individual signs of $u$ because it uses only their lengths and fixed $z,V$. Thus the active factor requires simultaneous negation only on its original support. Never include the larger good-test neighborhood in the connection graph. A path in the graph of intersecting sign supports advances at most $K+C_0$ in final time per factor, and its degree is at most $C K^4$.

## 6. Averaging and the rate

For $m$ prescribed factors with disjoint good-test neighborhoods, the probability all their tests fail is at most
$$
                   \exp[-m(c K^8-C K^4)]
$$
by (3) for $u,z,h$ on the union. For $l$ distinct specified factors the corresponding probability is at most $\exp(-c' l K^4)$ for large $K$, by greedy selection of at least $l/(C K^4)$ disjoint neighborhoods. If conditional on the observed word we take $p$ independent pairs of draws and activation variables, the same estimate holds for the intersection of prescribed failures across copies, with $c'$ replaced by $c'/p$. Indeed select the copy with the most failures and use only that marginal. Here take integer $p\ge1$.

For a total of $l$ distinct labeled factors in these copies, expand the product of the conditional upper bounds $2a_K+\mathbf1_{\rm bad}$. Apply the preceding estimate only to the designated bad subset in each summand. The unconditional probability all are active is at most
$$
             (2a_K+e^{-c'K^4/p})^l\le (C K^{C_5} e^{-M K})^l .       \tag{10}
$$
In particular there is **no** loss by the degree of the graph in the exponent $M K$ for the good choices.

For each experiment, on disconnection negate all $u$ in the component of the right region. On connection do nothing. The choice depends only on the active labels. The reference, the inactive terms and each active term are preserved, including all the larger good tests. The map is an involution. On disconnection it exchanges both posterior samples on the right endpoint list while leaving the left list unchanged. Hence the conditional variation is bounded by the conditional connection probability. The argument works for arbitrary endpoint events since on success the lists themselves agree in the coupling. The $p$th moment of this conditional probability is the probability all $p$ experiments connect.

Take one simple path of active factors in each connecting experiment. Each has length at least $(n-C K)/(K+C_0)$, with at most $C K^C V_{\rm sp}$ possible first factors and $(C K^4)^l$ possible continuations of length $l$. Summing (10) over the labeled paths gives
$$
    \|T_n\|_{L^p}
      \le C K^C V_{\rm sp} e^{C K}
           \exp\left(-\frac{M K-C\log K}{K+C_0}\,n\right).           \tag{11}
$$
Constants may depend on $p$. Enlarge them to handle small separations. For noninteger $p$ increase to the next integer. Taking $K=\lfloor\log b/[4(1+M)]\rfloor$ for sufficiently large $b$ proves (1). For the uniform fixed-loss version fix $K$ sufficiently large first and then take $b$ sufficiently large. The same path bound with the lesser arm length applies to two pinned arms on the periodic lattices of the one-step proof. Take separate interior intervals in (4), avoiding the time wrap. The interior exchange then has to block both arms, so the connection event is a union over paths in either arm. Its constant changes.

## 7. Squaring by an end step

This step only needs a fixed finite spatial lattice and a fixed $b$. Condition initially on the inner word $V_{2:n-1}$ and use the two hidden spatial cuts $X,Y$ at fine times $4$ and $2n$. The inner word lies between them, including some cut variables. Let $\mu$ be their conditional law and $\epsilon_n$ its variation from $\mu_X\otimes\mu_Y$. Equation (11) holds for these cuts with $n-O(1)$ in place of $n$ by the same proof. To be explicit, include the cut variables in the two boundary regions, using the left reading at the first observed time and the right reading at the end of the final observed slab. Neither the number of interior factors nor the moment argument changes except for fixed margins.

Given these cuts and the inner word, the two outer channels to $(A,V_1)$ and $(B_n,V_n)$ are separate by the fine Markov property and the time-plane support. Their densities $f(a,v\mid X)$ and $g(b',v'\mid Y)$ relative to fixed endpoint probabilities times Haar on the additional slice have common lower and upper bounds $0<l\le h<\infty$ independent of $n$. Indeed ignoring the additional pins leaves a gap to each endpoint list with a strictly positive continuous transition on the compact state space. Relative to its stationary law the transition is bounded both ways, also for the reversed chain. Restoring the additional observations multiplies densities before integration by the bounded positive finite pin likelihood. Take the fixed endpoint probabilities to be the original endpoint laws. The constants may depend arbitrarily on $b$ and the spatial size.

For fixed $v,v'$ the joint unnormalized density of the endpoint lists is $\int f g\,d\mu$. Replacing $\mu$ by the product of its marginals changes this by at most $2 h^2\epsilon_n$ in supremum norm. The latter density factors. Both densities are bounded above and below before and after normalizing, so the true normalized density differs in supremum norm by $C\epsilon_n$ from the normalized product. Integrating once on each factor gives the same bound relative to the product of its **own** marginals. By the positive lower bound on this product and $D_{\rm KL}\le\chi^2$,
$$
                   I_w(n)\le C\,\mathbb E\,\epsilon_n^2 .             \tag{12}
$$
This holds after integration over the two outer observations in their actual conditional law, because the estimate was uniform in those values. Apply (11) for $p=2$, take the lower exponential rate before varying the spatial volume or the bare coefficient and use the [two-ended information theorem](WILSON_PIN_INFORMATION.md). This proves (2). The same estimate controls the mean squared maximal correlation since the squared norm of the centered conditional expectation is bounded by the corresponding $\chi^2$.

For example at the optimizing pair, any fixed-lattice mode below $\operatorname{arcosh}(7)/2-\epsilon$ per fine tick at the bottom of the nonconstant spectrum must be visible in the observation windows when $b$ is sufficiently large independently of the spatial periods. Indeed $g_1\ge2\gamma$ by pullback, and (2) forces equality when $2\gamma$ is below the first entry. This is visibility of the gap, not an estimate that forces it to be large.

## 8. Uniform exponent for the existing growing stack

A simpler use of the probability calculation also removes a depth loss from the [nonlinear stack estimate](WILSON_PIN_CASCADE.md). Use that theorem's hypotheses, $D=2^j$, $k_0=1+j$, $b\ge C_\eta D^{20+\eta}$, and the same minimum spatial periods, increasing fixed constants as necessary. The maps may be any allowed in the [time-reflection extension](WILSON_PIN_REFLECTION.md#2-sharp-constants-with-time-reflection) or §6 of the [Gaussian proof](WILSON_SPATIAL_POLE.md#6-scope-and-replay). For constants depending on $\eta$ and the fixed penalty interval,
$$
 \mathbb E\,T_n\le C_\eta V_{\rm sp} D^{C_\eta} e^{-c_\eta n},
              \qquad D\gamma\ge\min\{c_\eta,g_{V}\}.                 \tag{13}
$$
Here the word and the end observations use the **last** grid and $V_{\rm sp}$ counts its spatial sites. In the second inequality we allow a fixed reduction of the positive constant. There is no $1/(1+j)$ in the exponent. The cost is a power of $D$ in the prefactor.

Indeed keep $k=\lceil A(1+j)\rceil$ in that argument. Its estimates (13) and (15) give, after choosing $A$ large enough and then the onset constant,
$$
  2a_k\le e^{-c_\eta k},\qquad
             C D^4 k^4 e^{-c' k^2}\le e^{-c_\eta k}.
$$
For the first term this uses $D^{10}/\sqrt b\le C_\eta^{-1/2}D^{-\eta/2}$ to absorb $k^{24}$ and still leave a positive exponential in $k$. For the other term $D^8 e^{-c_1 k}$ use $k\ge A(1+j)$. The graph there has bounded degree $d_*$ independent of $k,j$. Even selecting only a disjoint fraction of each path, the probability per path of length $l$ is bounded by $(2e^{-c_\eta k})^{l/d_*}$. For large $k$ this absorbs the continuation count with room for $e^{-c''_\eta k l}$. At the finitely many smaller depths one can enlarge $A$ and the onset, or retain the original estimate with a smaller uniform rate over those depths. Using $l\ge c n/k-C$ gives the first assertion with $e^{C k}\le C D^C$. Apply the correlation argument of that proof, absorbing its factor two into $c_\eta$.

The restriction to a small power of $b$ remains. This gain in the exponent per last tick does not justify summing or iterating the comparison through an exponentially large physical change of scale.

## 9. All slow modes and prediction in a thin layer

In the time-plane setting we can improve the visibility conclusion. Let $Q$ be the fine Perron operator on a spatial cut, and write $\mathcal H_{\rm obs}$ for the closed future range described in [the time-reflection proof](WILSON_PIN_REFLECTION.md#3-what-reflection-gives). The full cut space there also contains the plane noises. Embed each fine function by ignoring these noises. If $\mathbb E T_n\le C e^{-\mu n}$, allowing a volume-dependent $C$, then **every** fine eigenspace of energy $E$ with $D E<\mu$ belongs to $\mathcal H_{\rm obs}$, with its entire multiplicity. Here $D=2$ in (1), or the given stride for the time-plane stack in (13).

Indeed the future range reduces $R=J^* Q^D J$ and the full eigenspace of $R$ at $e^{-D E}>0$ is the indicated fine eigenspace, embedded by $J^*$. Positivity of $Q$ prevents identification of different eigenvalues by taking the power. If a direction were missing, we could take a unit fine eigenfunction $\phi$ orthogonal to that range. Use a real version. It is bounded at each finite volume by the continuous positive-kernel representation at positive eigenvalue. For the fine spatial cut $X_0$, the predictor $\mathbb E[\phi(X_0)\mid C_n]$ vanishes. Pair it with the right-end prediction and use the variation bound. With $X_T$ the cut at $T=D(n+1)$ we get
$$
 e^{-E T}=\mathbb E[\phi(X_0)\phi(X_T)]
                    \le 2\|\phi\|_\infty^2 C e^{-\mu n},
$$
a contradiction as $n\to\infty$. In (13) one can use the variation exponent before reduction by a fixed factor. For the one-step result the eigenspace inclusion also holds for **any** positive final pin strengths on the same centers. The density argument of [the weak-pin proof](WILSON_WEAK_PINS.md#2-the-noisy-exponent) preserves the span on the fine eigenspace of conditional expectations of all fixed future readings.

There is a separate quantitative prediction estimate that does not require eigenfunctions. For $f$ a real fine-slice function with $|f|\le1$ set $P_n f=\mathbb E[f(X_0)\mid C_n]$. Then
$$
 \begin{split}
 \mathbb E |f(X_0)-P_n f|^2
   &\le 2\langle f,(1-Q^{D(n+1)}) f\rangle+4\,\mathbb E T_n\\
   &\le 2D(n+1)\langle f,(1-Q)f\rangle+4\,\mathbb E T_n .             \tag{14}
 \end{split}
$$
To verify the first inequality replace $f(X_0)f(X_T)$ in expectation by the product of the two conditional means, with error at most $2\mathbb E T_n$. Bound their product by their mean square average, and bound the right predictor's mean square by $\|f\|_2^2$. Use the spectral inequality $1-q^T\le T(1-q)$ on $[0,1]$ for the second line.

For example, let $d_b$ denote fine ticks per physical unit with $\log d_b\asymp b$, work in spatial boxes of at most a fixed power of $d_b$ sites and suppose $\langle f,(1-Q)f\rangle\le C/d_b$. With the uniform positive rates above and $n$ a sufficiently large fixed multiple of $b$, the last-grid predictors approximate these bounded readings in mean square with error $O(D b/d_b)+O(e^{-b})$. Their temporal support has vanishing physical width even for the allowed polynomial stacks. This does not presume that the spatial support is small. It does not assert uniform boundedness or nonvanishing variance of arbitrary normalized eigenfunctions in a refining sequence.

