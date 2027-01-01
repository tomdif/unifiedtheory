# A discrete separator for every reading of a complete Wilson cut

[Signed energy](WILSON_SLAB_PERIODS.md) · [Short clock](WILSON_THIN_CLOCK.md) · [Width estimate](WILSON_COARSE_PRESSURE.md) · [Tests](scripts/wilson_finite_wall.py) · [Record](data/wilson_finite_wall.json)

One can reduce the full cut to a finite record on **two adjacent temporal steps**, with a uniform error even for readings supported on arbitrarily rare sets. There are at most $\exp(C_A n^3)$ labels, with $C_A$ independent of $b$ and the lattice side. The construction only uses spatial gauges, temporal connectors, coordinate rounding and independent Poisson integers. Sampling the record needs no vacuum vector and no partition ratio. The conditional response of the resulting finite records remains a many-body problem.

## 1. Results

Use the ordinary four-dimensional periodic isotropic $SU(2)$ Wilson law, spatial side $n$, spatial volume $V=n^3$, and time period $T$. Write $b\ge1$ for the price multiplying $1-\operatorname{Re}U_p$, and assume $n\ge4$, $n\ge\log(2+b)$ and $T\ge\max(6,b+4)$. Use all electric sectors. Take any $A>0$.

For a real reading $F$ of a complete spatial cut, centered and square-integrable in this ring, let $\nu_F$ denote its positive measure of **signed** tick-energy differences as in [the two-period test](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling). The record $J$ at that cut from §2 satisfies
$$
 \boxed{\displaystyle
  \nu_F((-\infty,\theta])\le e^{2\theta}
     \left(\|\mathbb E_T[F\mid J]\|_2+e^{-A V}\|F\|_2\right)^2 .}      \tag{1}
$$
In particular the relative weight for any reading orthogonal to the record is at most $e^{2\theta-2AV}$. The record is the same for all readings. Equation (1) applies to possible signals on **all** links, even when a reading retains microscopic factors of [the long paths](WILSON_BRIDGE_PATHS.md). The [opposite-cut tests](WILSON_CUT_PROBES.md) use fewer configurations at bounded partition ratio and give a different dependence on the reading's norms.

There is an independent use without any orthogonality assumption. Let $T$ be even, $T\ge16$, and write $q_J$ for the joint law of two records centered at opposite times. Put
$$
      Z(t)=\operatorname{Tr}K^t,\quad
      z(t)=Z(t)/\|K\|^t,\quad Y(t)=\log z(t),\quad
      C_m(T)=Y(T)-m^{-1}Y(mT).
$$
Here $K$ is the ordinary unnormalized gauge-projected Wilson transfer. Write $\mathcal C_m(q)=-2\log\|\sqrt q\|_{2m}$ with the pointwise square root and Schatten norm. For integer $m\ge2$, including the operator-norm limit,
$$
 \boxed{\displaystyle
    e^{-\mathcal C_m(q_J)/2}-2e^{-A V}
              \le e^{-C_m(T)/2},\qquad
    \mathcal C_m(q_J)\le C_m(T)+\frac{64}{T} Y(\lfloor T/8\rfloor).
       }                                                          \tag{2}
$$
The label budget is chosen once to cover both claims. The first inequality is useful for an **upper** bound on the trace cost. In particular, any common finite bound on $\mathcal C_2(q_J)$ in the [short-clock regime](WILSON_THIN_CLOCK.md#1-the-test) suffices under that note's propagation and field hypotheses, since $\log\mathcal R(T,n)=2C_2(T)$. The exponentially small loss here is in the affinity. The number of possible labels still grows exponentially with the spatial volume.

## 2. Sampling a record

For a marked step take the central spatial cut as $X$ and the neighboring one as $Y$, reversing time if necessary. Use the temporal connectors to bring $Y$ into the frame of $X$. Gauge-fix $X$ on the following spatial spanning tree and apply the same rotations to the transported $Y$.

* Take all nonwrapping links in direction 1.
* Take nonwrapping direction-2 links in the plane $x_1=0$.
* Take nonwrapping direction-3 links on the line $x_1=x_2=0$.

Use an independent uniform root frame, so the result is independent in law of the input gauges. Call the resulting unit quaternions $x_e,y_e$, $1\le e\le3V$. Write $S(X)$ for the sum of spatial plaquette prices on $X$ **without** $b$. Use the following operations componentwise on all $12V$ real coordinates,
$$
 i=\lfloor\sqrt b\,x\rfloor,\quad j=\lfloor\sqrt b\,y\rfloor,\qquad
 u=\sqrt b\,x-i,\quad v=\sqrt b\,y-j,\qquad
                      R_\alpha\sim\operatorname{Poisson}(u_\alpha v_\alpha).
$$
The Poisson draws are independent conditionally on the field and frames. For each quaternion choose $\sigma_e\in\{1,-1\}$ minimizing $|i_e-\sigma_e j_e|$, with fixed tie breaking. **Only the integers** $i,j$ determine the sign. The step label is $(i,j,R)$ together with a flag for $bS(X)\le B V$. The central record $J$ consists of both adjacent step labels, using independent auxiliary randomness. Output a single overflow symbol if either label fails any test
$$
    bS(X)\le B V,\qquad
    \sum_e |i_e-\sigma_e j_e|^2\le D V,\qquad
                        \sum_\alpha R_\alpha\le D V .             \tag{3}
$$
Here $B$ is chosen large enough for $A$, then $D$ large enough for $A,B$. The proof below specifies the needed inequalities. The sign changes only the encoding of $j$. No center quotient or deletion of signs is used in the Wilson law.

### Why each accepted label factors exactly

In temporal gauge the kinetic factor is $\exp(-3bV+b\sum_e x_e\cdot y_e)$. For each component multiplication by its Poisson probability gives
$$
 e^{(i+u)(j+v)} e^{-uv}\frac{(uv)^R}{R!}
       =\frac{e^{ij}}{R!}\,(e^{ju}u^R)(e^{iv}v^R).               \tag{4}
$$
Here $i$ is the integer cell index and all exponents are real. Use $0^0=1$. At fixed label the cell indicators are separate and the action flag is a function of $X$ alone. In the underlying Haar integral over temporal frames, the common tree rotations and the root frame can be absorbed into those of $Y$ by Haar invariance. Its new rotations are independent Haar **in the reference integral**, even given $X$ and its root frame. Thus integrating the separated factors, including the two spatial half weights, gives a nonnegative rank-one kernel
$$
                  K_\ell(X,Y)=a_\ell(X)c_\ell(Y).
$$
Summing over the untruncated countable labels, including both flags, gives $K$ exactly on the spatial configuration space. Incoming marked steps use the transpose when written in increasing time. For an accepted pair $\ell_-,\ell_+$, the conditional density of the central cut in product Haar is proportional to $a_{\ell_-}(X)a_{\ell_+}(X)$, **independently of every exterior variable**. In particular the record is a separator, even though its two component labels need not use the same root frame.

### Counting accepted labels

There are at most $n^2+n+1$ exceptional wrapping links left when using the tree. Encode their $i$ directly for cost $O((n^2+n+1)\log(2+b))=O(V)$ bits. All other nontree $i$ are encoded by differences from the previous parallel link, reconstructing first along direction 2 in the plane $x_1=0$, then along direction 1. The intervening transverse links belong to the tree, so the squared chord to the predecessor is twice a spatial plaquette price. The faces used are distinct. The sum of the squared integer differences is at most $4bS(X)+32\cdot3V$ by rounding. Tree entries are known. Encode $\sigma_e$ and the integer residuals in (3) to recover $j$. For any fixed $D'$, integer vectors of $O(V)$ entries with squared sum $\le D'V$ have cardinality $\exp(O_{D'}(V))$, by summing $e^{D'V-\sum k_i^2}$. The count for nonnegative integers of bounded total follows by the same argument using $\sum k_i$. This proves the claimed size including overflow.

## 3. Uniform tail bounds, including the antipodal case

Here are explicit conservative budgets,
$$
            B=2(2A+100),\qquad D=96+2048(2B+2A+32).              \tag{5}
$$
Write $\rho=\|K\|$, $P=K/\rho$ in Haar space and $D_j(x)=P^j(x,x)$. Use the action normalization in which every local weight is at most one. For one link the integral of $e^{-b(1-\operatorname{Re}u)}$ is at most $4b^{-3/2}$ by the radial Haar density $(2/\pi)\sin^2 t$ and $1-\cos t\ge2t^2/\pi^2$. A cap of angular radius $b^{-1/2}$ has mass at least $b^{-3/2}/16$ by $\sin t\ge2t/\pi$ on $[0,1]$. Consequently
$$
 e^{-30V}(b^{-3/2}/16)^{3V}\le \rho\le (4 b^{-3/2})^{3V}.         \tag{6}
$$
The upper bound is a row sum. For the lower bound first omit the vertex projection, which commutes with the unprojected kernel and fixes its simple positive Perron state by uniqueness. Test on the indicator that every spatial link is in the cap at identity. Each spatial face has price at most $8/b$ and each temporal face at most $2/b$, giving the lower bound after dividing by the squared test norm. Thus for $H=\{X:bS(X)>BV\}$,
$$
             \|P\mathbf1_H\|_{\rm op}\le e^{(44-B/2)V}.            \tag{7}
$$
Here $\mathbf1_H$ means multiplication. Keep the high spatial half-price and use (6) and the kinetic row and column sums for the rest.

For the positive projected kernel, $e^{-12bV}\le K(X,Y)\le1$ also gives $\rho\ge e^{-12bV}$ and $\min\psi\ge e^{-12bV}$ for the positive Perron function of unit norm, by comparing its minimum and maximum in the eigenfunction equation. Hence $D_2\le e^{24bV}$, $D_T\ge\psi^2\ge e^{-24bV}$. Log convexity of the diagonal power sums gives
$$
         D_{T-2}(x)\le D_T(x)(D_2(x)/D_T(x))^{2/(T-2)}
                      \le e^{96V}D_T(x).                         \tag{8}
$$
For $T-1$ the exponent is $48V$. These estimates include every possible central field.

### A bridge with one extra step

In a fixed temporal frame put $t_e=x_e\cdot y_e$, $d_e=1-t_e^2$ and $D_\perp=\sum_e d_e$. Since the sign is optimized on the integer vectors, comparison with the sign of $t_e$ yields
$$
              \sum_e|i_e-\sigma_e j_e|^2\le 4bD_\perp+96V .       \tag{9}
$$
Indeed each rounded vector has error in norm at most two, and $2(1-|t_e|)\le2d_e$. A large antipodal displacement can have small $d_e$. Retaining signs separately is essential to (9).

Let $K_{\rm raw}$ be the unprojected kernel. Set $\alpha=1/128$ and insert intermediate unit quaternions
$$
          z_e=(x_e+\alpha(y_e-t_e x_e))/\sqrt{1+\alpha^2d_e}.
$$
With $h=(1+\alpha^2d_e)^{-1/2}$, the change in the two temporal prices relative to the old one is $(1+t_e)(1-h)-\alpha h d_e$. The new spatial price satisfies
$$
           S(z)\le 2S(x)+16\sum_e |z_e-x_e|^2
                        \le 2S(x)+16\alpha^2D_\perp .
$$
For the first inequality use the triangle inequality on each plaquette product, square it and count four incident spatial faces per link. For the second use $2(1-h)\le\alpha^2d_e$. Since $1-\alpha^2d_e\le h\le1$,
$$
    (1+t_e)(1-h)-\alpha h d_e+16\alpha^2 d_e\le-d_e/512.
$$
Integrate the intermediary uniformly in independent caps of angular radius $b^{-1/2}$ about $z_e$. Each mean is a scalar times $z_e$ with scalar in $[1-1/(2b),1]$. A new spatial face loses at most $2/b$ in mean real part and each of the two temporal faces at most $1/(2b)$ per link. The added mean price is at most $9V/b$. Jensen, the cap volumes and the upper bound on $\rho$ in (6) give
$$
 \frac{K_{\rm raw}^2(x,y)}{\rho^2}
   \ge e^{-22V-2bS(x)+bD_\perp/512}\frac{K_{\rm raw}(x,y)}{\rho}.  \tag{10}
$$
This comparison uses unit quaternions on the inserted spatial cut and the original Wilson coefficient.

On $H^c$, failure of the second test of (3) implies $bD_\perp>(D-96)V/4$. Use (10) on these frames and then average the right side kernel of the resulting upper bound over **all** frames. Projection commutes with $K_{\rm raw}$, so the averaged square is $P^2$. The third test of (3) has failure probability at most $\exp[(12(e-1)-D)V]$ at any endpoints by the Poisson exponential moment. In summary the normalized rejected step kernel $R$, restricted to a low-action central endpoint and summed over both types of failure, satisfies the pointwise comparison
$$
         0\le R(x,y)\le e^{-(2A+9)V}\big[P^2(x,y)+P(x,y)\big].     \tag{11}
$$
In (11) $x$ denotes the central endpoint before frame integration. For an incoming step use the transpose. This is stronger than a small unconditional probability of rejection.

## 4. Arbitrary readings and rare sets

In a real eigenbasis the [signed transfer calculation](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) gives
$$
  \int e^{-2E}d\nu_F(E)=
      z(T)^{-1}\|P M_F P\,P^{(T-4)/2}\|_{\rm HS}^2,              \tag{12}
$$
where $M_F$ denotes multiplication. The exponent can be half-integral in this norm. After squaring it uses the nonnegative kernel of the integer power $P^{T-4}$. First work with bounded readings, then use truncation in the actual one-cut marginal. Split the insertion into accepted pairs, large spatial price, and other rejected pairs. Write $\|B'\|_*=\|B' P^{(T-4)/2}\|_{\rm HS}/\sqrt{z(T)}$.

* For accepted pairs the insertion of $F$ equals that of $\phi(J)=\mathbf1_{\rm accepted}\mathbb E_T[F\mid J]$ by (4). The squared norm is the expectation of that two-step reading times its reflection on the touching block. Cauchy–Schwarz bounds it by $\|\phi\|_2^2$. This uses independent auxiliary randomness on the two blocks. Both laws are identical after reflection.
* For $H$ factor out $P\mathbf1_H$ on the left. The remaining squared norm is bounded by $\int |F|^2D_{T-2}/z(T)$, using $P P^{(T-4)/2}=P^{(T-2)/2}$. Equations (7)–(8) bound this contribution in norm by $e^{(92-B/2)V}\|F\|_2$.
* On $H^c$ the absolute kernel for omitted pairs is bounded by the union bound and (11). It is at most $e^{-(2A+9)V}$ times the sum of $P^2 M_{|F|}P$, $P M_{|F|}P^2$ and two copies of $P M_{|F|}P$. Pointwise domination suffices for $\|\cdot\|_*$ by the integer kernel observation after (12). Each extra $P$ costs at most one by operator contraction on the appropriate side. The squared norm of $P M_{|F|}P$ is the expectation of $|F|$ on two cuts two ticks apart multiplied together, at most $\|F\|_2^2$.

The last two contributions sum in norm to at most $e^{-AV}\|F\|_2$. The triangle inequality and $e^{-2E}\ge e^{-2\theta}$ on the selected band prove (1). For general $F$ the same two-cut Cauchy–Schwarz estimate on differences gives convergence in (12), and conditional expectation is contractive. A bound on the unconditional probability of overflow alone would have been insufficient for this step.

**A finite-dimensional subspace of the original cut.** For a good pair let $g_\ell(X)=\Pr_T(J=\ell\mid X)$, and include the constant function. If $F$ is orthogonal to the span of these functions in the one-cut marginal, its record mean vanishes also at overflow. This proves the uniform exclusion on that orthogonal complement. The actual overlaps may equivalently be tested from the finite set of integrals
$$
                \int F(X)a_{\ell_-}(X)a_{\ell_+}(X)\,dX
$$
over product Haar for pairs of positive probability, since the exterior factor is independent of $X$. Merely proving (1) does not show that those overlap integrals are small.

## 5. Complete cuts and pressure

The probability of overflow is at most $e^{-(2A+6)V}$. In fact for the high-price event use
$$
 \Pr_T(H)=\operatorname{Tr}(\mathbf1_H P^T)/z(T)
      \le\|P\mathbf1_H\|_{\rm op} z(T-1)/z(T)
      \le e^{(92-B/2)V}
$$
by (7) and the $T-1$ version of (8). Each remaining rejection probability is at most $e^{-(2A+9)V}(1+z(T+1)/z(T))$ by (11). These estimates fit the stated budget.

At both opposite centers, resample the cut independently from its density in §2 on success, using an arbitrary fixed probability on overflow. On the event of two successes this gives the correct joint conditional law, since the two interiors have no common variable and each entry to them has been separated by its own rank-one factors. The unconditional decoded law differs from the original opposite cuts in $L^1$ by at most $4e^{-(2A+6)V}$. Apply [the inverse comparison (5)](WILSON_COARSE_PRESSURE.md#2-which-comparison-bounds-the-pressure-from-above). Conversely the records arise by independent channels from two actual Wilson strips of width two. Apply [the width estimate (7)](WILSON_COARSE_PRESSURE.md#3-the-width-cost-in-the-opposite-direction) with $w=2$. This proves (2). The temporal connectors are included in the strips, or may be drawn from their ordinary conditional law given the spatial links.

At fixed physical lengths, a bounded earlier trace makes the second error in (2) vanish as the mesh is refined. The trace hypothesis is needed only for this direction of convergence. The upper test from the first inequality is unconditional. In particular no separate determinant estimate is needed for the record itself.

## 6. Checks and limitations

The [finite checks](scripts/wilson_finite_wall.py) cover tree encoding, quaternion rounding, nonnegative factorization, the cap comparison and a nonsymmetric positive factorization on finite periodic rings. The [record](data/wilson_finite_wall.json) contains no physical Wilson measurements. The [Lean proofs](UnifiedTheory/Audit/WilsonFiniteWall.lean) and [14-declaration audit](scripts/CheckWilsonFiniteWall.lean) check the scalar implications, rounding and vector bounds used in the argument. The gauge disintegration, kernel comparisons and pressure implications are analytic proofs for review.

The labels require $O_A(V)$ bits in total, and the constants in (5) are deliberately loose. The number of possible records remains exponential. This is an observation of the actual Wilson ensemble. No bound on the spectral gap of an algorithm sampling that ensemble is asserted.
