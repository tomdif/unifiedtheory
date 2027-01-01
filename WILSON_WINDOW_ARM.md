# One wall arm suffices for the reflected prediction test

31 December 2026 · Finite comparisons for review · [Transfer report, equations (11) and (32)](wilson_swarm/results/transfer-20261231T203936460774Z.md) · [Uniform wall separation](wilson_swarm/results/transfer-20261231T201123468223Z.md) · [Opposite cuts](WILSON_ANTIPODAL_INFORMATION.md)

## 1. Two reductions on the ordinary ring

Take the four-dimensional isotropic $SU(2)$ Wilson law with every electric sector on the $T$-tick time ring with spatial sides $n=2T$, $4\mid T$, coefficient $b\asymp\log n$ multiplying the half-trace. Write $Q$ for the gauge-projected time transfer in Perron units, $z(s)=\operatorname{Tr}Q^s$, $Z=z(T)$, $u=Z-1$, $L=T/2$ and $k=T/4$. The formulas using exact successful arms are finite and require no growth condition on $b$. The wall-only approximation and its error use the displayed scale.

The first result improves the bounded criterion of the [transfer report §§3–5,12](wilson_swarm/results/transfer-20261231T203936460774Z.md). Let $j_0$ denote just the **first** term in its (32), specified in §2 here. Write $S$ for success on a single arm and $\eta_1$ for its ordinary marginal. For any $0<a<1$ put
$$
       K_a=\frac{2\sqrt a}{1+a},\qquad
       c_a=\frac{2}{\sqrt a(1+a)} .
$$
Then
$$
 \boxed{\displaystyle
 u\ge a\quad\Longrightarrow\quad
 \begin{cases}
  \displaystyle\int_S \min(\sqrt{j_0},1/\sqrt a)\,d\eta_1
                   \ge K_a-o(1),\\[3pt]
  \displaystyle\int_S \min(j_0,c_a)\,d\eta_1
                   \ge K_a-o(1).
 \end{cases}}                                                       \tag{1}
$$
Either condition can be used alone. The second-arm variance increments are unnecessary. One can also integrate the other arm without **any** success condition and use a single observed arm, as explained below.

The second result needs just **three ordinary wall records**, with neither flags nor complete cuts in the test. Take $A$ on the arm from time zero toward $k$. Take one additional arm from $-k$ toward zero and one from $k$ toward zero. Write $E$ for their joint record. All three use the wall links of §4. Set $\pi_e=\mathcal L_0(A\mid E=e)$ and let $E'$ be an independent copy of $E$. Define
$$
 \mathcal D(A,E)=1-\mathbb E_{E,E'}
        \left(\int\sqrt{d\pi_E\,d\pi_{E'}}\right)^2 .
$$
Then for every fixed $p>0$,
$$
 \boxed{\displaystyle
 \mathcal D(A,E)\ \ge\ 1-\frac{z(2T)}{z(T)^2}-O_p(n^{-p}),
 \qquad
 u\ge a\quad\Longrightarrow\quad
 \mathcal D(A,E)\ \ge\ \frac{2a}{(1+a)^2}-O_p(n^{-p}).}              \tag{2}
$$
The trace at $2T$ retains the same spatial geometry and coupling. No earlier trace or mesh-uniform density bound enters. The entire integrand of the deficit is in $[0,1]$. Section 6 gives a variance decomposition and bounds the cost of omitting fine spatial-link and time-link precision using the Wilson action.

For example, a mesh upper limit at most the indicated entry in **any one** of the last two columns suffices to force $u<a$ eventually. The numbers are rounded strictly downward.

| Desired $a$ | Either integral of (1) | $\mathcal D(A,E)$ |
|---:|---:|---:|
| .14315 | .66194 | .21908 |
| .10330 | .58262 | .16972 |
| .097382 | .56873 | .16173 |

These results give new sufficient tests. No numerical Wilson upper limit at the required physical scale is established here.

## 2. The first prediction in the two-arm comparison

Let $B=(X,Y)$ consist of the opposite complete cuts at $-k,k$ ticks. Its ordinary density relative to product slice Haar is $\nu(x,y)=M(x,y)^2$ where $M=Q^L/\sqrt Z$. There are two half-ring paths between the cuts, independent and identically distributed given $B$ after identifying by time reflection. The arc through zero carries two incident outward arms of length $d<k$ with disjoint open interiors. Each has blank end ticks. Use the rank-one success construction in the transfer report §2. For clarity, an arm of a given successful record has a nonnegative kernel that factors into a product of its two endpoint functions. Subsequent multiplication on either side by any nonnegative transfer kernel preserves this property. Let $\epsilon=\Pr(S^c)$ be the ordinary probability of failure on one arm.

Write $(r,c)$ for the two outward records on the arc through zero, $\eta$ for their joint marginal, and $\sigma$ for interchange. In the notation of the report let
$$
 \ell_B(r,c)=\frac{d\mathcal L((r,c)\mid B)}{d\eta}(r,c),
 \qquad \ell_B^+=\tfrac12(\ell_B+\ell_B\circ\sigma).
$$
Fix the first record $r\in S$. Let $s(r)=\Pr(c\in S\mid r)$ and
$$
  \ell_{0,B}(r)=s(r)^{-1}\int_{c\in S}\ell_B^+(r,c)\,d\eta(c\mid r),
  \qquad I_0(r)=\mathbb E_{B\sim\nu}(\ell_{0,B}(r)-1)^2,\qquad
  j_0(r)=s(r) I_0(r).
$$
Here $r$ is held fixed in the first expectation and only $c$ is integrated conditionally. Use $j_0=0$ if $s=0$. In the second expectation $B$ has the unconditioned ordinary distribution. This is exactly the first term of (32). Conditional Jensen gives $j_0\le j$ in (11).

At fixed $r$, integrate the other arm with its success indicator. This gives a kernel $K_r$ on the whole arc between $X,Y$, as a density against a common record reference $dr$. By success of $r$ it has the form
$$
           K_r(x,y)=f_r(x)g_r(y),\qquad
           m_r=\langle f_r,Q^L g_r\rangle .
$$
The restricted marginal of $r$ is $s(r)\eta_1(dr)=m_r\,dr/Z$. Interchanging the arms transposes $K_r$ and preserves $m_r$, by reflection. Thus with the real Hilbert–Schmidt inner product, the operator
$$
     P_r=\frac{\sqrt Z}{2m_r}(f_r\otimes g_r+g_r\otimes f_r)
$$
satisfies
$$
      \ell_{0,B}(r)=P_r(x,y)/M(x,y),\qquad
      \langle P_r,M\rangle_{\rm HS}=1,\qquad
      1+I_0(r)=\|P_r\|_{\rm HS}^2
         =\frac{Z(\|f_r\|^2\|g_r\|^2+\langle f_r,g_r\rangle^2)}
                      {2m_r^2}.                                    \tag{3}
$$
The likelihood formula follows by Bayes, with the other half of the time ring contributing the factor $Q^L(x,y)$ to the numerator. The blank ticks ensure ordinary densities at the finite mesh. Zero restricted masses can be ignored. The identical calculation works with **no restriction on $c$**, setting $s=1$ and using the average of the one-arm likelihood and its reversal in $B$. This last average needs no second observed arm.

## 3. The positive eigenvalue and clipping

Let $h$ be the positive normalized Perron vector of $Q$, and define
$$
       r_*=\langle f_r,h\rangle\langle h,g_r\rangle/m_r\ge0.
$$
The restricted arc kernels integrate to a kernel pointwise bounded by $Q^L$. Consequently
$$
          \int_S r_*s\,d\eta_1\le 1/Z,\qquad
          \int_S s\,d\eta_1\ge1-2\epsilon.                           \tag{4}
$$
The use of the restricted marginal is essential. No kernel order on sign-changing eigenfunctions is asserted.

The symmetrization $P_r$ has at most one positive eigenvalue $\lambda_+$, since its two possible nonzero eigenvalues are proportional to $\langle f_r,g_r\rangle\pm\|f_r\|\|g_r\|$. From $0\le Q^L\le1$ in operator order,
$$
      \sqrt Z=\operatorname{Tr}(Q^L P_r)\le\lambda_+\le\sqrt{1+I_0}.
$$
In particular $I_0\ge u$ **on each retained arm**. For $0<u\le1$ the operator $Q^L$ on $h^\perp$ is bounded by $\sqrt u$, since the sum of its squared eigenvalues there is $u$. The positive part of $P_r$ has $h$-diagonal at least $\langle h,P_r h\rangle=\sqrt Z\,r_*$. In estimating the excited contribution we use **the full** $h$-diagonal for the Perron term and discard the negative part only on the complement. Thus
$$
     \sqrt Z\le \sqrt Z\,r_*+\sqrt u\,(\lambda_+-\sqrt Z\,r_*),
     \qquad
     \sqrt{1+I_0}\ \ge\
        \sqrt{1+u}\,[1+(u^{-1/2}-1)(1-r_*)].                        \tag{5}
$$

On $0\le r_*\le1$ the right side of (5) is at least one. Applying the increasing concave function $v\mapsto\sqrt{v^2-1}$ there and taking the chord between the two endpoints gives
$$
        \sqrt{I_0}\ge u^{-1/2}-(u^{-1/2}-\sqrt u)\,r_* .
$$
For $r_*>1$ the same bound follows from $I_0\ge u$. Squaring the right side of (5) before subtracting one on $[0,1]$, and using the tangent at $r_*=1/(1+u)$, also gives
$$
        I_0\ge \frac{2}{\sqrt u(1+u)}
                        -\frac{2(1-u)}{\sqrt u} r_* .
$$
Again the extension past one uses $I_0\ge u$ and the decreasing tangent. For $a\le u\le1$ the intercepts of these two affine lower bounds are at most $1/\sqrt a$ and $c_a$ respectively. Hence the lower bounds survive the corresponding clipping. Each clipped function $H$ of $I_0$ satisfies $H(s I_0)\ge s H(I_0)$ by concavity. Integrating with (4) gives at least $2\sqrt u/(1+u)$ minus $2\epsilon$ times the respective intercept. This proves (1) by monotonicity on $[a,1]$. For $u\ge1$ both clipped functions at $I_0$ are at least one, so $1-2\epsilon$ suffices. The failure term is unnecessary when one has an exact separator for every record.

## 4. A hidden success flag for the wall-only test

For (2) use a strip of $h_0=\lceil\exp((\log n)^{.8})\rceil$ crossings and one ordinary blank tick at each end, $d=h_0+2$. Partition space into boxes with sides between $R/3$ and $R$, $R=\lfloor(\log n)^{.12}\rfloor$. A wall record keeps the tangential spatial links and the time links at wall vertices on the strip. It includes **no** flags. In particular the arm data are a fixed list of original links.

We recall the needed input from the [relative comparison in the earlier transfer report, §3](wilson_swarm/results/transfer-20261231T201123468223Z.md). With $W$ the ordinary arm record and $K_W$ its padded kernel, one can introduce an invisible mark at this arm with a successful subkernel $K_W^{\rm lo}$ such that
$$
       0\le K_W^{\rm lo}\le K_W\quad\text{pointwise},\qquad
       \operatorname{rank}K_W^{\rm lo}\le1,\qquad
       \Pr_0(\text{failure})=O_p(n^{-p})\quad\text{for every fixed }p.
                                                                    \tag{6}
$$
Here is the content of the comparison. A record with a completion of cost at most $C h_0R^3$ in each box has probability $1-O_p(n^{-p})$ by the [joint face estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound). Replacing the two spatial endpoint arrays by any compatible ones costs at most $C b R^3$. Integration on caps of radius $b^{-1/2}$ gives the conditional tail bound at cost $C_1 h_0R^3\log(2+b)$ uniformly in the endpoints. For two independent bridges in the fixed box, except on that exponentially small tail, at least half the crossings are simultaneously cheap at the per-crossing threshold $C_2 R^3\log(2+b)$. Actual temporal fillings witness feasibility. The boundary-fixed axial alignment in the cited proof supplies an integrated product factor of size $\exp[-C_3 R^5\log(2+b)]$ on each cheap feasible crossing. In particular $R^5\log(2+b)/b=o(1)$, as required there. Draw flags **after** temporal integration. The chance that no simultaneous flag occurs on the two bridges is smaller than every inverse power by $R^5\log(2+b)=o(\log h_0)$. Swapping tails at the first simultaneous flag then compares the two endpoint pairings multiplicatively.

More explicitly, if the box kernel is $K(x,y)$, the comparison bounds each cross ratio $K(x,y)K(x_*,y_*)/(K(x,y_*)K(x_*,y))$ between $1-\delta$ and $(1-\delta)^{-1}$, with $\delta$ smaller than every inverse power. The product
$(1-\delta)K(x,y_*)K(x_*,y)/K(x_*,y_*)$
is between $(1-\delta)^2K$ and $K$. Multiply over boxes, retaining the fixed wall factors. Integrate the two blank ticks to obtain (6), using zero on failed wall feasibility. This explains why a hidden binary success variable suffices for the unaugmented record. Its conditional law is the pointwise ratio of the padded kernels at the endpoints. Separate arms have independent marks given their endpoints and records. The success statement (6) uses only the ring being tested.

### Applying (1) without observing the flag

In fact the single-arm variant of (1) also holds with the ordinary **unmarked** record $W$. Let $I_W$ be the squared centered likelihood norm under $B$ for this record after averaging over the endpoint interchange. On good walls the proof just given has $K_W^{\rm lo}\ge(1-\xi)K_W$, where $\xi=O_p(n^{-p})$ for every fixed $p$. This relative comparison persists when the rest of the half-ring is integrated, under reversal and on taking the marginal. Thus the normalized arm-even likelihood of a successful marked record is at most the ordinary arm-even likelihood divided by $1-\xi$. Its squared norm is at most $(1+I_W)/(1-\xi)^2$. For either clipped function $H$ of §3 its value on the centered squared norm therefore exceeds $H(I_W)$ by at most $C_a\sqrt\xi$. Indeed above the clipping point there is no excess and below that point the change of the squared norm from above is at most $C_a\xi$. Integrate on the successful records, dominated by the ordinary marginal, and use (1) with the other arm unrestricted. It follows that $u\ge a$ implies
$$
                         \mathbb E_0 H(I_W)\ge K_a-o(1).
$$
This needs just one ordinary wall arm and the two opposite complete cuts. The next argument also removes both complete cuts.

## 5. The bounded test with three records

For random elements $C,B$ define $\mathcal P(C,B)=1-\mathcal D(C,B)$ using the same formula as in §1. We use three elementary properties.

* If the joint density of $(C,B)$ is $p(c,x)$ relative to product reference, then
$$
     \mathcal P(C,B)
       =\int\sqrt{p(c,x)p(c',x)p(c,x')p(c',x')}\,dc\,dc'\,dx\,dx'.
$$
Thus $\mathcal P$ is symmetric. It is the fourth power of the Schatten four-norm of the matrix with kernel $\sqrt p$.
* For a Markov chain $C\to E\to B$ one has $\mathcal P(C,E)\le\mathcal P(C,B)$. Indeed squared affinity is concave in each law separately. For fixed second law this follows by writing the square as a double integral and using concavity of the geometric mean of two density values. Each posterior given $B$ is a mixture of posteriors given $E$. Apply concavity independently on both copies.
* A change of joint law by total variation $\gamma$ changes $\mathcal P$ by at most $4\sqrt{2\gamma}$. The two square-root kernels have Hilbert–Schmidt norm one, with difference of norm at most $\sqrt{2\gamma}$. Apply the triangle inequality of the Schatten four-norm and the fourth-power difference bound on $[0,1]$. Common dominating measures may always be used in the applications below.

### Two conditional draws and the squared trace ratio

Let $\widehat A$ include the hidden mark (6). Let $\widehat A'$ be the corresponding mark and record on the reflected arm in the other half-circle. They are independent copies conditional on $B=(X,Y)$. Write $\gamma$ for their joint law and $\nu_{rr'}$ for the posterior law of $B$ given both. The density formula above gives exactly
$$
       \mathcal P(\widehat A,B)
        =\int \operatorname{Aff}(\nu,\nu_{rr'})^2\,d\gamma(r,r'),
             \qquad \operatorname{Aff}(p,q)=\int\sqrt{dp\,dq}.        \tag{7}
$$
Indeed the joint density of $(B,r,r')$ is $\nu(B)\pi_B(r)\pi_B(r')$ using the posterior of $\widehat A$. Take the square root of this expression times $\nu(B)$, integrate in $B$, square and integrate in the two records.

On simultaneous success the posterior factors, $\nu_{rr'}(x,y)=f_{rr'}(x) g_{rr'}(y)$ with each factor a probability density. The two arc kernels each factor between $X$ and $Y$ by (6). The success part of the integral (7) admits a sharper estimate than using the operator norm of $M$ alone. In fact
$$
 \begin{aligned}
    \operatorname{Aff}(\nu,\nu_{rr'})^2
         &=\langle\sqrt f,M\sqrt g\rangle^2
          \le\langle\sqrt g,M^*M\sqrt g\rangle,\\
    \int_{\rm success}\sqrt{g_{rr'}(y)g_{rr'}(y')}\,d\gamma
         &\le\int\sqrt{\nu(x,y)\nu(x,y')}\,dx
          =(M^*M)(y,y') .
 \end{aligned}                                                       \tag{8}
$$
For the second line insert $\int f_{rr'}(x)\,dx=1$ on the left, then apply Cauchy–Schwarz in $\gamma$ at each $x$. The mixture over all outcomes is $\nu$. Use nonnegativity of the kernel of $M^*M$ to integrate the first line against the second, obtaining
$$
       \mathcal P(\widehat A,B)\le
                 \|M^*M\|_{\rm HS}^2+2\epsilon
                  =z(2T)/Z^2+2\epsilon ,                            \tag{9}
$$
where $\epsilon$ bounds the failure probability of one arm in (6). The factor two pays for the two outcomes in (7). There is no normalization by the success probability.

### Replacing both complete cuts

Now take the two inward arms from $-k,k$ toward zero on the arc containing $A$. Include their marks and, **only if either fails**, the complete pair $B$. Call the result $\widehat E$. At large $n$ these two arms and $A$ are disjoint. If both succeed, their kernels each split into two endpoint factors. At fixed marks and records this separates the interior containing $\widehat A$ from the endpoint pair $B$. On failure $B$ is already given. Hence
$$
             \widehat A\ \longrightarrow\ \widehat E\
                            \longrightarrow\ B
$$
is a Markov chain for the ordinary augmented law. The extra arms can be integrated out before (7), so their introduction leaves (9) unchanged. By monotonicity $\mathcal P(\widehat A,\widehat E)\le\mathcal P(\widehat A,B)$.

Replace the three marks by fixed successes and the fallback by a fixed empty symbol. This changes the joint law by at most $3\epsilon$ in total variation by coupling. Its new $\mathcal P$ is exactly that of $(A,E)$. Thus
$$
       \mathcal P(A,E)\le z(2T)/Z^2+2\epsilon+4\sqrt{6\epsilon}.
$$
For $0<u\le1$ one has $z(2T)\le1+u^2$, and $2u/(1+u)^2$ increases to $1/2$ on this interval. For $u\ge1$ use $z(2T)\le Z$ and $1-1/Z\ge1/2$. This proves (2).

The sharpness of the abstract comparisons can be tested by a two-state diagonal transfer with eigenvalues $1,a^{1/T}$ and exact records of a central state. Take $0<a<1$. The two thermal probabilities are $1/(1+a),a/(1+a)$. The ordinary diagonal law gives $\mathcal P=(1+a^2)/(1+a)^2$. The two square roots of the first-arm variances are $\sqrt a$ and $1/\sqrt a$, so the first line of (1) is attained as well. Strictly positive examples approaching these values use a vanishing positive off-diagonal at the single tick, symmetric transfer and Perron renormalization. With full interior slice records all arc kernels split exactly, and (3) is continuous at the stated diagonal example on the two positive-mass arms. This is a check on a transfer inference, without any assertion that the two-state law occurs in four dimensions.

## 6. Vanishing contributions in the actual Wilson law

Three parts of the new upper-bound problem can be eliminated or estimated directly. These estimates do not use a bound on $z(T)$.

### Tree variables

Each wall observation is made on a link graph. The three arms have disjoint vertex sets. Their joint marginal is invariant under independent vertex gauges on all three graphs, by extending these gauges to the original lattice. In each graph choose a spanning forest, using all the time-link chains of the open strip first and extending along the spatial walls. Root each tree. Transform the remaining links into the gauges that make the forest links the identity. Keep the original forest links as auxiliary coordinates. This coordinate change preserves product Haar by conditioning on the forest, since each other link undergoes an isometry depending only on the forest.

In these coordinates the marginal density is independent of every original forest link by gauge invariance. The auxiliary variables are therefore independent Haar factors on each side of the joint law. They have zero cost in $\mathcal D$, by the formula in §5. In particular **all wall time links** can be omitted once the spatial links have been transported. Omitting them before transport would be a different experiment.

### A bound on unresolved precision

For the remaining records use the same letters $A,E$, and let $N_*$ be their total link count. It is at most $C n^3(h_0+1)/R$. Partition every $S^3$ into cells of diameter $O(\delta)$ with a Haar Poincaré constant at most $C\delta^2$ on each cell. One construction radially projects the eight faces of the unit four-cube centered at the origin, subdividing each face into equal cubes of side comparable to $\delta$. On each face the metric and volume distortions are bounded above and below. Boundaries have Haar measure zero. The one-cell estimate follows from the interval inequality by tensorization and bounded coordinate distortion. The product of any such cells has the same Poincaré bound with the sum of squared gradients.

Write $f=\sqrt{p(A,E)}$ relative to product Haar. For each observed link $e$,
$$
                  \int |D_e f|^2\le \frac{9b}{2}.                   \tag{10}
$$
In the full Wilson law the log-density score at an original link is $b\nabla_x(x\cdot H)$ with $H$ the sum of six staples and $x\in S^3$. Since $\Delta_x(x\cdot H)=-3x\cdot H$, integration by parts gives score second moment $3b\mathbb E_0(x\cdot H)\le18b$. For a marginal the log-density score is a conditional expectation of the full score. Jensen and the factor $1/4$ for the square root prove (10). For a nontree link, with the forest fixed the coordinate change is an isometry on that link alone, so (10) survives the tree reduction.

Denote cell labels by $A_\delta,E_\delta$. With $P$ the projection onto product-cell constants in reference Haar,
$$
           \|f-P f\|_2^2\le C b N_*\delta^2 .
$$
Replacing each label by independent uniform sampling within its cell gives square-root kernel $g=\sqrt{P f^2}$, with unchanged discrete purity. We have $\|f-g\|_2^2\le2\|f-P f\|_2^2$, since $0\le P f\le g$ and $\int f g=\int(P f)g\ge\int(P f)^2$. Consequently
$$
      0\le\mathcal D(A,E)-\mathcal D(A_\delta,E_\delta)
                        \le C\delta\sqrt{b N_*}.                    \tag{11}
$$
Use the symmetric processing inequality and the Schatten norm bound from §5. Taking $\delta=n^{-3/2-\gamma}$ for any fixed $\gamma>0$ makes this error $O(n^{-\gamma+o(1)})$. Thus (2) suffices with **finite labels** at this resolution. Their number still grows rapidly with the mesh.

### A direct budget for the final martingale increments

Put $\psi_e=\sqrt{d\pi_e/dA_{\rm Haar}}$ and $\Phi_e=\psi_e\otimes\psi_e$. These are Hilbert-space unit vectors and
$$
   \mathcal D(A,E)=1-\|\mathbb E_0\Phi_E\|^2
       =\sum_i \mathbb E_0
       \left\|\mathbb E_0[\Phi_E\mid\mathcal F_i]
              -\mathbb E_0[\Phi_E\mid\mathcal F_{i-1}]\right\|^2       \tag{12}
$$
for any nested exposure from the trivial field to the full record $E$. In particular one may expose each of the two strips by spatial boxes and successive cell refinements. No density ratios occur in the increments. The second equality is orthogonality, with $L^2$ convergence if an infinite sequence of refinements generates the record.

Once all of $E_\delta$ is exposed, **the sum of all remaining increments** is at most $C b N_E\delta^2$ where $N_E$ counts only its nontree links. To see this, on a product cell $J$ of $E$ put $f_e=f(\cdot,e)$ and let $v$ be the unit vector in the direction of its reference-Haar cell mean $\bar f_J$. For each cell,
$$
 \int_J\|\Phi_e-v\otimes v\|^2 \,d\Pr_E(e)
   =2\int_J\big(\|f_e\|^2-|\langle f_e,v\rangle|^2\big)\,de
   \le 2\int_J\|f_e-\bar f_J\|^2\,de .
$$
Use (10) and the product-cell Poincaré estimate in $E$ alone, then the optimality of conditional expectation. The bound concerns the exact continuous posterior of $A$ and is independent of its dimension.

At the first threshold in §1, (11)–(12) still require control of the coarser dependence between separated wall strips to less than $.21908614$ in the limit. The tail bound gives no such control. In particular small single-link conditional fluctuations or a successful cut inside each spatial box do not establish the remaining collective estimate.

## 7. Comparison audit

For the half-ring claim the factorization of a successful first arm is enough. Equations (3)–(5) give a direct proof without the two-arm compression trace in the report. The success marginal there is important. Weighting the numerator by two acceptances while keeping the unrestricted central marginal in the compressed Hilbert space would change the denominator in its (6). The report keeps the restricted marginal. Its passage from (9) to (11) uses only arm symmetry, the union bound and minimization of $w^2j+2c(1-w)$, yielding the displayed piecewise function. Its (32) is the conditional variance identity only when $B$ is averaged **independently** of the record exposure, which is how the report states it. I found no defect in these half-ring steps. The odd-sector and growing-insertion claims are separate and are not used here.

The constants are checked by substituting the three rational $a$ values into $2\sqrt a/(1+a)$ and $2a/(1+a)^2$. No numerical sampling of an equilibrium Wilson field enters. The ordinary finite-size-to-physical passage and the needed smallness at actual Wilson couplings remain additional problems.
