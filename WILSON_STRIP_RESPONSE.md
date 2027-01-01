# A squared response of two bounded link predictions on the sampled Wilson field

30 December 2026 (New York) · Proof for review · [Pressure consequence](WILSON_CUBE_MEAN.md#6-information-and-a-bounded-version-of-the-test) · [One radial comparison](WILSON_SLICE_REVEAL.md) · [Finite controls](scripts/check_wilson_strip_response.py) · [Record](data/wilson_strip_response.json)

## 1. The two-link quantity

Let $Y$ be the actual level-zero field generated from a finer Wilson sample. Use the [last prediction and noise step](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md#2-how-the-four-observations-can-be-sampled). Write $X_i\in S^3$ for the unit quaternion predicted at link $i$ before the last independent noise. Retain all shared site and edge tags. Given the entire list of predictions, the output links are independent with densities
$$
       \frac{\exp(\kappa\,v\cdot X_i)}{w(\kappa)},\qquad
       w(t)=\int_{S^3}\exp(t\,v\cdot a)\,d\sigma(v),\quad |a|=1,
$$
relative to probability Haar $\sigma$. We assume this final channel with a common $\kappa>0$. This is the [penalty rule](tmp/ym-20261028-upstream/submissions/openai-20261028/submission/YM/RG/Block.lean) for the fundamental $SU(2)$ [price](tmp/ym-20261028-upstream/submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean) $1-\operatorname{Re}(vX_i^{-1})$, with the penalty coefficient included in $\kappa$. The identities below hold for **any joint distribution of the predictions** with this output rule. All additional Wilson estimates in §§4–6 require the stated history assumptions.

Take disjoint strips $A,C$, order the links within each, and use the ordinary joint law. For $i\in A,j\in C$, keep the outputs strictly preceding $i$ in $A$ and $j$ in $C$. In addition read the two active predictions through independent spherical channels at strengths $r,t\in(0,\kappa)$ instead of the final strength. Call the resulting record $D_{ij}^{r,t}$. It includes both prefixes. Define
$$
 \begin{aligned}
 k_\kappa(r)&=r^3 w(r)^2\int_r^\kappa\frac{dv}{v^3 w(v)^2},&
 K&=\int_0^\kappa k_\kappa(r)\,dr
        =\frac{\kappa w'(\kappa)}{2w(\kappa)}\le\frac{\kappa}{2}.
 \end{aligned}
$$
Independently draw $r,t$ from density $k_\kappa/K$ and include them in the record $D_{ij}$. For vectors the covariance below is the $4$ by $4$ matrix of conditional scalar covariances, and $\|\cdot\|_F^2$ sums the squares of all sixteen entries. Then
$$
 \boxed{\displaystyle
       I(Y_A;Y_C)
         =2K^2\sum_{i\in A,j\in C}
           \mathbb E\big\|\operatorname{Cov}(X_i,X_j\mid D_{ij})\big\|_F^2 .}
                                                                    \tag{1}
$$
This uses nats. Records for distinct pairs may be generated separately. The two prefixes in a given pair must be sampled jointly. Conditional covariances cannot in general be replaced by unconditional two-link correlations. Section 4 replaces both predictions by local bounded functions of $Y$ with vanishing total error, under V14. Section 5 identifies a sufficient estimate on the remaining sum and a one-sided alternative.

## 2. The radial calculation

For smooth $F$ on the closed radius-$\kappa$ ball in $\mathbb R^4$ let $\overline F(r)=\int F(rv)\,d\sigma(v)$. The radial mean satisfies $\overline{\Delta F}=\overline F''+(3/r)\overline F'$, and $w''+3w'/r=w$ since the signal has unit length. Differentiating $r^3 w^2(\overline F/w)'$ and integrating twice gives
$$
 \frac{\overline F(\kappa)}{w(\kappa)}-F(0)
        =\int_0^\kappa k_\kappa(r)
                   \frac{\overline{(\Delta-1)F}(r)}{w(r)}\,dr .     \tag{2}
$$
There is zero initial flux at 0. The kernel is $O(r)$ there by continuity and $w(0)=1$. Apply (2) to $F(y)=(a\cdot y)\exp(a\cdot y)$. Its image under $\Delta-1$ is $2\exp(a\cdot y)$ and its spherical average is $r w'(r)$. This proves the formula for $K$, including the upper bound since $w'\le w$.

Fix a pair and condition on its two prefixes, taking expectations under that conditional law. For $y,z\in\mathbb R^4$ put
$$
    Z(y,z)=\mathbb E e^{y\cdot X_i+z\cdot X_j},\qquad F=Z\log Z.
$$
The two output directions at strengths $r,t$ have joint density $Z(rv,tu)/(w(r)w(t))$. Let $G(r,t)$ be the angular average of $F(rv,tu)$ divided by $w(r)w(t)$. The conditional information between the two full-strength outputs is
$$
   G(\kappa,\kappa)-G(\kappa,0)-G(0,\kappa)+G(0,0).
$$
Indeed the two marginal densities use $Z(y,0)$ and $Z(0,z)$, and the terms in $\log w$ cancel. Define $\mathcal L_y=\Delta_y-1$ and likewise $\mathcal L_z$. Since $\mathcal L_y Z=\mathcal L_z Z=0$,
$$
 \begin{aligned}
  \mathcal L_y F &= Z\,|\nabla_y\log Z|^2,\\
  \mathcal L_z\mathcal L_y F
      &=2Z\,\|\nabla_z\nabla_y\log Z\|_F^2 .
 \end{aligned}                                                       \tag{3}
$$
For the second line each $b=\partial_{y_a} Z$ obeys $\Delta_z b=b$. Expand $\mathcal L_z(b^2/Z)$ to get $2Z|\nabla_z(b/Z)|^2$. The mixed Hessian in (3) is the conditional covariance of $X_i,X_j$ given the prefixes and the two weakened reports. All derivatives pass under the integral by compactness. Apply (2) separately in $y,z$ to obtain the summand in (1). Finally average over prefixes and use the two chain rules
$$
 I(Y_A;Y_C)=\sum_{i,j}
   I(Y_i;Y_j\mid Y_{A,<i},Y_{C,<j}).
$$
This proves (1) with its factor two. It works for every choice of the two orders. For a random-order form, give every link an independent uniform priority in $[0,1]$ and condition on the priority of each active link. Given these two numbers, each prefix is an independent Bernoulli mask on its side with that inclusion probability. Include the masks in the record. Integrating the two probabilities uniformly gives the same identity because the priorities are independent of the field.

There is a shorter identity. Let $D_i$ contain only the prefix $Y_{A,<i}$, the sampled strength $r$ and the report of $X_i$ at strength $r$. Then
$$
 \boxed{\displaystyle
 I(Y_A;Y_C)=K\sum_{i\in A}
  \mathbb E\left|\mathbb E[X_i\mid D_i,Y_C]
                    -\mathbb E[X_i\mid D_i]\right|^2 .}            \tag{4}
$$
To see this, condition on the first prefix. Apply (2) to $Z(y)\log Z(y)$ with and without the further observation $Y_C$, where $Z(y)$ is the corresponding conditional mean of $\exp(y\cdot X_i)$. Subtract the two identities with the extra observation averaged. On the left the $\log w$ terms cancel to give the conditional mutual information. On the right use the first line of (3) and the projection identity for the difference of two mean squares under nested conditioning. Sum over $i$. The contribution from one strip now uses four real coordinates per link, with a factor at most $\kappa/2$.

## 3. Weaken just the report, leaving the original law intact

It is useful to generate the weaker reports from the actual outputs $Y_i,Y_j$ using extra independent randomness. In particular the original field and tags then retain their exact joint law. Here is a construction at any fixed $0\le r\le\kappa$.

On functions of the form $v\mapsto \exp(\kappa v\cdot a)/w(\kappa)$, $a\in S^3$, prescribe the linear output $u\mapsto \exp(r u\cdot a)/w(r)$. This rule is positive, well defined and contractive in the supremum norm on their span. In fact, the functions before dividing by $w$ extend from $\kappa v$ to $y$ on the ball as solutions to $(\Delta-1)F=0$. Compare a linear combination to constant multiples of the positive radial solution $w(|y|)$ by the maximum principle. A violation of an upper comparison would give a positive interior maximum of a solution. The same argument gives the lower comparison. Constants can be included with the extension $w(|y|)$.

The span is dense in continuous functions. A signed measure $\lambda$ annihilating the span has
$$
  0=\iint e^{\kappa v\cdot a}\,d\lambda(v)d\lambda(a)
       =\sum_{m\ge0}\frac{\kappa^m}{m!}
                   \left\|\int v^{\otimes m}d\lambda(v)\right\|^2 .
$$
Hence it annihilates all polynomials, which separate points and are dense. The positive contraction therefore extends to continuous functions and preserves constants. Its kernel $P_r(u,dv)$ is a probability kernel by representation of positive functionals. It is weakly continuous jointly in $(r,u)$ by uniform approximation. Haar is stationary since angular integration of the output and input agrees on every generating function.

Disintegrate $d\sigma(u)P_r(u,dv)$ in the other direction, obtaining a kernel from $v$ to $u$ with input marginal $\sigma$. One can disintegrate with the radius included for the sampled $r$. Under the full-strength channel given any $a$, weighting the joint law by $\exp(\kappa v\cdot a)/w(\kappa)$ gives exactly the prescribed output density in $u$. This proves the required independent postprocessing. Only conditional distributions under the actual experiment are used below.

## 4. Removing the conditional interaction that V14 already controls

Use the [local sampling estimate V14 with tags](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#2-local-conditional-sampling) at the last step, its fixed calendar, uniformly bounded $\kappa$ and the fixed read radius of each prediction. Take $P$ large, with the two strips of width $O(\log P)$ centered at times $0,P/4$ on the physical cube. Let
$$
  m_i(Y)=\mathbb E[X_i\mid Y],\qquad
  b_i(Y)=\mathbb E[X_i\mid Y|_{B_R(i)}],\qquad R=C_0\log(2P)
$$
using the four-dimensional circular maximum distance of link starting points. These vectors have norm at most one. With $C_0$ sufficiently large,
$$
 \mathbb E|m_i-b_i|\le P^{-130},\qquad
 \mathbb E\|\operatorname{Cov}(X_i,X_j\mid Y)\|_F
                            \le C e^{-cP}\quad(i\in A,j\in C).      \tag{5}
$$
Indeed the first part uses V14 for the fixed tagged input patch of $X_i$, with buffer a fixed fraction of $R$. Enlarge the conditioning region to the full ball using contraction of conditional expectation and a factor two in the error. For the second take both input patches with buffer a sufficiently small fraction of $P$. V14 bounds the mean TV of the conditional joint law from the product of local conditional laws. Marginalizing and using the triangle inequality costs at most a factor three for the product of the true conditional marginals. All scalar coordinates and their products have modulus at most one. The logarithmic radius and constants can depend on fixed calendar data.

Use the reports from §3. Since the record is generated from $Y$ and fresh randomness, total conditional covariance gives
$$
 \begin{aligned}
 \operatorname{Cov}(X_i,X_j\mid D_{ij})={}&
   \mathbb E[\operatorname{Cov}(X_i,X_j\mid Y)\mid D_{ij}]\\
 &+\operatorname{Cov}(m_i(Y),m_j(Y)\mid D_{ij}).
 \end{aligned}                                                       \tag{6}
$$
The first term has exponentially small mean norm by (5), uniformly over the orders. Replacing $m_i,m_j$ by $b_i,b_j$ in the second costs at most $4P^{-130}$ in mean Frobenius norm, by expanding the products and then averaging. Each conditional covariance in the comparison has Frobenius norm at most one by Cauchy applied to centered unit-ball vectors. The absolute difference of squared norms is therefore at most twice the norm of the matrix difference. The same projection contraction works for (4), where both conditioned vectors have norm at most one. Thus, defining
$$
 \begin{aligned}
 J_2(P)&=\sum_{i\in A,j\in C}
       \mathbb E\|\operatorname{Cov}(b_i,b_j\mid D_{ij})\|_F^2,\\
 g_i&=\mathbb E[b_i\mid D_i,Y_C]-\mathbb E[b_i\mid D_i],\qquad
 J_1(P)=\sum_{i\in A}\mathbb E|g_i|^2 ,
 \end{aligned}
$$
we obtain
$$
 \boxed{\displaystyle
   |I(Y_A;Y_C)-2K^2 J_2(P)|+|I(Y_A;Y_C)-K J_1(P)|=O(P^{-100}).}    \tag{7}
$$
Even the crude count $16P^8$ covers all link pairs. These are uniform estimates before removing the mesh at each fixed sufficiently large $P$.

The distinction between conditioning on **all** of $Y$ and on $D_{ij}$ matters. A common hidden sign predicted by both links and accurately read by many other outputs can have arbitrarily small posterior variance given all the outputs, yet appreciable posterior variance before the other outputs are read. For example with equal prior on $\pm1$, repeat that sign times a fixed unit quaternion independently through the spherical channel. The mean projection of each output along that direction, given the sign, is the sign times $w'(\kappa)/w(\kappa)>0$ in magnitude. The empirical mean recovers the sign in the limit. Any two finite-strength reports have strictly positive conditional variance of the sign. This example concerns the inference step only. The second term in (6) requires a distinct estimate on the Wilson law.

**An exact gauge cancellation.** Assume gauge covariance of the sampled law, with the output vertex gauges acting independently. Order a spanning forest first in each strip, on the graph of its links. Suppose the next edge $i$ joins two different trees in the first strip. A common vertex rotation on a component in a frame transported along its tree fixes every earlier output. The rotation can be chosen arbitrarily at the endpoint of $i$, acting by arbitrary one-sided multiplication on $Y_i$. It fixes the entire second strip because the vertex sets are disjoint. Thus $Y_i$ is Haar conditional on its prefix and all of $Y_C$, and the same holds conditional on the prefix alone. Formally, conditional invariance for almost every prefix follows by disintegrating the invariant joint law over the prefix orbits, using Haar on each compact stabilizer. Equivalently the gauge group acts transitively on the forest edge assignments including $i$, so their joint law at fixed $Y_C$ is product Haar. Every term of (1) involving this $i$ vanishes, by the chain rule and nonnegativity. The same holds on the second side. One may omit all these indices from $J_2$ in (7), retaining the forest outputs in the later prefixes. One may similarly omit the first forest from $J_1$. This removes the pure gauge observations and leaves all the cycle-closing ones.

## 5. A quantitative target for the remaining local responses

Use the physical and analytic hypotheses of [the log-size mean](WILSON_CUBE_MEAN.md#1-a-bounded-test-across-physical-sizes), including coefficient matching, and the complete-slice [information comparison V27](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/information.md#4-iteration-and-a-bound-on-the-trace). Take admissible physical sizes $P_i$ with steps $h_i=\log(P_{i+1}/P_i)\to0$, for example a fixed arithmetic progression of allowed periods. Mesh limits are first at each fixed size. Choose the strips wide enough for V27 with separation parameter $C_1\log(2P)$ so the information error tends to zero. For $F$ write $\underline F(P)$ for its mesh lower limit on the common extraction and $\langle\cdot\rangle_n$ for the weighted average in §1 of that argument.

If the selected theory is gapless under these hypotheses, then (7) and [the quarter-period information obstruction (14)](WILSON_CUBE_MEAN.md#8-stronger-mean-bounds-from-the-individual-thermal-weights) give
$$
 \boxed{\displaystyle
   \liminf_n \left\langle \underline{\,2K^2J_2\,}\right\rangle_n
        \ge .01115,\qquad
   \liminf_n \left\langle \underline{\,KJ_1\,}\right\rangle_n
        \ge .01115.}                                    \tag{8}
$$
Here the factor $K$ stays inside the mesh limit if the strength varies with the mesh. **Either strict violation suffices for a positive gap** with these assumptions. One can use upper bounds $\kappa^2/2,\kappa/2$ in place of $2K^2,K$ when proving a sufficient condition.

For example, sample $i,j$ independently uniformly on their respective strips and take the actual joint prefixes and weakened reports. For fixed $\kappa$, a sufficient estimate is a mean squared conditional covariance of the two bounded local vectors of order $o(P^{-6}/\log^2(2P))$ across late admissible sizes, since $|A||C|=O(P^6\log^2(2P))$. This estimate is **open**. The exponentially small contribution already bounded in (5) cannot establish it by itself.

## 6. A slow-mode test without a density factor in the threshold

Use additionally the [level-zero heat bath assumptions](WILSON_CUBE_CHANNELS.md#1-test-on-the-actual-law), including its averaged locality (6). For each $i$, keep $D_i$ fixed in the augmented experiment of §3. The predecessors are pinned. **The active link remains free**, subject to its weakened report. Let $L_i$ be the positive generator of the heat bath on all free original links at rate one per link, with their actual conditional laws given the other links and $D_i$. Put
$$
   \lambda=K_0 \log^8(2P)/P^2,\qquad
   \mathcal R(P)=\sum_{i\in A}
      \|\mathbf 1_{(0,\lambda]}(L_i)b_i\|_2^2 .
$$
The norm includes the law of $D_i$ and the four coordinates. For a sufficiently large constant $K_0$ the second necessary inequality in (8) holds with $J_1$ replaced by $\mathcal R$. The conditional density ratio bound enters the propagation constants. The multiplier of the slow weight in (8) is just $K$.

Here are details for this change of generator. For fixed $D_i$, the law of the free variables is equivalent to the product reference with the active Haar factor replaced by its conditional law given the report under a Haar input. This follows by disintegrating the positive field density against that product reference and the same extra randomness. Thus the null projection is conditioning on $D_i$, by taking the intersection of the kernels of the free coordinate projections. Call it $E_i$. The free one-link update at a link $l\ne i$ is unchanged because the report uses only $Y_i$.

For two distinct free links choose one of them, $l$, different from $i$, and call the other $m$. Condition on all the remaining links and $D_i$. As in [the averaged locality proof](WILSON_CUBE_CHANNELS.md#3-exponential-locality-on-average), squared maximal correlation is bounded by the squared Hilbert–Schmidt norm of the centered joint density relative to the product of conditional marginals. Let $f_l$ be the original Haar density of $Y_l$ given the other links. The conditional law of $Y_l$ before observing $Y_m$ still has density at least $1/M$. After averaging, the squared correlation is therefore bounded by
$$
 M\left\|f_l-\mathbb E[f_l\mid Y_{\{l,m\}^c},D_i]\right\|_2^2
 \ \le\ M\left\|f_l-\mathbb E[f_l\mid Y_{\{l,m\}^c}]\right\|_2^2.
$$
This also works when $m=i$, by integrating against the actual conditional marginal of $Y_m$. The final expression decays exponentially in the distance by the original local approximation for $f_l$. The output field still has its original law after averaging over the report.

Consequently [the weighted heat estimate (7)–(9)](WILSON_CUBE_CHANNELS.md#4-propagation-with-any-fixed-subset-omitted-from-the-generator) applies with $F=b_i$ of norm at most one, supported in the specified ball. The reading $g_i$ uses only $D_i$ and the other strip. Its free derivatives vanish outside $C$, and $E_i g_i=0$. The separation is at least $P/5$ eventually. Choose the time weight parameter $1024\log(2P)/P$, then the distance cutoff constant sufficiently large, and $t=cP^2/\log^7(2P)$ with $c>0$ sufficiently small. The averaged bound just proved controls the distant terms since the evolved observable stays bounded. This gives
$$
 \left|\langle b_i-\exp(-tL_i)b_i,g_i\rangle\right|
          \le O(P^{-55})\|g_i\|_2,\qquad
 \langle b_i,g_i\rangle=\|g_i\|_2^2 .
$$
Use Cauchy after dropping the null component, square and sum. Choose $K_0$ so that $e^{-2t\lambda}\le P^{-60}$. Hence $J_1\le\mathcal R+O(P^{-40})$, proving the claim. The generator and the four-coordinate observable here differ from those in the earlier one-link density test. This comparison gives no estimate of the slow projection itself.

## 7. Checks

The [quadrature](scripts/check_wilson_strip_response.py) uses five joint tables on a pair of opposite quaternion directions, including independent and rare shared labels, at four channel strengths. It compares direct mutual information, the one-sided prediction formula and the squared covariance formula. The 40-node calculation agrees to absolute tolerance $2\cdot10^{-11}$ and is compared against 24 nodes. It also checks 36 combinations of prefix orders and discrete joint tables, including parity dependence. These are numerical controls, independent of the analytic derivation. The [Lean file](UnifiedTheory/Audit/WilsonCubeMean.lean) checks the prefix sum, Hessian algebra, projection identity and other scalar deductions. It does not construct the conditional laws or prove the physical assumptions.
