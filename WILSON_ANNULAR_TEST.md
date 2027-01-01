# A fixed-strength estimate for the local Wilson posterior and its propagation

31 December 2026 · Proof for review · [Posterior worker §§5–6](wilson_swarm/results/posterior-20261231T150009600512Z.md) · [Observation](WILSON_POSTERIOR_RESPONSE.md) · [Patches](WILSON_POSTERIOR_PATCHES.md) · [Checks](scripts/check_wilson_annular_test.py) · [Record](data/wilson_annular_test.json)

## 1. Results and scope

Use the ordinary isotropic four-dimensional periodic $SU(2)$ Wilson law with time period $N$, spatial periods $2N$, $S=(2N)^3$, all sectors, $b\asymp\log N$ in half-trace units. Let $Z_e=X_e+Y_e$ on one step, with $Y$ put in the lower cut's temporal frame. Observe $H_e=\sqrt{s_e}Z_e+G_e$, with independent standard real four-dimensional Gaussian noises. For any spatial edge $e$ let $E_{e,R}$ be the raw exterior of a box on the step of spatial radius $R$ about its root and time range $[-R,R+1]$, taking as interior the links with both endpoints in the box. Write
$$
 q_{e,R}=\mathbb E\|\mathbb E[Z_e\mid H,E_{e,R}]-\mathbb E[Z_e\mid H]\|^2 .
$$
Equal strengths give the worker's $q_R(s)$ by symmetry. I obtain the following estimates at **fixed positive strengths**, uniformly for deterministic arrays $0\le s_e\le s_0=.068$,
$$
 \boxed{\displaystyle q_{e,R}\le C b^{-2}+C e^{-cR},
                  \qquad 8\le R\le N/8 .}                         \tag{1}
$$
This improves the worker's equation (17), which gave $C b^{-2}\log^{14}(2+b)$ at radius $C\log(2+b)$ for $s\le .058$. It also gives an estimate for arbitrary gauge-invariant Hilbert features $F$ of the full field with $\|F\|\le1$. For a deterministic list $A$ of slots, even in the presence of **all** weak observations outside the list,
$$
 \boxed{\displaystyle
 \mathbb E\|\mathbb E[F\mid H]-\mathbb E[F\mid H_{A^c}]\|^2
             \le C b^{-2}\sum_{e\in A} s_e .}                    \tag{2}
$$
The bound holds for $I(F;H_A\mid H_{A^c})$ as well, and for this information bound the restriction on the norm of $F$ is unnecessary. Thus any $o(b^2)$ slots can be added at fixed strength with vanishing collective gain. Equations (1) and (2) use the ordinary finite Wilson face bound. They do not require a spectral gap, short pressure or the opposite-slab assumption.

The main point is a local expansion in §5. After removing the part predictable from $H$ alone, the contributions from neighborhoods of radius $k$ have $L^2$ norm bounded by $C b^{-1} e^{-c k}$. The gain in $b$ uses conjugation symmetry and a second derivative along local changes of link matrices. Interpolation retains exponential decay in $k$. The influence of distant gauge frames is bounded by a shortest-open-path count. The constants in the decay can be small.

For the whole observed step, (2) still has a factor of order $S$. Section 6 reduces a sufficient fixed-strength bound to transmission of these local functions of the field through **gauge-invariant information** in the posterior. This transmission has not been bounded at the needed rate. Section 7 quantifies the remaining loss. No complete fixed-strength interval of vanishing prediction for the whole slice or mass gap follows here.

## 2. A comparison with independent bond percolation

Let $\|\xi\|\le2$ and let $G$ be standard Gaussian independent of the pair $(D,\xi)$, with $D$ any auxiliary variable. For $0\le s\le s_0$ the channel satisfies
$$
 I(D;\sqrt s\,\xi+G)\le p\, I(D;\xi),\qquad p=219/1000 .
$$
The same inequality holds conditionally when the noise is standard Gaussian independent of this pair given the conditioning data.

To see this first consider the fraction of variance explained for a centered scalar input test. One may reveal an auxiliary random pair of inputs so the test still has mean zero given the pair. For a nonzero test $f$ and input law $\pi$, put $a=\int f_+d\pi=\int f_-d\pi$. On the positive and negative input regions use the measure $(f(x)-f(y))d\pi(x)d\pi(y)/a$. Given $x,y$, draw $x$ with probability $-f(y)/(f(x)-f(y))$ and $y$ otherwise. This recovers the original law on these two regions and keeps the test centered. Add the zero region separately. Thus the worst binary comparison suffices.

For two output densities $P_1,P_2$ with mixing weight $\theta$, the unexplained fraction of variance is $\int P_1 P_2/(\theta P_1+(1-\theta)P_2)$. With equal-covariance Gaussian locations this is convex and symmetric in $\theta$, so its minimum is at $1/2$. Translate and rotate the two locations to $\pm a$ on one axis, with $|a|\le 2\sqrt{s}$. The fraction there is $e^{-a^2/2}\mathbb E\operatorname{sech}(aG_1)$ by Gaussian integration. This decreases in $|a|$. With $r=4s_0$ and $X=\sqrt r\,G_1$ one has
$$
 1-e^{-r/2}\mathbb E\operatorname{sech}(X)
                  \le .218819 < p.                                \tag{3}
$$
For the explicit bound, $0\le v=1-e^{-X^2/2}\cosh X<1$ by the exponential series. Replace $\operatorname{sech}(X)$ from below by $e^{-X^2/2}(1+v+v^2)$. Its expectation is
$$
 \sum_{j=0}^2(-1)^j\binom{3}{j+1}
     \frac{2^{-j}}{\sqrt{1+(j+1)r}}
       \sum_{l=0}^j \binom jl
             \exp\left(\frac{(j-2l)^2 r}{2(1+(j+1)r)}\right).
$$
The checker bounds this expression by rational intervals.

For a channel $K$ this variance contraction implies $D(PK\Vert QK)\le p D(P\Vert Q)$ for arbitrary priors. Indeed put $\pi_t=tP+(1-t)Q$. The variance contraction on $d(P-Q)/d\pi_t$ bounds the corresponding output quadratic integral by $p$ times the input integral. Integrating against $(1-t)dt$ on $(0,1)$ gives the two divergences by the scalar Taylor formula for $x\log x$ (or by nonnegative integration). Averaging the divergence with the conditional and marginal input laws gives the information assertion.

### A quantitative subcritical bound

On the infinite cubic lattice with independent bond probability $p$ as above, the chance of reaching distance $d$ from a specified vertex is at most $C e^{-c d}$. Here are the details of the finite numerical bound used for this claim.

Independently at each vertex, use a uniform order of the six outgoing steps. If distance $d$ is reached, take a shortest open path to the set of vertices at distance at least $d$ and break ties lexicographically by these orders. A path of $n$ steps has no repeated vertices. All chords, meaning edges between nonconsecutive vertices of the path, must be closed. For its sequence of vertices $v_0,\ldots,v_n$ let $J$ be the number of chords. At a perpendicular turn of two steps from $v_i$ to $v_{i+2}$, the other corner of the square is $w_i=v_i+v_{i+2}-v_{i+1}$. Count this turn unless $i\ge2$ and $w_i=w_{i-2}$, where the same formula defines $w_{i-2}$ even for a straight two-step segment. Write $K$ for the number of counted turns.

When $w_i$ is outside the path, the alternative through $w_i$ must either have a closed edge or lose the ordering at $v_i$. Its probability of passing this test is $t=1-p^2/2$. For the counted turns with $w_i$ off the path these tests are independent of one another and of the path and chord constraints. The starting vertices differ. Two alternatives can share a bond only if their path endpoints overlap and their off-path vertex is the same, exactly the conflict excluded by the counting rule. An alternative reaching the target earlier would give an additional exclusion, which can be dropped for this upper bound.

A counted turn with $w_i$ on the path has at least one chord from $w_i$ to $v_i$ or $v_{i+2}$, since $w_i\ne v_{i+1}$. A given chord can account for at most two such turns. For either endpoint as the path endpoint of a turn, at most one of the two possible turns using it with the same other corner was counted. Thus at most $2J$ counted turns were lost. For a specified simple path the probability of selection is consequently bounded by $p^n(1-p)^J t^{\max(0,K-2J)}$, hence by
$$
                 p^n u^J t^K,\qquad u=(1-p)/t^2<1 .                \tag{4}
$$

Use the last eight steps as the state, up to signed permutations of the axes. For each of the six possible next steps allow it if the new vertex misses the nine vertices of this suffix. Give it weight $p u^j t^k$, where $j$ counts contacts of the new vertex with the preceding suffix vertices except its immediate predecessor, and $k$ indicates the counted turn just completed. With signed directions $a_0,a_1,\ldots$, equality of the other corners at $i,i-2$ is exactly $a_{i+1}=-a_{i-2}$. Drop the first step and recanonicalize. Let $T$ be the matrix summing these weights. It ignores older self-intersections and older chords, increasing the path bound. The finitely many initial steps cost a fixed factor. Every longer path in (4) appears in this sum with at least its weight, since all six directions are tried even if their successor shapes coincide.

There are 8453 states and 40382 directed extensions. [The finite check](scripts/check_wilson_annular_test.py) constructs a positive vector $x$ with $Tx\le .997 x$. In detail, multiply each entry weight by $10^{15}$ and round **up**, use these integers to iterate $T$ from the constant $10^{15}$ with upward rounding after rescaling, and compare the twentieth multiplication against its positive input using exact integer ratios. The largest ratio before the last vector rounding is less than $.996462$. Hence $T^j\mathbf1\le C(.997)^j\mathbf1$. Summing over $n\ge d$ proves the asserted exponential bound without using an assumed infinite-volume critical probability.

## 3. Exposing gauge frames at fixed field

Introduce fresh independent Haar frames $g_x$ at the first cut and apply them to an unrotated field $U$. Write $z_e(U)$ for the original two-link sum in its temporal frame and $Z_e=g_x z_e(U)g_y^{-1}$ for the rotated version on edge $xy$. The rotated field and observations have the desired law. Every gauge-invariant $F$ is unchanged and can be taken as a function of $U$. We use the actual rotated field in the raw exterior $E_{e,R}$.

Fix a target edge $e$. Let $B_k$ be the spatial cube of maximum distance at most $k$ from its initial vertex. Write $H^k$ for all step observations with both endpoints in $B_k$. For a deterministic array $z$ on these edges set
$$
   m_k(z,H^k)=\mathbb E_g[Z_e\mid H^k,z],\qquad m_0=0,\qquad
   D_k(z,H^k)=m_k(z,H^k)-m_{k-1}(z,H^{k-1}).
$$
These means integrate the frames and use the Gaussian likelihood. The following estimates hold uniformly for **any** deterministic signals $|z_f|\le2$, under the observation law with those signals,
$$
 \begin{aligned}
     \mathbb E |D_k(z,H^k)|^2 &\le C e^{-c k},\\
     \mathbb E\big|\mathbb E[Z_e\mid U,g_{\rm out},H]
                           -m_k(z,H^k)\big|^2 &\le C e^{-c k}.
 \end{aligned}                                                    \tag{5}
$$
In the second line fix $U$, use $z=z(U)$ and let $g_{\rm out}$ include any subset of frames on or beyond the boundary of $B_k$ and no interior frame. Use $1\le k\le N/8$. Both estimates can use the same constants.

For clarity introduce a fresh strength-one reading $A_e=Z_e+G'_e$ with independent noise. The distribution of $A_e$ given any existing information at fixed $U$ is a mixture of Gaussians with location norm at most two. Its centered log moment in a real direction $u$ is at most $5|u|^2/2$ by the bounded-variable inequality and the Gaussian moment. By the entropy inequality, the expected squared change of its conditional mean on adding any record $J$ is at most $10 I(A_e;J\mid\text{existing information},U)$ provided the new record does not use $G'_e$. This is also the squared change for $Z_e$.

Conditional on $U$ and the frames of the boundary of $B_k$, the variables using only frames in $B_k$ and the records exterior to the cube separate. Thus, given $H^k$, the additional information about $A_e$ from the rest of $H$ and the exterior frames is bounded by its information about the boundary frames. For the first line of (5) use the same statement starting from $B_{k-1}$, treating boundedly many small radii by $|m_i|\le2$.

Here are the details of the exploration used in [the worker's §6](wilson_swarm/results/posterior-20261231T150009600512Z.md). At each stage a set $J$ of frame vertices has been reached from the boundary. Hold $U$ fixed, write $W$ for the remaining weak observations except a chosen edge channel $E$ incident on $J$, and let $w$ denote its other endpoint outside $J$. The chain rule gives
$$
 \begin{aligned}
  I(A_e;g_J\mid W,E)
   &\le I(A_e;g_J\mid W)+I(A_e;E\mid W,g_J)\\
   &\le (1-p)I(A_e;g_J\mid W)+p I(A_e;g_{J\cup\{w\}}\mid W).
 \end{aligned}
$$
The second step uses (3) with input the noiseless link signal determined by $g_w$ given $W,g_J,U$, and then data processing from $g_w$. The inequalities are for conditional information averaged over the conditioning variables. No pointwise estimate at prescribed observed values is assumed. The noise is new even if $E$ is on the target edge. An edge with both ends reached can be dropped without enlargement since its output is independent of $A_e$ at fixed reached frames. Thus each frontier edge may be removed with an independent Bernoulli choice of whether its endpoint joins $J$. Stop if either target endpoint is reached, charging a constant since $A_e$ is a bounded Gaussian location channel. If no incident edge remains and the target is missed the information vanishes by independence of the frames. The resulting connection probability is bounded by the infinite cubic percolation estimate of §2 since the cube lifts without wrap and a connecting path from one of the two target endpoints has to reach distance at least $k-1$. This proves (5).

## 4. Retaining the exponential gain during a local change of field

Fix $k$ and gauge the lower spatial links on a spanning tree in $B_k$ to one. Use coordinate paths from the cube center as the tree, taking the axes in a fixed order. Write $x_f,y_f$ for the two unit quaternions of each edge in this gauge, transporting the second cut by the temporal links first. The gauge can depend on the original field since the frame prior is Haar, and the formula for $m_k$ is unaffected by such changes of representatives. Choose imaginary quaternions $\alpha_f,\beta_f$ of norm at most $\pi$ with $x_f=\exp\alpha_f$, $y_f=\exp\beta_f$, and define
$$
 d_k^2=\sum_{f\text{ in }B_k}(|\alpha_f|^2+|\beta_f|^2).
$$
For $j=4,8$ one has
$$
                     \mathbb E_U d_k^j \le C_j(1+k)^{7j/2} b^{-j/2}.       \tag{6}
$$
Indeed the path to the first endpoint followed by a link and the path to the second endpoint have the same lifted displacement. Sorting coordinate letters and cancelling backtracks uses at most $C(1+k)^2$ elementary face interchanges, each with chord cost $|1-U_f|$ after parallel transports. By [the finite face estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound), each such cost has $L^j$ norm at most $C_j/\sqrt b$. The transported second spatial link differs from the first by one additional temporal face chord. Angle is at most $\pi/2$ times chord. Sum the squared bounds over $O((1+k)^3)$ slots by Minkowski. This gives (6).

The following deterministic comparison is the key estimate. Let $\boldsymbol 2$ denote the flat array with all sums equal to twice the identity. For a fixed field with $d_k\le1$, under its own observation law,
$$
 \|D_k(z,H^k)-D_k(\boldsymbol 2,H^k)\|_{L^2(H^k\mid U)}
                      \le C d_k^2 e^{-c' k}.                        \tag{7}
$$
No estimate on a posterior with arbitrary prescribed exterior is needed.

If $d_k=0$ this is immediate. Otherwise vary the two underlying links along the paths $\exp(u\alpha_f/d_k)$, $\exp(u\beta_f/d_k)$ for real $u$, and denote their sums by $z(u)$. Thus the original observation law on the chosen representative is $\nu_{d_k}$, where $\nu_u$ is the law at $z(u)$. Let $D(u)=D_k(z(u),H^k)$ as a function of the same output argument. We work in $L^2(\nu_{d_k})$. For $|u|\le2$,
$$
           \|D(u)\|_2\le C e^{-c_1 k},\qquad
           \|\partial_u^3 D(u)\|_2\le C .                          \tag{8}
$$

For the first bound, the Euclidean norm of the first derivative of the entire signal array $z(u)$ is at most $\sqrt2$. The same bound up to constants holds for the next two derivatives, since the normalized angles have sum of squares one and individual moduli at most one. Conditional on the frames the displacement of the full Gaussian location between any two parameters in $[-2,2]$ is bounded by a constant. Its squared likelihood ratio integral is the exponential of the squared displacement. Integrating over the common frame prior and applying conditional Jensen gives a bounded squared likelihood ratio integral for any pair of the $\nu_u$. Cauchy–Schwarz, $|D(u)|\le4$, and (5) at its own $\nu_u$ give the exponential bound in (8).

For the second bound write $a(u,g)$ for the full Gaussian mean vector and $L$ for the likelihood at fixed frames relative to standard Gaussian measure. The first three derivatives of $\log L$ are
$$
 (H-a)\cdot a',\qquad
 (H-a)\cdot a''-|a'|^2,\qquad
 (H-a)\cdot a'''-3a'\cdot a'' .
$$
All have bounded moments of each fixed order under the joint law at $u$, because $H-a$ is standard Gaussian given the frames and each derivative vector has bounded norm. Thus $L^{(j)}/L$ has these bounds for $j\le3$. Let $p_u=\mathbb E_g L$ and $n_u=\mathbb E_g[Z_e(u,g)L]$. The quotients $p_u^{(j)}/p_u$ and $n_u^{(j)}/p_u$ have the corresponding bounded moments under $\nu_u$ by conditioning and the bounded signal derivatives. Differentiate $n_u=p_u m_k$ up to three times and apply Hölder to the resulting products. This gives bounded fourth moment for the third derivative of $m_k$ under $\nu_u$. The same calculation on the smaller list applies to $m_{k-1}$. The squared likelihood ratio comparison gives the second bound of (8). These finite-dimensional likelihood integrals are smooth. In particular the Taylor estimates below follow also by the pointwise integral remainder and Minkowski.

Conjugating every input link by the same unit quaternion does not change either frame integral, since a common right translation of the Haar frames absorbs the conjugation. At the flat array the tangent vectors of the paths are imaginary. Their simultaneous conjugation average is zero, so the first derivative of each mean there is zero by linearity. In particular $D'(0)=0$.

At each $u\in[0,1]$ the central second difference with step $\delta\le1$ bounds $\|D''(u)\|_2$ by $4 C e^{-c_1 k}/\delta^2+C\delta$, using the third derivative bound in (8). Take $\delta=e^{-c_1 k/3}$. Integrate twice from zero to $d_k$ to prove (7). A comparison of the distributions of the two entire observation arrays without this interpolation would lose the exponential factor in $k$.

## 5. A local expansion and the two fixed-strength bounds

Choose $k_b=\lceil C_0\log(2+b)\rceil$ with $C_0$ a sufficiently large constant. For the target edge define the local readings
$$
 Γ_{e,k}=
 \begin{cases}
 D_k(z(U),H^k)-D_k(\boldsymbol 2,H^k),& k\le k_b,\\
 D_k(z(U),H^k),&k>k_b .
 \end{cases}
$$
For fixed $H$ each is a gauge-invariant function of the field on the indicated step inside $B_k$. The same reading is obtained using the rotated field. Indeed the conditional frame integral absorbs arbitrary vertex frame changes of $z$. Uniformly in $1\le k\le N/8$,
$$
                   \boxed{\quad\mathbb E|Γ_{e,k}|^2\le
                                  C b^{-2} e^{-c_2 k}.\quad}        \tag{9}
$$
For $k\le k_b$ combine (6)–(7) with the bound eight on the difference in the exceptional case $d_k>1$. This costs at most
$$
          C (1+k)^{14} e^{-2c' k}/b^2+C(1+k)^{28}/b^4 .
$$
The second term is at most $C e^{-c_2 k}/b^2$ throughout this range for sufficiently small $c_2>0$, since $k\le C_0\log(2+b)+1$. For larger $k$, (5) suffices by the choice of $C_0$ and a further fixed reduction of $c_2$.

For $K\le N/8$ use
$$
   m_K(z(U),H^K)=m_{\min(K,k_b)}(\boldsymbol 2,H^{\min(K,k_b)})
                                      +\sum_{k=1}^K Γ_{e,k}.         \tag{10}
$$
The first term is known from the output alone. To estimate (1), take $K=\lfloor R/2\rfloor$. Let $g_{\rm out}$ contain every frame on or beyond the boundary of $B_K$. The raw rotated exterior $E_{e,R}$ is measurable from $U,g_{\rm out}$. Indeed, a link incident on a first-cut vertex strictly inside $B_K$ has both endpoints inside the radius-$R$ spacetime box. The other rotated links involve only frames in $g_{\rm out}$. Define
$$
  P T=\mathbb E[T\mid H,E_{e,R}]-\mathbb E[T\mid H],\qquad
  \varepsilon=\mathbb E[Z_e\mid U,g_{\rm out},H]-m_K(z(U),H^K).
$$
The tower property gives $P Z_e=P\varepsilon+\sum_{k=1}^K P Γ_{e,k}$ since $P$ kills the flat term of (10). In particular $m_K$ itself need not be measurable from the exterior and the observations. The difference $P$ of nested projections contracts in $L^2$, so (5) and (9) give
$$
  \sqrt{q_{e,R}}\le C e^{-cK/2}+C b^{-1}\sum_{k=1}^K e^{-c_2 k/2},
$$
which proves (1).

For (2) take $K=\lfloor N/8\rfloor$ and use the same argument with conditioning set $(U,H)$, without any exterior frames. This gives
$$
   \mathbb E\,|\mathbb E[Z_e\mid U,H]-\mathbb E[Z_e\mid H]|^2
                             \le C/b^2,                            \tag{11}
$$
since the exponential remainder is negligible. For a unit gauge-invariant $F$, conditional Cauchy–Schwarz bounds $\mathbb E\|\operatorname{Cov}(F,Z_e\mid H)\|_{\rm HS}^2$ by (11), using $F=F(U)$. Change just the coordinates in $A$ from zero to their final strengths by the path $s_e(\tau)=\tau s_e$ for $0\le\tau\le1$. All other strengths are fixed. The [Gaussian prediction identity](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity) differentiates prediction variance along this path by summing these squared covariances times $s_e$. At zero the slots in $A$ are pure independent noise. Integrating and using the projection identity for the difference of the two actual predictors proves (2). For information, [the entropy identity](WILSON_POSTERIOR_WALLS.md#2-gaussian-information-and-conditional-projections) gives the derivative of $I(U;H)$ as one half the weighted sum of the left sides of (11). The chain rule and data processing prove the information assertion.

In (11) the variable $U$ denotes the field **before** the independent frames. Revealing the actual rotated field would also reveal the frames' action on every target link and invalidate the argument. It is the gauge invariance of $F$ that makes (11) useful for the observation experiment.

## 6. The missing estimate for the entire layer

For this section assume $8\mid N$, take equal strengths $s$ and use the worker's opposite-cut feature $\Psi(X_0)$ with $z(N/4)=O(1)$, $\Delta=\log z(N/2)-\log z(N)$. Let $\Phi=\Psi(X_{R+2})$ when $8\le R\le N/8$. Its cut is exterior to every $E_{e,R}$ box. By the [lag estimate](WILSON_POSTERIOR_PATCHES.md#3-lag-error-and-the-logarithm), the squared error between these two unit features is at most $C\Delta R/N$. The prediction identity, conditional Cauchy–Schwarz with $E_{e,R}$ and projection contraction now give
$$
    V_\Psi(s_0)\le C\Delta R/N+C S\int_0^{s_0} q_R(s)\,ds .         \tag{12}
$$
Indeed $\Phi$ is exterior-measurable for every target edge, so conditional Cauchy–Schwarz gives
$$
 \mathbb E\|\operatorname{Cov}(\Phi,Z_e\mid H)\|_{\rm HS}^2
 \le \mathbb E\|\mathbb E[Z_e\mid H,E_{e,R}]-\mathbb E[Z_e\mid H]\|^2=q_R(s).
$$
This already sums the four real coordinates of **one** edge. Summing over the $3S$ edges gives $V_\Phi(s_0)\le 3S\int_0^{s_0}q_R(s)\,ds$. In (12) the triangle inequality for changing the feature permits the coefficient $6S$ on this integral. No independence among the exterior predictors was used.

There are two ways to see the remaining transmission problem. First put $Q_R=\int_0^{s_0}q_R(s)\,ds$ and take dyadic radii starting at $R_0=\lceil C_3\log(2+b)\rceil$, with $C_3$ sufficiently large. By (1), $Q_{R_0}\le C/b^2$. The integrated squared loss on replacing one wall by the next is exactly $Q_r-Q_{2r}$ by nesting. For the last dyadic radius $R$ at most $N(\log(2+b))^{3/4}/\sqrt b$, the sufficient condition
$$
              \prod_{r=R_0,2R_0,\ldots,R/2} Q_{2r}/Q_r
                       \le C(R_0/R)^3                             \tag{13}
$$
gives $V_\Psi(s_0)\le C(1+\Delta)b^{-1/2}(\log(2+b))^{3/4}$. A zero denominator means the last $Q_R$ vanishes. This asks only for **integrated** contractions, allowing the retained fraction to vary with strength.

Second, one can dispense with exterior propagation of the frame variables entirely. For any reading $T$ define
$$
 {\cal P}_{e,R}T=\mathbb E[T\mid H,E_{e,R}]-\mathbb E[T\mid H].
$$
Define a number in $[0,1]$ for the local readings of (9),
$$
   \eta_k(R)=
    \frac{\sum_e\int_0^{s_0}\mathbb E|{\cal P}_{e,R} Γ_{e,k}|^2\,ds}
         {\sum_e\int_0^{s_0}\mathbb E|Γ_{e,k}-\mathbb E[Γ_{e,k}\mid H]|^2\,ds} ,
$$
with value zero for a zero denominator. It measures propagation from radius $k$ to the exterior of radius $R$ after seeing the weak data. With $K=\lfloor R/2\rfloor$, (5), (9)–(10) and the $L^2$ triangle inequality in field, edge and strength give
$$
 V_\Psi(s_0)\le C\Delta R/N+C S e^{-cR}
          +\frac{C S}{b^2}
                \left(\sum_{k\le K} e^{-c_2 k/2}\sqrt{\eta_k(R)}\right)^2 .   \tag{14}
$$
Unlike a maximal correlation on whole walls, $\eta_k$ only tests those particular local gauge-invariant functions, which include their actual dependence on $H^k$. A sufficient estimate for $R=\lfloor N/\sqrt b\rfloor$ is
$$
         \sum_{k\le K} e^{-c_2 k/2}\sqrt{\eta_k(R)}
                         \le C R^{-3/2}.                            \tag{15}
$$
For example it would be enough to bound each $\eta_k(R)$ by $C(1+k)^A/R^3$ with any fixed finite $A$. Under (15), (14) gives $V_\Psi(s_0)\le C(1+\Delta)/\sqrt b$. The exponential weights come from the frame calculation. They give no decay in $R$ at fixed $k$ by themselves. Neither (13) nor (15) is proved.

### A whole-layer estimate for polynomial predictors

One collective part of the genuine predictor admits an independent bound at fixed strengths and even through $b$. Use the additional signed linear source assumption of [the worker §7](wilson_swarm/results/posterior-20261231T150009600512Z.md) on the **entire spacetime array** of temporal face readings. Let $P_{\le3}$ project in $L^2$ of the actual observation law onto polynomials of total degree at most three. The coefficients can be Hilbert vectors. Then for any $s\ge0$,
$$
 \left\|P_{\le3}\big(\mathbb E[\Psi(X_0)\mid H]-\mathbb E\Psi(X_0)\big)\right\|_2^2
        \le \frac{C s^2(1+\Delta\log^2(2N))}{N}.                   \tag{16}
$$
This part vanishes uniformly through $s=b$ under the stated trace bound.

Here are details of the temporal estimate. Set $F_j=\Psi(X_j)$ and let $W_{e,j}$ denote a temporal face at step $j$. The signed linear source implies that the covariance operator of the full vector $W$ has bounded norm. Indeed clipping extends it to arbitrary coefficients and applying the estimate in the two unit directions bounds each second moment about the deterministic center. By duality, for every Hilbert reading $G$,
$$
 \sum_{j,e}\|\operatorname{Cov}(G,W_{e,j})\|^2
                                          \le C\mathbb E\|G\|^2 .
$$
One applies the scalar estimate to each coordinate and sums. Use a power of two $n$ in $[N/8,N/4]$. For $0\le j<n$ write $F_j$ as $F_0$ plus its dyadic increments. At level $l=1,\ldots,\log_2 n$ take $a=n/2^l$ and the increment
$$
     F_{a\lfloor j/a\rfloor}-F_{2a\lfloor j/(2a)\rfloor}.
$$
On each of the $n/a$ subintervals of length $a$ this is a single reading of squared norm in $L^2$ at most $C\Delta a/N$ by the lag estimate. The preceding covariance inequality on that subinterval, summed over subintervals, therefore costs $C\Delta n/N$ in squared norm for a whole level. Apply the triangle inequality over levels in the array indexed by $j,e$. Time stationarity yields
$$
  n\sum_e\|\operatorname{Cov}(F_0,W_{e,0})\|^2
        =\sum_{j<n,e}\|\operatorname{Cov}(F_j,W_{e,j})\|^2
        \le C(1+\Delta\log^2(2N)).
$$

Finally the law of $(F_0,H)$ is invariant under the lower-cut vertex gauges acting on $H$. Averaging a polynomial over these gauges preserves its pairing with $F_0$ and contracts its norm. Central signs at the vertices require even incidence at every vertex. Since the spatial graph is simple and bipartite, through degree three only constants and terms on one edge repeated twice survive. Haar averaging there leaves only $|H_e|^2$. A centered sum with Hilbert coefficients $a_e$ of these radial squares has squared norm at least $8\sum_e\|a_e\|^2$ by conditional independence of the noises and $\operatorname{Var}(|H_e|^2\mid Z)=8+4s|Z_e|^2$. Its pairing with $F_0-\mathbb EF_0$ is $2s\sum_e\langle a_e,\operatorname{Cov}(F_0,W_{e,0})\rangle$. Cauchy–Schwarz proves (16). This estimate leaves uncontrolled the residual of a local fourth power after projecting onto degrees through three. The example below uses fourth powers to extract collective information.

## 7. An obstruction even with compact gauge frames and small face moments

Here is a family for which the local estimates of §§1–5, the linear signed source over the whole spacetime torus, and vanishing prediction at **every** shrinking strength coexist with large prediction at a fixed strength. This is a test of what follows from those estimates. It is **not the Wilson measure**. Its global hidden variable violates opposite-slab contiguity and the construction does not supply the ordinary Wilson transfer or the local action.

Use the same torus and $b\asymp\log N$. Fix $K_*=1000$ and $\delta=K_* S^{-1/4}$ for sufficiently large $N$, so $\delta\le 1/(100b)$. First draw a fair sign $B$. On each positive spacetime bond independently given $B$ draw a unit quaternion
$$
 V=a+\mathbf i\,\epsilon\sqrt{1-a^2}
$$
with independent fair $\epsilon$. For $B=-1$ take $a=1-\delta$. For $B=1$ take $a=1$ or $1-2\delta$ with equal probabilities. Apply independent Haar vertex gauges on the spacetime lattice to this array. The resulting law is gauge invariant. Its individual link laws are Haar.

All unrotated bond angles are bounded by $\pi\sqrt\delta$, so every face satisfies $1-W\le 8\pi^2\delta<1/b$. This implies the moment estimates used here and even $\mathbb E e^{b\sum u_f(1-W_f)}\le\prod_f(1-2u_f)^{-3/4}$ for $0\le u_f<1/2$. Given either bit, $\mathbb E V=1-\delta$ is real, so $\mathbb E[W_f\mid B]=(1-\delta)^4$. Changing a single unrotated link changes $\sum c_f W_f$ by at most $C\delta\sum_{f\ni e}|c_f|$ on the support of the distribution. The sum of squared coordinate changes is at most $C\delta^2\sum c_f^2$ since the incidence counts are bounded. Revealing the independent links one at a time and using the bounded-variable exponential inequality on the martingale increments proves
$$
 \log\mathbb E\exp\sum c_f(W_f-(1-\delta)^4)\le C\delta^2\sum c_f^2 .
$$
There is no entropy charge for the bit since both conditional means are identical.

### A distant reading and the fixed observation

If $r_B=\mathbb E[2a^2-1\mid B]$, the unrotated matrices commute and the signed angles are symmetric. Therefore
$$
 \mathbb E[W_f^2\mid B]=\tfrac12(1+r_B^4),\qquad
 r_+-r_-=2\delta^2 .
$$
For $r_-\ge1/2$, the two means of $W_f^2$ differ by at least $\delta^2/2$. On an opposite step take the $n=S/2$ temporal faces of direction one whose first coordinate is even. Their link sets are disjoint. The conditional variance of each $W_f^2$ is $O(\delta^2)$ by the face bound. Threshold their average halfway between the two conditional expectations, obtaining a gauge-invariant sign $F$ of the field with $\Pr(F\ne B)=O(1/(n\delta^2))=o(1)$. Doing this on two opposite slabs tests the failure of contiguity, since disagreements vanish in the joint law and have probability approaching $1/2$ under independence.

On the observed step take the same disjoint list. Under a strength $s$ the conditional fourth moment of the output radius given the field is
$$
       \mathbb E[|H_e|^4\mid Z_e]
            =24+12s|Z_e|^2+s^2|Z_e|^4,\qquad |Z_e|^2=2+2W_e.
$$
Consequently the conditional means of $|H_e|^4$ under the two bits differ by at least $2s^2\delta^2$. The radii in this list are conditionally independent given $B$ by noise isotropy and disjointness. For $s\le .068$, the location norm is below one, so the eighth moment is at most $M=2^7(4\cdot6\cdot8\cdot10+1)=245888$. Linear regression of $B$ on the average fourth power therefore yields
$$
             V_B(s)\ge \frac{s^4 K_*^4/2}{M+s^4 K_*^4/2} .
$$
At $s=.068$ this exceeds $.97$. Since $F-B\to0$ in $L^2$, the same lower limit holds for $V_F$. In particular the summed gain in (2) cannot be bounded by $o(1)$ for all slots using only local face and frame estimates.

### Every shrinking strength loses this bit

For clarity, the full observation includes the directions as well as the radii. I show that its two laws at fixed bits have total variation $O(s)$ for $s\le .068$, with a constant allowed to depend on $K_*$. One may include the independent Haar gauges in the comparison and undo them in the outputs, because all transported sums transform by the first-cut gauges and the noises are isotropic.

Color the unrotated links appearing in the observation with a bounded number of colors so no two of one color occur in any one $Z_e$. This is possible by bounded incidence, since each $Z_e$ uses two spatial and two temporal links. Change the independent link laws from the minus choice to the plus choice one color at a time. For each comparison reveal all the other links, whose distributions agree in that comparison. The affected observations now split into disjoint groups with private noises, one group for each changed link. In each group the Gaussian location is affine in that link with linear part $\sqrt{s}\,T$ of bounded operator norm on a space of bounded dimension. This follows from real linearity of multiplication by fixed quaternions and of quaternion conjugation. Subtract the common location at input one, and write $d=\sqrt{s}\,T(V-1)$.

The two mixtures have $\|d\|\le C\sqrt{s\delta}$ and identical vector mean. Their second raw moment tensors differ by $O(s\delta^2)$, and the third by $O(s^{3/2}\delta^2)$. Indeed the real displacement is $O(\delta)$, its mean is fixed, the imaginary component is symmetric and its second moment is $1-\mathbb E a^2$, differing by $O(\delta^2)$ between the two laws. Every nonzero third moment has at least one real displacement. The fourth absolute moment is $O(s^2\delta^2)$.

Relative to standard Gaussian measure at a point $y$, the likelihood is the mixture of $\exp(y\cdot d-|d|^2/2)$. Taylor expansion in $d$ through degree three shows the difference of the two likelihoods is bounded by $C s\delta^2(1+|y|)^4 e^{C|y|}$. The fourth derivative has the same polynomial and exponential envelope on the bounded location ball. Either mixture likelihood is bounded below by $e^{-C(1+|y|)}$. Integrating the square of the difference divided by the other likelihood gives a chi-square cost at most $C s^2\delta^4$ per group, hence at most this much relative entropy. Sum over the independent groups conditionally, average over the other links and drop the revealed information. Each color comparison costs at most $C S s^2\delta^4$ in relative entropy. The total variation triangle inequality and the entropy-to-variation bound give $C\sqrt S\, s\delta^2=O(s)$ in total. For equal priors $\mathbb E|\mathbb E[B\mid H]|$ is that total variation, which bounds $V_B(s)$ from above. This proves $V_F(s_N)\to0$ for every $s_N\to0$.

The shared bit here is an explicit nonlocal dependence of the prior. Excluding its effect in the Wilson problem requires using more of the Gibbs or transfer structure. The local frame contraction alone controls the size of the local readings. The estimates (12)–(15) show where their possible collective transmission remains.

## 8. Finite checks

~~~sh
python3 -B -W error scripts/check_wilson_annular_test.py | diff -u data/wilson_annular_test.json -
~~~

The checker uses rational exponential bounds and integer square-root brackets in (3), enumerates all eight-step suffix shapes up to signed permutations and tests the path-weight inequality's geometric counting rules on their extensions. It verifies the upper bound on the finite matrix by exact arithmetic. It also checks the elementary moment difference and numerical regression bound of §7. These calculations do not certify the missing propagation estimate.
