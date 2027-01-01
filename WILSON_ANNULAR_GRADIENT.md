# Local Wilson gradients seen through an entire noisy step

31 December 2026 · Proof for review · [Frame and path estimate](WILSON_ANNULAR_TEST.md) · [Worker A, full-strength gradient](wilson_swarm/results/posterior-20261231T170239745340Z.md) · [Worker B, local Ward estimate](wilson_swarm/results/posterior-20261231T161420161638Z.md) · [Checks](scripts/check_wilson_annular_gradient.py) · [Record](data/wilson_annular_gradient.json)

## 1. Results and hypotheses

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson law $\mu$ of time period $N$, $128\mid N$, spatial periods $2N$, half-trace coefficient $b\asymp\log N$ and all sectors. Put $S=(2N)^3$. Every Gaussian observation uses the same prior. On step $j$ put the upper spatial cut in the lower temporal frame and write $Z_j=X_j+Y_j$ for the two arrays' sum. Observe $H=\sqrt{s}Z_0+G$ with independent standard four-dimensional Gaussian noise in each edge slot. The link gradients $\nabla_\ell$ use the three unit imaginary quaternion directions, with the round metric. Let $\delta_b$ denote the adjoint in $\mu$ of $b^{-1/2}\nabla$.

There are three separate conclusions.

* For $0\le s\le .068$, the conditional likelihood scores in **all** link directions have an operator bound after weighting by local face prices. Apply independent Haar frames on the lower cut before observing, as in §2. This preserves the joint law of every gauge-invariant reading with the observation. For every smooth vector field $W$ of the field **before** the rotation one consequence is
$$
   \boxed{\displaystyle
     \|\mathbb E[\delta_b W\mid H]\|_2^2
       \le \frac{C s}{b^2}\sum_\ell
                       \mathbb E[(1+b L_\ell)|W_\ell|^2] .}        \tag{1}
$$
Here $L_\ell$ is an exponentially weighted sum of nearby face prices defined below, with every fixed moment of $b L_\ell$ uniformly bounded. This is a square sum over links regardless of the size of the support. Section 2 includes external pins. No signed-source or transfer-trace input is needed.
* Assuming the **unintegrated** interior curvature identities specified in §3, the exterior prediction error $q_L(s)$ of [the frame estimate](WILSON_ANNULAR_TEST.md#1-results-and-scope) satisfies $q_L(s)\le C b^{-4}\log^4(2+b)$ for $L\ge C b^{1/4}$ through $s=.068$. The remaining logarithm here comes from the curvature estimate. This strengthens the observation-dependent step of Worker B §§4–6, where the endpoint was $.064$ and the logarithmic exponent was unspecified.
* On the full interval $[0,b]$ use $z(N/4)=O(1)$ with $z(t)=\operatorname{Tr}Q^t$ in Perron units. Write $F_j=\Psi(X_j)$ for the unit [opposite-cut feature](WILSON_POSTERIOR_RESPONSE.md#1-what-the-response-measures), $D=\operatorname{Var} F_0$, $e_N=-N(\log z)'(N)$. For the gradient operator $\mathcal L=b^{-1}\nabla^*\nabla$ let $P_{>\Lambda}$ project onto $N^2\mathcal L>\Lambda$. For every positive integer $K$ and $\Lambda=16\pi^2 K^2$,
$$
 \boxed{\displaystyle
 \limsup_N\sup_{s\le b}V_{P_{>\Lambda}(F_0-\mathbb EF_0)}(s)
    \le \left(\frac{8}{\pi\sqrt{\Lambda}}+\frac{16}{\Lambda}\right)
                              \limsup_N e_N .}                    \tag{2}
$$
Here $V_T(s)=\mathbb E\|\mathbb E[T\mid H]-\mathbb ET\|^2$. Section 5 treats a second form retaining the full spatial derivatives. Section 6 lowers the **sufficient** restricted equilibrium constant in Worker A §3 from $1084$ to $457$ when $\limsup e_N\le1$, or to $115$ in the second form. The required lower bounds on these constants are open. The spectral estimates use neither the curvature identities nor the signed source.

The small-strength and spectral results do not establish the missing uniform bound on the slow part. In particular no full-step fixed-strength interval of vanishing prediction is asserted for $F_0$.

## 2. A score bound for every direction at once

Let $S_f=1-\operatorname{Re} U_f$ be the price of a plaquette. Use $d(\ell,f)$ equal to the least circular maximum distance between their vertices in four dimensions. For a sufficiently small fixed $a>0$ put
$$
             L_\ell=\sum_f e^{-a d(\ell,f)} S_f .
$$
The [finite Wilson face estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) and Minkowski give $\|L_\ell\|_p\le C_p/b$ for every fixed finite $p\ge1$. For the next calculation $U$ denotes the raw field **before** fresh Haar frames $g_x$ are applied on the lower cut. Write $z_e=z_e(U)$ for a transported sum before the change, $Z_e=g_x z_e g_y^{-1}$ afterwards on edge $e=xy$. For a derivative at link $\ell$ in direction $i$, set $v_{\ell i e}=\nabla_{\ell,i}z_e$ and $v^g_{\ell i e}=g_x v_{\ell i e}g_y^{-1}$. Each nonzero vector is tangent to one of the two unit terms at that slot, has norm at most one and is supported on the four links of its temporal face. Use only nonzero incidences in the following sums.

Allow an arbitrary deterministic set $J$ of pinned lower-cut frame vertices. The random frames there are supplied to the observer. All conditional moments in the next estimate are taken given $U$, averaging over the frames including $g_J$ and over the noises. Let $d_\ell(J)$ be the minimum spatial distance of the initial vertices of the incident slots to $J$, infinite for no pin or no incident slot. Define
$$
 T_{\ell i e}=\mathbb E[G_e\cdot v^g_{\ell i e}\mid U,H,g_J],
 \qquad B_\ell=b^{-1}+L_\ell+e^{-a d_\ell(J)}.
$$
Uniformly for $0\le s\le .068$ and each fixed field we claim
$$
 \mathbb E\left[\left|\sum_{\ell,i,e} c_{\ell i e} T_{\ell i e}\right|^2
                         \,\middle|\, U\right]
              \le C\sum_{\ell,i,e}B_\ell |c_{\ell i e}|^2 .         \tag{3}
$$
The coefficients may depend arbitrarily on $U$. The claim also holds with fixed Hilbert-vector coefficients by summing coordinates. A one-direction companion to (3) is
$$
               \|T_{\ell i e}\|_{p\mid U}\le C_p\sqrt{B_\ell}       \tag{4}
$$
for any fixed finite $p\ge2$ used here, taking $a$ small enough for the selected orders. These are estimates for the projected noise score, which has mean zero conditional on $U$.

### Localizing with the pins retained

For a target slot $e$ let $C_k$ be the radius-$k$ spatial cube about its initial vertex, and $H^k$ the observations on edges with both endpoints there. Let $T^k$ be the same conditional mean as $T$ with $(H^k,g_{J\cap C_k})$ instead of $(H,g_J)$, keeping $U$. Set $T^0=0$. For $1\le k\le N/8$ one has
$$
          \|T-T^k\|_{p\mid U}\le C_p e^{-c_p k}.                    \tag{5}
$$
Indeed
$$
    T^k=H_e\cdot\mathbb E[v^g_{\ell i e}\mid U,H^k,g_{J\cap C_k}]
                          -\sqrt{s}\,z_e\cdot v_{\ell i e}
$$
and the same formula holds for $T$. Apply [the frame exploration](WILSON_ANNULAR_TEST.md#3-exposing-gauge-frames-at-fixed-field) to the conditional mean of this bounded insertion. One can use a fresh Gaussian reading $v^g_{\ell i e}+G'$ in the information calculation. Its noise is independent, and the target uses only the two endpoint frames. To see that the proof permits pins, first condition on their values. Unpinned frames remain independent Haar before the Gaussian observations. Edges to a pin give a one-vertex observation. In the exploration they can be dropped when their one free endpoint is reached, by conditional independence given the reached frames. They do not propagate information through the pinned vertex. If both target endpoints are pinned the bounded insertion is already known. Otherwise the possible paths start at the remaining target endpoints. The same independent bond upper bound applies on the unpinned subgraph. Pins outside the cube alone are independent of its internal experiment and can be included initially. The measured boundary of the cube separates the remaining observations. This proves exponential decay for the insertion in conditional $L^2$, uniformly at the fixed field and pin values. Use boundedness to pass to $2p$ and the fixed moment bound for $H_e$ to get (5). Small radii are covered by a constant.

### Retaining a local face price

For each shell write $D^k=T^k-T^{k-1}$. The preceding estimate gives $\|D^k\|_{p\mid U}\le C_p e^{-c_p k}$, including the first shell. We strengthen it to
$$
                  \|D^k\|_{p\mid U}\le C_p e^{-c'_p k}\sqrt{B_\ell}.     \tag{6}
$$
If $C_k$ meets a pin, use $d_\ell(J)\le k$ and reduce the exponential rate. Otherwise gauge the two spatial arrays inside $C_k$ as in [the local comparison §4](WILSON_ANNULAR_TEST.md#4-retaining-the-exponential-gain-during-a-local-change-of-field), with coordinate-tree paths for the lower array and transport for the upper. Carry the tangent insertion by the same endpoint multipliers, held fixed in this comparison. Write $d_k$ for the Euclidean norm of the list of shortest quaternion logarithms of the two arrays. The coordinate-path fillings give the deterministic estimate
$$
    d_k\le C(1+k)^{7/2}\max_{f:\ d(\ell,f)\le C'(1+k)} \sqrt{S_f}
             \le C(1+k)^{7/2} e^{C'a(1+k)/2}\sqrt{L_\ell}.          \tag{7}
$$
Here each link uses at most $C(1+k)^2$ face chords, and there are $O((1+k)^3)$ slots. Taking moments on each individual filling path before the Euclidean sum over links, Minkowski gives $\|d_k\|_p\le C_p(1+k)^{7/2}/\sqrt b$ for fixed $p\ge2$. For $d_k\ge1$ combine the first shell bound with (7).

For $0<d_k<1$ use the unit-speed logarithm path of that comparison with parameter $u$, actual point $u=d_k$, and flat point $u=0$. If $x(u)$ is the unit term to which the transformed insertion $v$ is tangent, use the extension $v(u)=v x(d_k)^{-1} x(u)$. It stays tangent with bounded derivatives of every fixed order. At zero $v(0)$ is imaginary, and the posterior mean of $g_xv(0)g_y^{-1}$ is zero by common right rotation of the unpinned frames. The scalar product $z_e(0)\cdot v(0)$ is zero too. Hence $D^k(0)=0$. This also handles $d_k=0$ directly.

Under the fixed output law at $u=d_k$, uniformly for $|u|\le2$,
$$
              \|D^k(u)\|_p\le C_p e^{-c''_p k},\qquad
              \|(D^k)''(u)\|_p\le C_p .
$$
For the first estimate, changing the entire Gaussian location on this path costs a bounded squared likelihood ratio since its Euclidean displacement norm is bounded, even given all frames. Use (5) at order $2p$ under the law at $u$ and Cauchy–Schwarz. For the second estimate differentiate the normalized expectations defining $T^k,T^{k-1}$ at the fixed output. The logarithmic likelihood derivatives are $(H-m)\cdot m'$ and $(H-m)\cdot m''-|m'|^2$ for the conditional Gaussian mean $m$. Both derivative vectors have bounded norm on the whole cube. The likelihood derivatives divided by the likelihood thus have all fixed moments bounded under their own joint law. The same holds for the bounded insertion and its derivatives after multiplication by $H_e$. Conditional Jensen on numerator and denominator and differentiation of their quotient, followed by the same change of law, give the asserted bound. In this argument the two subcubes use the same chosen representatives, permitted by the frame integrations.

Bound the first derivative on $[0,1]$ by a difference of step $e^{-c''_p k/2}$ and the second derivative remainder. Integrating from zero to $d_k$ gives $C_p d_k e^{-c''_p k/2}$. Take $a>0$ sufficiently small in (7), absorbing the polynomial in a further reduction of the rate. This proves (6).

### Summation and the adjoint

Conditional on $U$, the increments at radius $k$ on disjoint cubes are independent and centered, as functions of the frames in each cube and its internal noises. Color the incidences by at most $C(1+k)^3$ colors with disjoint cubes per color, using the bounded incidence degree. Thus the squared norm of their weighted sum at that radius is at most $C(1+k)^3 e^{-2c'_2 k}\sum B_\ell |c_{\ell i e}|^2$. Sum the square roots. The final remainder at $k=N/8$ costs at most $C S e^{-c N}\sum |c_{\ell i e}|^2$ in squared norm by (5) and Cauchy–Schwarz, absorbed using $B_\ell\ge1/b$. This proves (3), and summing (6) for one incidence gives (4).

For (1) integrate by parts at fixed output, keeping the independent frames in the Gaussian likelihood. For a test $A(H)$,
$$
     \mathbb E[(\delta_b W) A]
           =\sqrt{s/b}\ \mathbb E\left[A\sum_{\ell,i,e}
                                                    W_{\ell i} T_{\ell i e}\right].
$$
Here $\delta_b W$ acts on the original field before the extra frames. For a gauge-invariant divergence this is the same as the divergence evaluated on the actual rotated field. For a general field-only $W$ the conditional expectation in (1) uses this pre-rotation convention. Apply (3) with $J$ empty and bounded incidence to conclude. If a test also reads a raw rotated exterior and the differentiation links are interior, the same identity holds using the set $J$ of frames needed to express that exterior from $U$. The right side of (1) then has the extra weight $b e^{-a d_\ell(J)}$ added to $1+b L_\ell$. Differentiating at fixed observations and fixed exterior is legitimate first for bounded tests by direct Gaussian integration, then in $L^2$ by approximation.

## 3. Consequence for a delayed exterior reading

This section uses a further **interior** hypothesis from [Worker B §5](wilson_swarm/results/posterior-20261231T161420161638Z.md). Put $B=\sqrt b$, $\eta=R^{-2}\log(2R)$, and use a dyadic $C_0\log(2+b)\le R\le \sqrt B$. For a scaled tree-log monomial of degree two or three in the observed lower and upper transported links in a cube of radius $k\le R$, assume
$$
 \begin{aligned}
 Q&=c_Q+\delta_b W+E_Q,
 &\sum_\ell\|W_\ell\|_p&\le C(1+k)^C,
 &\|E_Q\|_p&\le C(1+k)^C\eta^2,\\
 J_3&=\delta_b W'+E_3,
 &\sum_\ell\|W'_\ell\|_p&\le C(1+k)^C R,
 &\|E_3\|_p&\le C(1+k)^C\eta .
 \end{aligned}                                                     \tag{8}
$$
The variables in the monomials are $B$ times the imaginary logarithm coordinates of §2. Require the estimates for fixed moments through order eight, with derivative links within $C R$ of the target. The [long Ward identities](WILSON_LONG_WARD.md#1-boundary-replacement-and-purity) give the starting calculation. Worker B handles mixed orientations via [the order change](WILSON_CURVATURE_AVERAGES.md#6-an-arbitrary-coordinate-order-with-time-last). I checked the exponent there. With just one spatial axis to pass, $O(u^2)$ groups and total squared coefficient norm $O(u^{-4})$ give a sum of coefficient norms $O(u^{-1})$. Hence $u^{3/4}B^{-1}(u^{-1}+\sqrt u/B)=O(B^{-1})$ for $u\le\sqrt B$. I retain (8) with the full mixed-orientation and tree support requirements as an input. The proof of (1)–(7) above does not invoke (8).

Let $E_{e,L}$ be the raw exterior at radius $L\ge C_1R$, $L\le N/8$, as in the [annular estimate](WILSON_ANNULAR_TEST.md#1-results-and-scope). Write $q_L(s)=\mathbb E\|\mathbb E[Z_e\mid H,E_{e,L}]-\mathbb E[Z_e\mid H]\|^2$. Let $A(H,E_{e,L})$ have norm one in $L^2$ and $\mathbb E[A\mid H]=0$. In $\mathbb E[A Z_e]$, localize the frame mean to $k_b=\lceil C_2\log(2+b)\rceil$ using [the pin estimate (5)](WILSON_ANNULAR_TEST.md#3-exposing-gauge-frames-at-fixed-field) there. The error is $O(b^{-3})$ by choosing $C_2$ sufficiently large, then $C_0,C_1$ sufficiently large. Expand the localized mean as a sum of its successive differences $D_k=m_k-m_{k-1}$, $k\le k_b$, where $m_k=\mathbb E[Z_e\mid U,H^k]$. This time $D_k$ is a mean of the signal rather than a score.

For each shell the expansion at the flat arrays is
$$
 D_k=D_k^{\rm flat}(H^k)+ B^{-2}\sum_\alpha a_{k,\alpha}(H^k)Q_\alpha
                 +B^{-3}\sum_\beta c_{k,\beta}(H^k)J_{3,\beta}
                 +R_k,\qquad
 \|a_{k,\alpha}\|_8+\|c_{k,\beta}\|_8+B^4\|R_k\|_2
                     \le C(1+k)^C e^{-c k}.                       \tag{9}
$$
Here and below rates $c>0$ may be reduced. To justify the exponential factor, first use $d_k\le1$ in (7). For a unit list of logarithm directions use the path of quaternion exponentials along this list. At $|u|\le 2$ the Gaussian location has bounded distance from the actual location for each frame realization, so the change of law in §2 applies even if the direction is unrelated to the actual logarithms. Under the actual output law conditional on $U$, the signal increment along this path has $L^p$ norm $C_p e^{-c_p k}$ by (5) of the frame estimate. Its derivatives through order five have bounded $L^p$ norm for each fixed $p$. Indeed the $j$-th log likelihood derivative has one Gaussian pairing with the $j$-th location derivative and a fixed sum of inner products between lower derivatives, all with bounded vector norms. Differentiate the quotient as in §2. For $1\le j\le4$, divide the $j$-th forward difference at step $\delta$ by $\delta^j$ and bound the remainder by $C\delta$. Choosing $\delta=e^{-c_p k/(j+1)}/5$ yields exponential bounds for these derivatives on $[0,1]$. Polarization in at most four directions gives the individual coefficients. The linear term vanishes by simultaneous conjugation at the flat array. The fourth-order remainder costs $C d_k^4 e^{-ck}$ in conditional $L^2$. Use $\|d_k\|_8\le C(1+k)^{7/2}/B$.

On $d_k>1$, the fixed-output derivatives through degree three at zero are bounded by a polynomial in $1+k+\|H^k\|$. This follows by differentiating normalized Haar expectations, since the log likelihood derivatives at that output are bounded by such polynomials. The unscaled logarithm coordinates have norm at most $\pi$ per link and the number of coefficients is polynomial in $k$. Thus the coefficients and the actual Taylor residual have fixed moments polynomial in $k$ before restriction to this exception. Its probability is bounded by $C_p(1+k)^{7p/2}B^{-p}$ at any fixed order by face moments. Hölder with a sufficiently high order absorbs $B^4$ and gives exponential decay in $k\le k_b$. This proves (9).

For the terms in (8) the distances to the pins are at least a large multiple of $\log(2+b)$. Consequently (4) and the moment bound on $L_\ell$ give $\|T_{\ell i e'}\|_8\le C/B$. For a multiplier $a(H)$ the integration by parts of §2 therefore gives
$$
     |\mathbb E[A a(H)\delta_b W]|
                     \le C B^{-2}\|a\|_8\sum_\ell\|W_\ell\|_8 .
$$
This uses Hölder after differentiation at fixed $H$, without differentiating $a$. The constants in (8) and the flat terms pair to zero with $A$. Apply (8) and sum (9), absorbing all polynomial counts into the exponential. This gives
$$
 |\mathbb E[A Z_e]|\le C\{B^{-2}(\eta^2+B^{-2})
                      +B^{-3}(\eta+R B^{-2})+B^{-4}\}.
$$
Since $R\le\sqrt B$, the result is at most $C B^{-2}(\eta^2+B^{-2})$. By duality in the four coordinates,
$$
      q_L(s)\le C b^{-2}\big(R^{-8}\log^4(2R)+b^{-2}\big),
                                  \qquad 0\le s\le .068 .          \tag{10}
$$
At $R\asymp b^{1/4}$ and $L=C_1R$ this is $O(b^{-4}\log^4(2+b))$. In particular the gain of separately integrating the response columns of $F_0$ on any deterministic $o(b^4/\log^4(2+b))$ slots tends to zero under bounded short trace. To see this replace $F_0$ by $F_{L+2}$ at integrated squared cost $O(L/N)$ by the lag estimate and Gaussian identity. Each remaining column uses its raw exterior and costs at most (10), by conditional Cauchy–Schwarz. This does not justify extending the conclusion to $3S$ slots.

## 4. Simultaneous use of the two adjacent cuts

From here on no input (8) is required. Write $p_i=q_i^N/z(N)$ for the positive eigenvalues $q_i$ of $Q$ with orthonormal eigenvectors $h_i$, $v(x)^2=\sum_i p_i h_i(x)^2$. In row coordinates $F_j=(\sqrt{p_i}h_i(X_j)/v(X_j))_i$. We use [Worker A §§2–3](wilson_swarm/results/posterior-20261231T170239745340Z.md). Here is a verification of the part of its estimate needed below.

At strength $b$, write the positive-kernel [Gaussian factorization](WILSON_POSTERIOR_WALLS.md#4-exact-comparison-at-full-strength-by-splitting-the-transfer) as $Q=A^*A$. Put $k_i=Ah_i/\sqrt{q_i}$ and $w^2=\sum_i p_i k_i^2$. The law of $(F_0,H)$ is unchanged by splitting the endpoint gauge averages, because the row is invariant. For the joining kernel $A$ with singular values $q_i^\tau$, $\tau=1/2$, use the trial unit row $F'=(\sqrt{p_i}k_i/w)_i$. For a lag of $\tau$ integer steps replace $A$ by $Q^\tau$, $k_i$ by $h_i$ and $w$ by $v$. In each case the measure $dR=v(x)A(y,x)w(y)\,dx\,dy$ in the respective base measures has mass at most one. The joint law on the two ends has density $J+\delta$ relative to $R$, where $J=\langle F_0,F'\rangle$ and $\delta=\sum_i(q_i^{-\tau}-1)F_{0,i} F'_i$. This follows by inserting the complementary transfer. One has $\int J\,dR=\sum p_i q_i^\tau$ and $\int\delta^2 dR\le\sum p_i(q_i^{-\tau}-1)^2$ by $\sum|F_{0,i} F'_i|\le1$ and the contraction of the nonnegative kernel on absolute values of $h_i,k_i$. Use $(1-J)(J+\delta)\le 1-J+\delta^2/4$. For $\tau\le N/4$ the squared-error bound becomes
$$
    \mathbb E\|F_0-F'\|^2
      \le 2\sum_i p_i(1-q_i^\tau)+\tfrac12\sum_i p_i(q_i^{-\tau}-1)^2
      \le 2\tau e_N/N+O(\tau^2/N^2).
$$
Indeed $x^2e^{-x/2}\le C e^{-x/4}$ for $x=-N\log q_i$, so $z(N/4)=O(1)$ controls the remainder and $e_N$. Hence, with $\epsilon_b=D-V_{F_0}(b)$ and $m_N=N\mathbb E\|F_1-F_0\|^2/4$,
$$
                  N\epsilon_b\le e_N+O(N^{-1}),\qquad
                  0\le m_N\le e_N/2+O(N^{-1}).                    \tag{11}
$$

For $g(H)=\mathbb E[F_0-\mathbb EF_0\mid H]$ at strength $b$ write $f(z)=\mathbb E_G g(\sqrt b z+G)$ and $V=V_{F_0}(b)$. The same $g$ predicts $F_1-\mathbb EF_1$. In the common temporal frame, swapping lower and upper fields preserves $Z_0$, and the remaining factor $Q^{N-1}$ is separately gauge invariant and symmetric. Thus $f(Z_0)$ pairs to $V$ with the centered average $(F_0+F_1)/2-\mathbb EF_0$, whose squared norm is $D-m_N/N$. Gaussian first-chaos projection now gives
$$
 \begin{aligned}
 b^{-1}\mathbb E\|\partial f(Z_0)\|_{\rm HS}^2
 &\le V-\mathbb E\|f(Z_0)\|^2\\
 &\le V-\frac{V^2}{D-m_N/N}
  \le \epsilon_b-m_N/N.                                           \tag{12}
 \end{aligned}
$$
The derivative is in the Euclidean slots. Indeed its coefficients divided by $\sqrt b$ are the Gaussian linear coefficients at fixed $Z_0$. In the last step use $V\le D-m_N/N$ by projection of the two-cut average, treating a zero denominator by $V=0$. This is the saving over using only the lower endpoint in the gradient calculation. Also $\mathbb E\|F_0-\mathbb EF_0-f(Z_0)\|^2\le\epsilon_b$ by conditional Jensen.

## 5. The local forms and a temporal Fourier bound

Let $\mathcal E$ denote the unweighted gradient form $\mathbb E\sum_\ell |\nabla_\ell u|^2/b$. Also consider $\mathcal E_*$, keeping every spatial-link term unchanged and multiplying the term of a **temporal** link $\ell$ by
$$
                w_\ell=\frac{\sqrt b}{1+b\sum_{f\ni\ell} S_f}.
$$
These are closed forms on the ordinary field by closure of smooth tests. At fixed lattice the weights are uniformly positive and bounded. Their generators are denoted by $\mathcal L$ and $\mathcal L_*$ respectively. Both commute with time translations by stationarity. The second form gives a separate sufficient test, with no claimed uniform ordering relative to the first. It tolerates large weights on the temporal gradients at typical plaquette prices. Its reciprocal weight has expectation $O(1/\sqrt b)$ by the ordinary face estimate.

For coefficients of modulus one and any smooth invariant function $f$ of the transported sum, use
$$
                 U=N^{-1}\sum_{j<N} a_j f(Z_j).
$$
For either form $\mathcal E_\bullet$ we have
$$
       N^2\mathcal E_\bullet(U)\le
        C_{\bullet,N}\frac{N}{b}\mathbb E\|\partial f(Z_0)\|_{\rm HS}^2,
   \qquad C_{\rm unweighted,N}=16,\quad C_{*,N}=4+b^{-1/2}.         \tag{13}
$$
For the spatial derivatives, each raw link occurs on at most two steps, with orthogonal endpoint changes and tangent projection. The squared sum bound and the two ends cost at most four times the summed slot derivatives before normalization. For the temporal derivatives each link occurs in one step, with six incident slots and each slot counted twice, costing at most twelve in the first form.

For the second form let $p_e$ be the derivative of $f$ in slot $e$ at one step and write $X_e,Y_e$ in its common frame. Varying the temporal link at $x$ by a left imaginary generator $h$ gives the sum of $p_e\cdot hY_e$ over edges out of $x$ and $-p_e\cdot Y_e h$ over edges into $x$. The same expression on $X_e+Y_e$ vanishes by vertex invariance. Thus one can replace $Y_e$ by $(Y_e-X_e)/2$. The squared norm of this temporal gradient is bounded by
$$
          \tfrac12 \left(\sum_{f\ni\ell} S_f\right)
                          \left(\sum_{e\ni x}|p_e|^2\right),
$$
by duality on the unit $h$ and $|Y_e-X_e|^2=2S_f$. Multiply by $w_\ell$ and sum over both endpoints to obtain the stated $b^{-1/2}$ contribution. Apply this calculation separately to scalar coordinates for Hilbert functions. The centered $f$ of §4 is smooth and invariant by equivariance of the Gaussian observation and invariance of $F_0$.

### Energy per temporal mode

For $0\le k<N$ let $\widehat F_k$ be the $1/N$-normalized Fourier coefficient of the centered readings $F_j-\mathbb EF_j$, and $\widehat f_k$ the corresponding coefficient of $f(Z_j)$. Complexification preserves the form inequalities. For every $k$, by (11)–(13),
$$
 N^2\mathcal E_\bullet(\widehat f_k)
    \le C_{\bullet,N}(e_N-m_N+O(N^{-1})),\qquad
 \sum_k\|\widehat F_k-\widehat f_k\|_2^2\le\epsilon_b .              \tag{14}
$$
The last bound follows by Parseval. The Fourier modes are different characters of time translation and stay orthogonal after spectral projection of either generator.

We calculate the temporal spectral weights of $\widehat F_k$. At lag $j$ the covariance of the multiplication reading $F_0-\mathbb EF_0$ expands in the transfer basis with weights $q_i^{N-j}q_l^j$ times squared Hilbert matrix entries divided by $z(N)$. This is the trace with two multiplication insertions, summed over coordinates. Pair reversed indices and take their nonnegative masses at lag zero, summing to $D$. A positive pair of eigenvalues with $y=|\log(q_i/q_l)|$ has normalized lag function
$$
  c_j(y)=\frac{e^{-jy}+e^{-(N-j)y}}{1+e^{-Ny}},\quad
  u_N(y)=\frac N2(1-c_1(y)),\quad x=Ny/2 .
$$
A pair with one zero eigenvalue is the limit $y=\infty$, and equal positive eigenvalues give $y=0$. Integration of $u_N$ against the masses gives exactly $m_N$. The corresponding normalized contribution to $\|\widehat F_k\|_2^2$ is the Fourier coefficient of $c_j$, by stationarity. For $y>0$ its geometric sum gives
$$
     a_{N,k}(y)=
      \frac{\sinh y\,\tanh x}{N(\cosh y-\cos(2\pi k/N))},\qquad
      \sinh y\,\tanh x=2u_N/N+\cosh y-1.                           \tag{15}
$$
Use continuity at zero. For $y=\infty$ the weight of each mode is $1/N$.

Take any subsequence along which $e_N\to e$, $m_N\to m$, $D\to d$. For each fixed $K\ge1$,
$$
 \limsup_N\sum_{\min(k,N-k)>K}\|\widehat F_k\|_2^2
       \le \frac{2m}{\pi^2}\sum_{k>K} k^{-2}\le \frac{2m}{\pi^2 K}.       \tag{16}
$$
Indeed, for $y>N^{-1/2}$ the total mass is $O(m_N/\sqrt N)$ by
$$
       1-c_1=(1-e^{-y})(1-e^{-(N-1)y})/(1+e^{-Ny}).
$$
Each normalized profile sums to one in frequency. For $0<y\le N^{-1/2}$ the same formula gives $(\cosh y-1)/(1-c_1)\le C(y+1/N)$. For nonzero frequency (15) is therefore bounded by
$$
       (1+O(N^{-1/2}))\frac{2u_N}{N^2(1-\cos(2\pi k/N))}.
$$
The coefficient multiplying $u_N$ converges to $1/(\pi^2 k^2)$ at each fixed positive or negative frequency and is bounded by $C/\min(k,N-k)^2$. Summing proves (16).

Write $C_\bullet=\lim C_{\bullet,N}=16$ or $4$ respectively. On the $2K+1$ low frequencies apply the spectral cutoff to (14), taking a triangle inequality with the vanishing approximation error in the direct sum. The other frequencies use (16) and projection contraction. Consequently
$$
 \limsup_N\|{\bf1}_{(\Lambda,\infty)}(N^2\mathcal L_\bullet)
                         (F_0-\mathbb EF_0)\|_2^2
     \le \frac{(2K+1) C_\bullet(e-m)}{\Lambda}
                              +\frac{2m}{\pi^2 K}.                 \tag{17}
$$
Take $\Lambda=C_\bullet\pi^2 K^2$. The right side is at most $(2\sqrt{C_\bullet}/(\pi\sqrt\Lambda)+C_\bullet/\Lambda)e$. This gives (2) and its counterpart with $4$ in place of $16$ and $4$ in place of $8$ in the leading numerator. Conditional expectation contracts for every strength, so the conclusion is uniform without comparing strength derivatives. The estimate on the omitted modes can be used in a triangle inequality for the square root of prediction variance. It does not make the projected predictors orthogonal after observation.

## 6. Restricted equilibrium constants

For each form denote by $\lambda_{\bullet,N}$ the infimum of $N^2\mathcal E_\bullet(U)/\operatorname{Var}(U)$ on nonconstant real scalar readings
$$
                 U=N^{-1}\sum_{j<N} f(Z_j),
$$
with smooth invariant $f$. Write $\lambda_\bullet=\liminf_N\lambda_{\bullet,N}$. The first is the unweighted test of Worker A §3. On the convergent subsequence of §5 suppose $d>0$. Define
$$
    a(u)=\tanh x/x,\qquad u=x\tanh x,\quad x\ge0,\qquad a(0)=1 .
$$
We claim the sharper necessary inequality
$$
          \boxed{\displaystyle
          \lambda_\bullet\, d\, a(m/d)\le C_\bullet(e-m).}           \tag{18}
$$

To verify the lower bound on zero-mode mass, $a$ is decreasing and convex. Indeed $da/du=-(1-r)/(x^2(1+r))$ for $r=2x/\sinh(2x)$. Its derivative is nondecreasing if $-xr'\le 1-r^2$. Multiplication by $\sinh^2(2x)$ and division by $1+\cosh(2x)$ reduce this to $\sinh^2 x+x\tanh x\ge2x^2$. This follows from $\sinh^2 x\ge x^2+x^4/3$ and $\tanh x\ge x-x^3/3$, the latter by integrating $1-\tanh^2 x\ge 1-x^2$.

By (15), $a_{N,0}=\tanh x\,\coth(y/2)/N\ge a(x\tanh x)$. For $0\le x\le N^{1/3}$ one has $u_N=x\tanh x+O(x^2/N+x^3/N^2)$ by Taylor expansion, and $a$ has bounded derivative. For $x>N^{1/3}$ the formula for $1-c_1$ gives $u_N\ge cN^{1/3}$, so $a(u_N)=o(1)$ uniformly. Thus $a_{N,0}\ge a(u_N)-o(1)$ uniformly, including $y=\infty$. Jensen on the mass distribution of §5 yields $\liminf\|\widehat F_0\|_2^2\ge d\,a(m/d)$. Use (14) for the approximating zero mode, applying the restricted inequality to each Hilbert coordinate and summing. This proves (18).

For example if $\limsup e_N\le1$, the following are sufficient lower bounds on **either** restricted constant for the indicated conclusion.

| Target upper limit on $D$ | $\lambda_{\rm unweighted}$ sufficient | $\lambda_*$ sufficient |
|---|---:|---:|
| $.09362$ | $457$ | $115$ |
| $.125224$ | $256$ | $64$ |

For target $d_0$, a subsequence with $d\ge d_0$ would imply by (18)
$$
           \lambda_\bullet/C_\bullet
            \le \sup_{x\ge0} (r x\coth x-x^2),
                 \qquad r=1/d_0.                                  \tag{19}
$$
Indeed put $u=m/d=x\tanh x$ and $e/d\le r$. The checker bounds the unweighted right side multiplied by $16$ from above by $456.4189$ and $255.448$ respectively. For reproducibility, on $[l,l+1/64]$ the upper bound used is
$$
 r^2/4-\operatorname{dist}(r/2,[l,l+1/64])^2
                          +r\,\frac{2l}{e^{2l}-1}.
$$
The correction term decreases, with value $r$ at $l=0$. Use the exact positive Taylor sum through degree 40 for a lower bound on the exponential at each rational grid point, and cover $[10,\infty)$ by the same formula at $l=10$ since $r/2<10$. This yields the table without sampling an unknown maximum.

## 7. Limitations and checks

The weighted score bound (1) controls arbitrary ordinary divergences, including cases where summing absolute individual-link estimates would diverge. It does not control the entire covariance with a distant field until an appropriate divergence representation or propagation estimate has been established. The local use (10) still leaves a volume factor. The lower bounds in the table and the upper bound on $e_N$ have not been proved here. Consequently the small positive trace allowance and the mass gap remain open.

~~~sh
python3 -B -W error scripts/check_wilson_annular_gradient.py | diff -u data/wilson_annular_gradient.json -
~~~

The replay certifies the scalar thresholds, checks the finite Fourier identities numerically and checks the midpoint scalar budget exactly on rational inputs. It does not test the unknown Wilson inequalities.
