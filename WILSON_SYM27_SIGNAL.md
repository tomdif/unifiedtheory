# A growing-scale Wilson signal and an upper bound on the lattice gap

22 December 2026 · Research proof for review · [Small cube theorem](WILSON_CUBE_COULOMB.md) · [Pressure comparison](WILSON_SYM27_PRESSURE.md) · [Symbol](WILSON_SYM27_STIFFNESS.md) · [Earlier fixed-window analysis](WILSON_LOCAL_GAUSSIAN.md) · [Gemini's continuum conditions](mass_gap_swarm_20261221/route_a_pressure/WAVE14_INFO_CYCLES_AND_CLAY_OS04.md)

## 1. Statements

Consider four-dimensional isotropic $SU(2)$ Wilson theory, $b\to\infty$, $\ell=\log(2+b)$. Use rectangular tori, all sides at least $b$, with no aspect or parity condition. The assertion also applies in the infinite time limit at each finite spatial volume. Take
$$
              L=2^j,\qquad L^4\ell^{9/4}/b^{1/4}\longrightarrow0 .     \tag{1}
$$
Form a fixed finite pattern of faces at spacing $L$ using the actual nonlinear polar map $U_j=B^j U$. The pattern is local on the cover, so no divisibility by $L$ is needed. One can transport the imaginary parts to a common root by any fixed coarse paths in the pattern. For disjoint patterns independent local frames can be used if the test is invariant in each frame.

For any bounded Lipschitz function of the transported vectors
$$
                  \sqrt b\,\operatorname{Im}(U_j)_P                   \tag{2}
$$
invariant under simultaneous color rotations, the expectation differs by $o(1)$ from that on the Gaussian field with three independent colors of covariance $R^{(j)}\Pi (R^{(j)})^*$. Here $\Pi$ is the orthogonal projection on the closure of finite curls on $\mathbb Z^4$, and $R^{(j)}$ is the composition of $j$ linear face maps of [the symbol note, §5](WILSON_SYM27_STIFFNESS.md#5-a-local-inequality-on-arbitrary-fine-face-fields). In particular if $j\to\infty$ the Gaussian fields have a unique finite-dimensional limit, with explicit spectrum in §5. Convergence refers to expectations of bounded tests. The same weak convergence holds for $b(1-\operatorname{Re}(U_j)_P)$ to half the squared vector length in the Gaussian description.

There are bounded scalar probes supported in three temporally disjoint slabs of width $O(L)$ with nonzero limiting two-point correlations and nonzero limiting third cumulant for $j\to\infty$. The latter occurs already for a quadratic observable of a Gaussian vector field. It does not certify interaction of the underlying fields.

For the positive transfer at infinite time write $\gamma(b;\mathbf n)$ for the all-sector gap per fine tick, on a finite spatial rectangle $\mathbf n$. Then
$$
  \boxed{\displaystyle
  \gamma(b;\mathbf n)\le C\ell^{9/16} b^{-1/16}
            \quad(\min_i n_i\ge b).}                                  \tag{3}
$$
This is an **upper** bound on the gap, uniform in volume. It shows why a strong-coupling argument giving a constant per-tick gap must lose that constant on approach to weak coupling. The side $L$ here is microscopic in physical units along the exponential refinement considered by Route A. No positive lower bound on $\gamma/a$ follows.

## 2. The comparison with one open cube

Choose $s=\lfloor(\alpha b/\ell^5)^{1/4}\rfloor$, $m=s-1$, with $\alpha$ a sufficiently small fixed number. Pack disjoint open cubes with $s$ vertices on each axis by taking consecutive intervals of $s$ vertices from zero and ignoring the final remainders. If there are $N$ full cubes, the number of remaining links and of omitted faces is $O(Ns^3)$, since the fraction outside full cubes is $O(s/b)\le O(1/s)$. As in [§4 of the pressure calculation](WILSON_SYM27_PRESSURE.md#4-tiling-and-reflection), the torus denominator is at least
$$
                   Z_r^N e^{-C N s^3\ell},
        \qquad r=r_*/\log^2(2m) .
$$
Here $Z_r$ is the free open integral on orbits with a representative in $\mathcal D_r$. This lower estimate only uses caps, Jensen and the first link moment bound (6) of the cube calculation. It does not require equal torus sides.

In the central half of each cube take $p\asymp(s/L)^4$ translations of the test on the same $L$ grid. Use the sum $H$ of these $p$ tests, with the same pattern and translations relative to every cube. Normalize the test to have absolute value at most one and fixed Lipschitz constant. On $\mathcal D_r$,
$$
        {\rm Lip}_{\|dA\|_2}(H)\le C\sqrt{bp},\qquad
   \log\mathbb E_r e^{t(H-\mathbb E_rH)}\le C t^2p.                    \tag{4}
$$

Here are details of the joint Lipschitz estimate. Use **one sequence of nested cubes** for the whole central region in the proof of [the derivative estimate (3)](WILSON_SYM27_PRESSURE.md#2-lipschitz-control-on-small-orbits). The final cube contains all the patterns and their paths. Starting from the central half and adding fixed collars back to the fine scale uses at most an additional $O(L)$ fine steps at the edges. Use the whole open cube for the first slice. In that proof the action stays $O(r^2)$ on the entire successive link cubes. The bounds (4) and (5) there use the joint $\ell^2$ norm of the curl derivatives, without any factor for the number of outputs. Consequently in the last Coulomb frame the link log variation has $\ell^4$ norm at most $C\|d\eta\|_2$ and the face variations have $\ell^2$ norm at most $C\|d\eta\|_2$. For a transported face the variation of its path conjugation costs at most $C\|d\eta\|_2$ times the length of its imaginary part, since paths have bounded length in final units. The squared lengths sum to $O(r^2)$ with bounded pattern multiplicity. The scalar test is invariant at the root, so the final Coulomb frame suffices. Cauchy over the $p$ terms gives (4) by the concentration estimate on the ball.

For $|t|\le1$ the contribution outside the ball to the free integral with insertion $e^{tH}$ is at most $\exp(p-c b r^2)$. Since $p\le C s^4$, $Z_r\ge e^{-C s^4\ell}$ and $b r^2\ge c s^4\ell/\alpha$ with constants independent of $\alpha$ for large $b$, this is at most $Z_r e^{-p}$. Thus the full free integral is bounded above by $2Z_r\exp(t\mathbb E_rH+C t^2p)$. Drop the omitted faces for the upper bound on the torus numerator. Use Jensen on the torus, where every term of the sum over all cubes has the same expectation $\mu_b(f)$ by translation invariance. For the two signs of $t$ this gives
$$
  \left|\mu_b(f)-p^{-1}\mathbb E_r H\right|
     \le C\left(|t|+\frac{s^3\ell}{p|t|}\right)
     \le C'\sqrt{L^4\ell/s},                                           \tag{5}
$$
optimizing for $L^4\ell/s$ small. Constants can depend on the fixed pattern and test. The omitted wall cost divided by $p$ tends to zero exactly in the range (1).

## 3. The Gaussian comparison inside the cube

On the ball let $G_r$ have density proportional to $e^{-b\|dA\|_2^2/2}$. Relative to it the correction to the negative log density of the slice is, up to an irrelevant constant,
$$
 W=b(S(e^A)-\tfrac12\|dA\|_2^2)
             -\log(\text{volume factor at }A/\text{factor at }0).
$$
By [§4 of the cube calculation](WILSON_CUBE_COULOMB.md#4-the-volume-factor-and-its-second-variation),
$$
 |W|\le C b(\|dA\|_2\|A\|_4^2+\|A\|_4^4)+C\|A\|_2^2.
$$
The first derivative of the log volume at zero vanishes by color symmetry. Both laws have centered log components by this symmetry and moments of order $q$ bounded by $C_q b^{-q/2}$ on each link by (2) and (3) of the cube calculation. Hence $\mathbb E\|A\|_4^4\le C s^4/b^2$ and $\mathbb E\|dA\|_2^2\le C s^4/b$ under either law. By Jensen the relative entropy of the restricted Wilson slice with respect to $G_r$ is at most $\mathbb E_{G_r} W-\mathbb E_r W\le C s^4/\sqrt b$. In particular, by the exponential variational inequality and (4) for $G_r$,
$$
 \left|p^{-1}\mathbb E_r H-p^{-1}\mathbb E_{G_r} H\right|
                      \le C\sqrt{s^4/(p\sqrt b)} .
$$
Indeed compare the tilted Gaussian law with density proportional to $e^{tH}$ to the slice using nonnegativity of relative entropy, then optimize in $t$ for both signs. In the unrestricted Gaussian $G$, $\sqrt b\,dA$ is standard normal on the range of the finite cube curl. Its squared norm has mean $O(s^4)$. Markov gives $G(\mathcal D_r^c)\le C s^4/(b r^2)=O(1/\ell)$, so the change to $G$ costs $o(1)$ for the averaged bounded test. Evaluate $H$ everywhere on this space by exponentiating links, with the prescribed polar fallback.

## 4. Linearizing the measurement and removing the free boundary

For each translated pattern, in the Gaussian frame take a fine dependency cube of side $O(L)$. Put $u^2=\sum |A_e|^2$ on its links. For $G$ we have $\mathbb E_G u^2\le C L^4/b$ by (3) of the cube calculation. If $u$ is below a fixed small threshold, the initial local action is at most $C u^2$, so the subsequent nested actions are $O(u^2)$. On all required links the maximal chord from identity at step $i$ is at most $C 2^i u$. In fact every path of the next polar average differs from the straight two-step path by $O(u)$ by square moves. Normalization costs another $O(u)$ and the straight chord is at most twice the preceding maximum. This proves the recursion in the original frame.

Write $F_i$ for the imaginary face field. The transported Taylor bound [§2, (3) of the action calculation](WILSON_SYM27_ACTION.md#2-passing-a-finite-quadratic-identity-through-parallel-transport) gives
$$
                 \|F_{i+1}-R F_i\|_2\le C 2^i u^2
$$
on the next inner domain. Indeed the squares of local face chords have $\ell^2$ norm $O(u^2)$, and replacing parallel transports by the identity costs at most $C2^iu$ times the $\ell^2$ norm of $F_i$. Initially $\|F_0-dA\|_2\le C u^2$. The norm of $R$ with restriction and zero extension is at most one. Summing the resulting geometric errors gives $C L u^2$ at the output, including the final fixed-length coarse paths to the root. Thus replacing (2) by $\sqrt b R^{(j)}dA$ costs in the expected bounded test at most
$$
                    C(L^4/b+ L^5/\sqrt b)=o(1).
$$
The first term pays the complement of the small-$u$ event. This argument takes place under the open Gaussian alone. For the actual Wilson prices use (5) also for a bounded Lipschitz function of the quaternion scalar parts, for example $1-\operatorname{Re}(U_j)_P$. The same proof of (4) applies with unscaled face derivatives. Hence these prices tend to zero in probability, and
$b(1-\operatorname{Re}(U_j)_P)=b|\operatorname{Im}(U_j)_P|^2/(1+\operatorname{Re}(U_j)_P)$ on the event where the denominator is positive. The tightness of the lengths in (2) follows by bounded Lipschitz truncation. This proves the price assertion once the limiting covariance is identified.

For one color let $\Pi_m$ be the finite cube projection on all curls. The compression of $\Pi$ to that cube is supported on this range, since restricting a curl gives a curl. Its eigenvalues are at most one, so $\Pi_m-\Pi|_{Q_m}$ is positive semidefinite. The full-grid multiplier of $\Pi$ is the projection on $D(k)\wedge\mathbb C^4$, $D_i(k)=e^{ik_i}-1$, of rank three almost everywhere. By symmetry every face diagonal is $1/2$. The trace of the difference is exactly
$$
   4m(m+1)^3-(m+1)^4+1-3m^2(m+1)^2=O(s^3).
$$
We used (3) of the cube calculation to identify the kernel of the curl with the gradients. Couple the Gaussian vectors by adding an independent noise with this difference covariance to the restricted infinite field. Applying $R^{(j)}$ to that noise on the required output region costs at most its total squared norm in expectation. All chosen translated patterns use the same coarse grid and have bounded multiplicity. Thus the change in the averaged Lipschitz test is at most $C\sqrt{s^3/p}=o(1)$ by Cauchy. This proves the comparison in §1 uniformly in the torus sizes.

## 5. The surviving correlations

In midpoint coordinates let $r_i(k)=\sin(k_i/2)$, $S=|r|^2$. In this section $r$ in Fourier expressions is a vector. By $R d=d B_{\rm lin}$ and the covariance recursion of [the symbol calculation](WILSON_SYM27_STIFFNESS.md#2-the-symbol-and-covariance-recursion), the one-color face covariance multiplier in face-center phases is
$$
                (r\wedge)\, A_j(k)\, (r\wedge)^*/S .
$$
The input projection is this expression with $A_0=I$. This also follows by applying the curl to transverse link Gaussians of covariance $A_j/(4S)$. These are locally integrable in momentum dimension four. From (1) of that calculation $0\preceq I-A_\infty\preceq(4/3)S I$ on the transverse space, with convergence in operator norm uniformly away from and up to the puncture. The face multipliers are bounded and converge almost everywhere, proving the asserted Gaussian limit for every finite pattern.

For face $12$ at spatial frequency $k=(k_1,k_2,k_3)$ let $u^2=\sum_{i=1}^3 r_i^2$ and $v^2=r_1^2+r_2^2$. The time-$t$ Fourier coefficient of the limiting covariance obeys
$$
   \left|C_t(k)-v^2
       \frac{\exp(-2|t|\operatorname{arsinh}u)}{u\sqrt{1+u^2}}\right|
                                  \le \tfrac43 v^2\qquad(u>0).          \tag{6}
$$
Indeed the numerator vector $r_1 e_2-r_2 e_1$ is transverse. Replacing $A_\infty$ by $I$ therefore costs at most $(4/3)v^2$ pointwise in the time momentum. Fourier expansion of $(u^2+(1-\cos w)/2)^{-1}$ by the geometric series gives the displayed leading term. The coefficient is real and continuous off $u=0$ by reflections, continuity at each finite depth and the uniform convergence.

Take any fixed integer $T$ sufficiently large to separate the fine supports of the temporal probes below. At a small nonzero frequency $(k_1,0,0)$ the coefficients $C_T$ and $C_{2T}$ are strictly positive by (6), since the displayed main term is of order $u$ and the error is of order $u^2$. There exist finitely supported real spatial weights $w_x$, $\sum w_x^2=1$, with
$$
 c_t=\int |\widehat w(k)|^2 C_t(k)\frac{d^3k}{(2\pi)^3}>0
                        \quad(t=T,2T).
$$
For example take a cosine of that frequency on larger and larger spatial cubes, normalized in $\ell^2$. The two modulated constant cubes concentrate their squared Fourier masses at the opposite frequencies by the geometric series, with vanishing cross integral by Cauchy on disjoint neighborhoods. Choose one sufficiently large cube and then keep it fixed.

Use the three times $0,T,2T$ in coarse units. At each time take the weighted sum $V_t$ of the vectors (2) on faces $12$, transported along spatial coarse paths to a common root on that slice. Compute a bounded test $f_t=\min(|V_t|^2,D)$ with fixed finite $D$. In the limit the three vectors are jointly Gaussian with three independent colors and time covariance $c_{t-t'}$ per color. For the untruncated squared lengths, Wick pairing gives
$$
 \operatorname{Cov}(|V_0|^2,|V_T|^2)=6 c_T^2,\qquad
 \kappa_3(|V_0|^2,|V_T|^2,|V_{2T}|^2)=24 c_T^2 c_{2T}.
$$
Both are positive. By dominated convergence the two corresponding truncated quantities are positive at one sufficiently large fixed $D$. The truncated functions and their finite products are bounded Lipschitz in the transported vectors, so the same strict limits hold under the Wilson law by §§2–4. Every coarse link used here depends only on a fine neighborhood of thickness $O(L)$, obtained by summing the doubled finite stencil ranges. All extra paths are spatial, so the temporal half-width is at most $h L$ for one fixed $h$ independent of the number of terms and of $T$. Take $T>2h+2$.

## 6. Passing to the actual transfer

At fixed finite spatial volume and $b$, correlations of the bounded probes on time rings converge as time length tends to infinity to those under the Perron ground state, by positive compact transfer with simple vacuum. All preceding estimates are uniform in that length above $b$ and the finite support requirement. Hence the positive limit for $\operatorname{Cov}(f_0,f_T)$ holds also along arbitrary sequences of these ground states satisfying (1) with $j\to\infty$. In infinite time the cut process is the stationary Markov chain obtained by the Perron transform. Conditional on endpoint cuts, the slabs separate. The probes are gauge invariant, so conditioning them at the two closest endpoint cuts gives centered gauge-invariant functions with $L^2$ norms at most $D$ after centering. Between these cuts the normalized transfer has norm at most $e^{-\gamma}$ on the centered space. Thus
$$
          |\operatorname{Cov}(f_0,f_T)|\le D^2
                      e^{-\gamma (T-2h)L}
$$
after enlarging $h$ by a fixed number of ticks for rounding if needed.

Set $R_b=b^{1/16}/\ell^{9/16}$. If (3) failed along a sequence with $\gamma R_b\to\infty$, take $L$ a power of two rounded down from $R_b/\min(\sqrt{R_b},\sqrt{\gamma R_b})$. Then $L\to\infty$, $L/R_b\to0$ and $\gamma L\to\infty$. This contradicts the strict covariance limit and proves (3).

The nonzero third cumulant of the bounded probe here has a free-field explanation. These results concern a shrinking physical length in the intended tuning. They leave open the lower gap estimate, existence and nontriviality at positive physical separation, and the identification of continuum Yang–Mills observables.
