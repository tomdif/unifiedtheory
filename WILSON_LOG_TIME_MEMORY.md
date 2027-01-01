# Interior memory after a logarithmic time of Wilson updates

30 December 2026 (New York) · Conditional implications for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Rate comparison](WILSON_TAPERED_HEAT.md) · [Weighted signs](WILSON_INTERIOR_PRESSURE.md) · [An alternative symmetry test](WILSON_INVARIANT_SLOW_COUNT.md)

## 1. A test on the interior with all other links frozen

Use the ordinary periodic isotropic $SU(2)$ four-cubes with $d$ ticks per physical unit and physical side $P$. Throughout, an ordered upper limit first refines the mesh at fixed $P$, then sends $P$ to infinity on the same family. The auxiliary radius $R$ goes to infinity **last**. Fix $c>0$ and put $t_R=c\log R$. This is the time of a stochastic process with one-link rate $d^2$.

Let $B_R$ be all links with midpoints in a cube of physical maximum radius $R$ about the origin, $Z$ the exterior, $P_B$ averaging over $B_R$ given $Z$. Write
$$
       L=d^2\sum_i Q_i,\quad L_B=d^2\sum_{i\in B_R} Q_i,\quad
       S_t=e^{-tL},\quad S_t^B=e^{-tL_B}.
$$
In every experiment start at Wilson equilibrium. Use arbitrary real $|F|\le1$ in a fixed box in positive physical time, translating the origin of the experiment as necessary. Set $G=2^{-8}(1-\tau_2)^8F$ with $\tau_2$ translation by two physical time units. The support bound for this difference is fixed. For some fixed $\beta>0$ we need the following **open** estimate.
$$
  \overline{\lim}\ \|S_{t_R}^B G-P_B G\|^2
                          \le R^{-\beta+o(1)}.                      \tag{1}
$$
It suffices along an unbounded sequence of $R$. Require it for the bounded local families used in [the selected-field passage](WILSON_LOCAL_TO_SELECTED.md#1-statement) with the same $c,\beta$. The error exponent may depend on the family. The left side is the part of the prediction still varying inside the cube once its exterior is fixed.

Use the [exterior estimate (1)](WILSON_EXTERIOR_MEMORY.md#1-a-quantitative-bound-without-selecting-a-tail) with the history, pressure and continuation inputs stated there. For the field conclusion keep the separate transfer, primary sampling and reconstruction assumptions of the selected-field passage. Under these hypotheses (1) would imply
$$
    \boxed{\displaystyle m_{\rm selected}\ge
                          \sqrt{\min(1,\beta)/(3c)}.}                \tag{2}
$$
One may instead use the [separator bound (4)](WILSON_INTERIOR_PRESSURE.md#4-a-prediction-bound-without-a-spacing-loss) with its own inputs. It changes $C/R$ below to $C\log(2R)/R$ without changing (2).

**Proof.** The full exterior of $B_R$ is contained in the record of links starting outside radius $R-1$ for large $d$. Projection contraction and the exterior estimate give $\overline{\lim}\|P_B G\|^2\le C/R$. The [local comparison (1) and splitting (7)](WILSON_TAPERED_HEAT.md#6-consequences-for-a-local-conditional-experiment) give
$$
  \overline{\lim}\ \|S_{t_R}G\|^2
        \le C/R +\overline{\lim}\ \|S_{t_R}^B G-P_B G\|^2
                              +O_A(R^{-A})                           \tag{3}
$$
for every fixed $A>0$. Indeed the rates agree in a buffer of width at least $R/2$ about the fixed support box, and the comparison is applied at $2t_R$. It works for all the translated tests centered in the inner quarter of $B_R$ with a common bound on support size.

Pass to any ordered weak limit of the compactified diagonal spectral measures of $L$ on $G$. At each fixed $R$, the multiplier $e^{-2t_R x}$ is continuous with value zero at infinity. Thus the mass of $[0,a]$ is at most $R^{2ca-\min(1,\beta)+o(1)}$. Sending $R$ to infinity excludes the entire interval $[0,\min(1,\beta)/(2c))$ **including zero**. This proof needs neither the generator inequality on every bounded reading nor a one-center repair of arbitrary small-energy readings.

For completeness, take the reflected pairing of $G$ with its translate by $j$ positive physical units. The two supports have time separation at least $j-o(1)$ at sufficiently large periods. Reflection and translation commute with $L$, so spectral Cauchy–Schwarz gives the same support exclusion for each limiting cross measure. The [wave bound](WILSON_LINK_WAVE_CONE.md#1-a-limiting-matrix-element) yields an absolute bound $2\exp(-j\sqrt{\min(1,\beta)/(3c)})$. In the original reflected positive measure of $F$ this pairing integrates $2^{-16}(1-e^{-2E})^{16}e^{-jE}$ at signed physical energy differences $E$. Its multiplier is positive on every compact positive band. Sending $j$ to infinity rules out all such bands strictly below (2), and the [passage to the selected field](WILSON_LOCAL_TO_SELECTED.md#1-statement) gives the claim. Complex probes reduce to real and imaginary parts by positivity.

## 2. Retaining a binary record instead of every possible reading

Here is a separate sufficient test using only a record at the start and an ordinary endpoint of the stopped evolution. It permits large variation between boundary values. Use the [weighted sign hypotheses](WILSON_INTERIOR_PRESSURE.md#1-uniform-weights-in-four-directions) and the [boundary information assumptions](WILSON_EXTERIOR_PREDICTION.md#2-the-information-capacity-of-a-physical-boundary), in addition to the field passage. The boundary assumptions can be dropped for the unconditional version below.

In the central part of $B_R$ use a four-dimensional grid of $M\asymp R^4$ centers at fixed sufficiently large integer spacing depending only on the support size. Leave enough room for all the shifted readings to lie inside radius $R/4$. With $X_0$ an equilibrium field and $X_t$ the field at time $t$ under $S_t^B$, generate signs $U_i$ independently given $X_0$ with means $G_i(X_0)$, the translates of $G$. Keep their coins private, independent of the dynamics. Let $Y=X_{t_R}|_{B_R}$. Natural logarithms are used.

For a fixed $R$ and any record $W$ generated independently of the coins given $X_0$, the [weighted prediction estimate (3)](WILSON_INTERIOR_PRESSURE.md#4-a-prediction-bound-without-a-spacing-loss) gives
$$
      \overline{\lim}\ \frac1M\sum_i
                   \|\mathbb E[G_i(X_0)\mid W]\|^2
         \le \frac{C}{M}\ \overline{\lim}\ I(U;W).                  \tag{4}
$$
The entropy proof only uses the sign marginal and conditional independence of the coins, so $W$ need not be an exterior. To eliminate the truncation error in that estimate, fix the finite grid at this $R$, perform the ordered limits for each fixed truncation, then send the truncation to infinity. The constant is independent of $R$. In particular no uniform bound on the information in two complete continuous-time configurations is needed. Such configurations may share untouched continuous link values at finite mesh.

With $W=(Z,Y)$ the predictions in (4) are $S_{t_R}^B G_i$ evaluated at the last configuration, by stationarity and reversibility. The chain rule and the [boundary estimate (2)](WILSON_EXTERIOR_PREDICTION.md#2-the-information-capacity-of-a-physical-boundary) give
$$
   I(U;Z,Y) \le C R^3\log(2R)+ C M R^{-10}+I(U;Y\mid Z).
$$
All the full-heat prediction norms are equal by translation. Comparing the stopped and full squared norms by (1) of the rate argument, then averaging, proves
$$
 \boxed{\displaystyle
  \overline{\lim}\ \|S_{t_R}G\|^2\le C\left[
       \frac{\log(2R)}R+\frac1{R^4}\ \overline{\lim}\ I(U;Y\mid Z)
                                                   \right].}       \tag{5}
$$
Consequently $I(U;Y\mid Z)\le R^{4-\beta+o(1)}$ in ordered upper limit suffices for (2). There is no division by a possibly small variance. For example, information of order $R^3$ times any fixed power of $\log R$ would give $m_{\rm selected}\ge1/\sqrt{3c}$. The bound on the **interior** information is missing. The known bound here applies only to the exterior contribution.

**Unconditional alternative.** One can charge just $I(U;Y)$ with no boundary hypothesis. Indeed the predicted norm given $Y$ differs negligibly from the one given $(Z,Y)$. Run a comparison evolution stopping in the concentric cube of radius $R/2$. Its prediction is a function of $Y$, because each conditional expectation uses only incident plaquettes, all the needed neighboring links are in $B_R$, and the exponential is a norm limit of polynomials. Both stopped evolutions agree in a buffer of width at least $R/5$ around each support. The first line of [the rate comparison](WILSON_TAPERED_HEAT.md#1-a-comparison-with-the-entire-exterior-frozen) gives $O_A(R^{-A})$ norm error. The best $Y$-measurable approximation is the conditional mean. Hence (4) gives
$$
      \overline{\lim}\ \|S_{t_R}G\|^2
           \le C R^{-4}\ \overline{\lim}\ I(U;Y)+O_A(R^{-A}).       \tag{6}
$$
An upper bound $R^{4-\beta+o(1)}$ now yields $\sqrt{\beta/(3c)}$ without the cap at one. This version tests only finite interior records. It does not discard information shared through their common exterior.

## 3. A sufficient sum over conditional rates

The following bound is independent of the choice of probe. Choose the grids in §2 with $M\le C_0R^4$ for a common constant, for example by keeping the spacing at least four. Fix the exterior $Z=z$. On the conditional probability space let $T_z=\exp(-t_R L_{B,z})$. Define
$$
     \mathcal D_z(R,c)=\sup_{\substack{v_1,\ldots,v_J\ {\rm orthonormal}\\
                             J\le 2^{\lceil C_0R^4\rceil}}}
                       \ \sum_{j=1}^J\|T_z v_j\|^2 .
$$
This finite sum is at least one by constants. It is well-defined even if the operator is not trace class. At finite mesh the conditional densities are positive continuous in the interior and pins relative to product Haar, so square-root identification with a fixed separable space gives measurability by taking the supremum over a countable dense family of frames. Equivalently this is the upper variational sum of $T_z^2$ with the indicated number of directions.

One has the finite inequality
$$
                    \boxed{ I(U;Y\mid Z)
                                    \le\mathbb E_Z\log\mathcal D_Z(R,c).} \tag{7}
$$
For almost every $z$, write $p_u(x)$ for the probability of sign string $u$ given initial interior $x$ and $\pi_u$ for its conditional mean. Omit zero probabilities. The density of $(U,Y)$ relative to the product of its conditional marginals is $T_z p_u(y)/\pi_u$. Jensen applied under the joint law bounds its relative entropy by the log of
$$
                        \sum_u\|T_z(p_u/\sqrt{\pi_u})\|^2 .
$$
The map from Euclidean coefficients $a_u$ to $\sum_u a_u p_u/\sqrt{\pi_u}$ is a contraction by conditional Jensen and has rank at most $2^M$. Diagonalizing the product of this map with its adjoint proves the bound by $\mathcal D_z$. Average **after** taking the logarithm. The same estimate holds with the sum restricted to gauge-invariant directions for interior gauge-invariant probes since each $p_u$ is then invariant under transformations fixing the pins.

Under the stated hypotheses the single estimate (8) would imply (2).
$$
        \overline{\lim}\ \mathbb E_Z\log\mathcal D_Z(R,c)
                                      \le R^{4-\beta+o(1)} .        \tag{8}
$$
It allows exponentially many very slow directions provided their log count has the indicated power saving. For a bound on the sum above a chosen spectral threshold $\Lambda$, the cost is at most $2^{\lceil C_0R^4\rceil}e^{-2t_R\Lambda}$. For instance $\Lambda=(1+\lceil C_0 R^4\rceil)\log 2/(2t_R)$ makes this part at most $1/2$. The remaining sum below this threshold is still required. Bounding only the number of rates near zero does not control (8).

## 4. Scope

All three tests use true pinned dynamics or its endpoint. They concern large regions of the unmodified fine Wilson law. The localization step and (7) are independent of the continuum reconstruction. The pressure and information inputs of §2 are separate conditional estimates. The finite checks in [the product script](scripts/wilson_invariant_product_checks.py) include exact bit prediction in sign rings. They do not verify any of the open Wilson bounds.
