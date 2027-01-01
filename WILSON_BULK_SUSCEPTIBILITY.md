# A quantitative bulk comparison and the scalar pressure response

29 December 2026 · Proof for review · [Bulk covariance](WILSON_BULK_COVARIANCE.md) · [Mirrors](WILSON_PERIODIC_MIRRORS.md) · [Finite calculations](scripts/wilson_bulk_mirror_checks.py) · [Record](data/wilson_bulk_mirror_checks.json) · [Lean deductions](UnifiedTheory/Audit/WilsonBulkMirror.lean)

## 1. Results

Use the notation of [the bulk comparison](WILSON_BULK_COVARIANCE.md#1-the-claim), with all estimates uniform over periodic Gibbs states in four dimensions. Define
$$
 \kappa(b)=b^2\liminf_{h\downarrow0}
          \frac{f(b+h)+f(b-h)-2f(b)}{h^2},\qquad
 e(b)=(\kappa(b)-9/2)_+ .
$$
This may be infinite. For each $0<\alpha<1/87$, $b$ sufficiently large, and almost every $p\ne0$,
$$
 \begin{split}
 \|D(p)(S_b(p)-\widehat G(p))D(p)\|&\le C_\alpha b^{-\alpha},\\
 \|S_b(p)-\widehat G(p)\|&\le C_\alpha b^{-3\alpha}s(p)^{-4}.
                                                                    \tag{1}
 \end{split}
$$
At **every** $b$ with $\kappa(b)<\infty$ the atom vanishes, and for every finitely supported vector of complex face weights $w$,
$$
 \left|\operatorname{Var}_\nu\sum_f w_f b X_f
             -\tfrac32\|P\operatorname{diag}(w)P\|_{\rm HS}^2\right|
       \le C_\alpha\big(b^{-\alpha}+e(b)\big)\|w\|_2^2 .           \tag{2}
$$
The exceptional couplings are controlled by
$$
     \frac1B\int_B^{2B}e(t)\,dt\le C B^{-1/29}.                    \tag{3}
$$
For example with $\alpha=1/90$ the full comparison has error $O(B^{-1/90})$ except on a set of relative length $O(B^{-1/29+1/90})$ in $[B,2B]$. There is no condition on the support size. The estimate is in infinite volume first. It does not give an upper bound at an arbitrary prescribed bare coefficient, and the exceptional-length statement on a dyadic interval cannot simply be transferred to every interval of length one.

## 2. How much of the pressure is available

Let $A_{\mathcal B}$ denote the total cell price on a cube as in [the reflection estimate (3)](WILSON_BULK_COVARIANCE.md#2-moments-the-local-limit-and-a-uniform-lower-comparison), temporarily writing $\mathcal B$ for that cube. Use the estimate at $h$ and $-h$, add, divide by $h^2$, and take the lower limit.
$$
            \operatorname{Var}_\nu(b A_{\mathcal B})
                         \le |\mathcal B|\kappa(b).                 \tag{4}
$$
For finite $\kappa$ this rules out the scalar atom because the scalar sum has multiplier $u$ at zero. Write $H$ for the density of the centered scaled cell sum. It is nonincreasing in each absolute angle by §3 of the bulk comparison. The normalized variance on the left of (4) is the integral of $H$ against four Fejér kernels centered at zero. For almost every $p$ with no zero component the smaller-angle rectangle has density at least $H(p)$ almost everywhere, by successive applications of the one-dimensional comparison and Fubini. The product kernels have mass tending to one there. Hence $H(p)\le\kappa(b)$ almost everywhere.

For (3) use the [direct pressure bounds (11) and (13)](WILSON_MEAN_DIRECT.md#6-a-separate-refinement-from-the-shared-walls). The second derivative measure $\mu=f''$ of the convex pressure on $[B,2B]$ satisfies
$$
 d\mu(t)\ \ge\ (9/2-C B^{-1/29})\,t^{-2}\,dt,
 \qquad -t f'_\pm(t)=9/2+O(B^{-1/29}).
$$
For the first assertion apply the finite bound on slightly overlapping intervals, then test with nonnegative smooth functions and pass to the limit. The second assertion follows by the integrated first derivative bounds. Almost everywhere $\kappa(t)=t^2\,d\mu_{\rm ac}/dt$ by differentiation of measures, since the second quotient averages against triangular kernels. The whole mass $\mu([B,2B])$ is at most $f'_+(2B)-f'_-(B)=9/(4B)+O(B^{-1-1/29})$. Subtract the displayed lower density and use $t^2\le4B^2$ to prove (3), allowing also a singular positive part.

## 3. Quantitative inputs in the bulk

Let $L=\lfloor(b/2)^{1/29}\rfloor$. With $J=C/L$ for a sufficiently large absolute constant we have
$$
       M_b-(\widehat G-J I)\,dp\succeq0,\qquad
       \sup_x\|C_b(x)-G(x)\|\le E,\quad E=C\log(2L)/L .           \tag{5}
$$
We give the passage from local boxes, as the finite statement in [the quantitative comparison](WILSON_QUANTITATIVE_COVARIANCE.md) has additional hypotheses that are unnecessary here.

Use the translated side-$L$ grid in the bulk lower estimate and its projection $P_L$. The only mean needed is $b\nu A=9/2+O(1/L)$, proved from the one-sided pressure estimates. Use the [interior chart construction](WILSON_MEAN_DIRECT.md#5-using-the-conditional-variance) and [the radial coupling](WILSON_QUANTITATIVE_COVARIANCE.md#2-an-independent-gaussian-part-in-each-box) at the given exterior. The local event that the scaled sum of all prices in a box is at most $L^5$ has complementary probability $O(1/L)$ by its mean. In the interior forest gauge this event is inside the comparison chart. There, on a successful draw, the vector of scaled variable prices is
$$
         \left(\tfrac12|z_f+r_f|^2\right)_f+\text{error},
                    \qquad \|\text{error}\|_1\le C/L .
$$
Here $z$ is a standard three-color Gaussian on the box curl range and $r$ is fixed given the boundary, orthogonal to that range. Only the variable rows are needed. Restrict the Gaussian to $\|z\|\le2L^{5/2}$. The probability of the chart times $e^{-C/L}$ is a valid acceptance factor there by the density comparison. Equivalently first draw the full Gaussian, then accept according to this factor and the radius condition. Use the residual actual law on failure. The failure probability averaged over exteriors is $O(1/L)$, and Gaussian polynomial moments lost to the radius restriction are exponentially small. One can work in any finite set of boxes and use only the marginal of $P_L$ needed for the calculation.

For $Y=\sum w_f Y_f$, let $R$ be the weighted centered Gaussian quadratic on successful boxes only, centered for the radial restriction. The conditional mean vanishes. Linear terms in $z$ have exactly zero pairing by parity. The Gaussian quadratic has second moment bounded by $C\|w_{\rm box}\|_2^2$, and its fourth moment by $C\|w_{\rm box}\|_2^4$ by diagonalizing its real and imaginary forms. Consequently the calculation of [the mixed term (5)](WILSON_QUANTITATIVE_COVARIANCE.md) gives, for fixed grid,
$$
 \left|\nu |R|^2-g_{P_L}(w)\right|
 +\left|\nu(\overline R Y)-g_{P_L}(w)\right|
 \le C\|w\|_2^2/L,\qquad
 g_D(w)=\tfrac32\|D\operatorname{diag}(w)D\|_{\rm HS}^2 .           \tag{6}
$$
Here expectations include the extra random variables. In particular $\nu|Y-R|^2\ge0$ and translation averaging give the lower estimate with $J$.

For the diagonal error, extend $z$ by the independent Gaussian on $P-P_L$ to give the full three-color Gaussian $g$. This is a field of coordinates, with no need for a square-summable sample. Average the grid offset uniformly. We then have for each face
$$
               \mathbb E\big|\sqrt{2bX_f}-|g_f|\big|^2\le C/L.     \tag{7}
$$
To check it, sum first per unit volume of the grid. The mean of $\|z\|^2/2$ on successful variable rows alone is at least $9/2-C/L$ per site by the rank per volume and the success rule. On success the quadratic sum is $\|z\|^2/2+\|r\|^2/2$ by orthogonality. Thus the mean budget bounds both the shifts squared on successes and the actual scaled prices on omitted faces by $C/L$ per site. The added Gaussian costs $O(1/L)$ by the rank deficit. The omitted box Gaussians have the same bound by the radial rule. Use $(\sqrt a-\sqrt c)^2\le |a-c|$ for the price errors. These counts per grid cell suffice by periodicity of the construction under grid translations. The uniform grid offset gives (7) since the sum over the six orientations is a sum of nonnegative terms.

Both squared radii in (7) have bounded exponential moments by the bulk cell estimate and Gaussian integration. Cutting at $C'\log(2L)$ in squared radius gives $\mathbb E|bX_f-|g_f|^2/2|^2\le C\log(2L)/L$. For a single-face reading the centered Gaussian quadratic of $g$ differs from $R$ in mean square by $O(1/L)$, by radial acceptance and the averaged variance deficit $g_P-g_{P_L}$ for the nested projections. Thus $\mathbb E|Y-R|^2\le C\log(2L)/L$. Equation (6) bounds the diagonal of the positive residual by this order. Cauchy–Schwarz applied to the residual at two arbitrary faces gives (5).

## 4. A direction for both the displacement and the phase

Fix $p\ne0$ and write $q=\max_j|e^{ip_j}-1|=2s(p)$. On a dyadic annulus $|x|_\infty\asymp R$, take a smooth partition into finitely many sectors on which $|x_l|\ge cR$ with fixed sign, $l$ depending on the sector. If $|e^{ip_l}-1|\ge q/2$, use direction $v=e_l$. Otherwise take a maximizing $j$ and, on subdivided sectors, use $v=e_l\pm e_j$ for which $|v\cdot x|\ge c'R$. For **both** signs,
$$
     |e^{i(p_l\pm p_j)}-1|\ge q-|e^{ip_l}-1|\ge q/2 .
$$
The subdivisions can use smooth cutoffs because the larger of $|x_l\pm x_j|$ is at least $|x_l|$. All $m$th differences of the partitions cost $C_m R^{-m}$.

By [the directional difference estimate (8)](WILSON_BULK_COVARIANCE.md#4-regularity-off-the-exceptional-characters), also valid for $G$ by taking the fixed-displacement limit, the order-$k$ difference of a localized kernel in the chosen direction is $O_k(R^{-k})$. Use the discrete product rule, increasing constants on bounded annuli. Summation by parts gives a bound $C_k q^{-k} R^{4-k}$ on its Fourier sum. The trivial bound from (5) is $C E R^4$. Summing the latter through $R=E^{-1/k}q^{-1}$ and the former beyond, for integer $k>4$, gives
$$
           \|S_b(p)-\widehat G(p)\|\le C_k E^{1-4/k}s(p)^{-4}.     \tag{8}
$$
For a rigorous identification the smooth annulus sum converges locally uniformly off zero, and distributionally to the original Fourier measure by testing against smooth functions. This proves the asserted representative there. In particular no exceptional character at a nonzero corner has to be deleted. Choose $k$ with $(1-4/k)/29>3\alpha$ to obtain the second line of (1).

## 5. The comparison angle

Write $a=b^{-\alpha/2}$, and $R_b(p)=S_b(p)-\widehat G(p)+J I\succeq0$. On $s(p)\ge c a$ equation (8) gives $R_b(p)\preceq C_{\alpha,c}a^2 I$. On $0<s(p)<a/16$, take a largest ordinary component and compare its raw diagonal densities to angle $a$ by [the even-clock bound (7)](WILSON_BULK_COVARIANCE.md#3-what-the-two-signs-of-reflection-give). At the comparison angle (8) bounds the full density by a constant. Thus
$$
                      s(p)^2 R_b(p)\preceq C_\alpha a^2 I.        \tag{9}
$$

For the odd diagonal clock of [the cell difference](WILSON_BULK_COVARIANCE.md#5-controlling-the-five-other-combinations-at-zero) replace $\theta$ by $a$ and leave transverse frequencies fixed. In the small region $|\theta|<a$, and the two preimages at the new angle have $s\ge c a$. Denote the cell-difference multiplier by $d_A(p)$ and the raw vector by $d$. The Gaussian cell variance is twice continuously differentiable with bounded derivatives. In fact the multiplier of $P$ is a smooth projection off zero with first derivatives $O(1/|p|)$ near zero by the curl symbol. These derivatives are square integrable, so $\sum_x |x|^2 |P_{(0,\alpha),(x,\delta)}|^2<\infty$ by Parseval. The cell multipliers are trigonometric polynomials. The real Gaussian cell variance is even in momentum and has zero first derivative at the origin. At the second preimage, within $O(a)$ of $\pi(e_i+e_j)$, both averaging factors vanish to at least first order in the distance from that point. Thus its Gaussian contribution is $O(a^2)$. Applying (11)–(12) of the bulk comparison at angle $a$ and (8) here gives
$$
 d_A(p)^* R_b(p)d_A(p)\le C_\alpha a^2 .
$$
The difference $d-d_A(p)$ is $O(s(p))$. Equation (9) bounds its squared norm in $R_b$ by $C_\alpha a^2$. The triangle inequality and the finite spanning set give $Q R_b Q\preceq C_\alpha a^2 Q$. Combining with (9) proves the first line of (1). This argument uses positivity of the **residual** when passing from a cell to a raw reading.

Finally assume $\kappa(b)<\infty$. The scalar cell multiplier $u_A$ equals $u+O(s(p))$. Its Gaussian density at zero is $9/2$ since $\widehat P$ is a rank-three projection almost everywhere, and again the change from that value is $O(s(p)^2)$. Equation (4) gives
$$
             u_A(p)^* R_b(p)u_A(p)
                    \le e(b)+C a^2 \qquad (s(p)<a/16).
$$
Use (9) for the change to $u$. The five other directions are already bounded, and outside the small region we have (8). Taking a trace in an orthonormal basis bounds the positive residual in every direction. This proves (2).

## 6. Consequence for ordinary-variance tests

For any sequence with $e(b)\to0$, arbitrary disjoint supports whose separation tends to infinity have normalized linear correlation tending uniformly to zero. Indeed the Gaussian kernel has vanishing absolute row tails and the full covariance error in (2) tends to zero. The Gaussian lower denominator $3\|w\|_2^2/64$ holds in the bulk by the [perpendicular-link argument](WILSON_DIRICHLET_VARIANCE.md#7-a-uniform-denominator-for-arbitrary-weights). The same conclusion applies at all $b\to\infty$ when both readings have zero sum among orientations at each site, by (1).

In the reflection Hilbert space take a centered linear reading with support in the positive time half and let $\sigma$ be its positive spectral measure in tick energies, using reflection at the bounding site wall. For any $\theta_b\to0$, choose $m\to\infty$ with $m\theta_b\le1$. The reflected correlation after $m$ further steps bounds $e^{-1}\sigma([0,\theta_b])$ from below. The preceding separation estimate bounds it by $o(1)$ times ordinary variance. This conclusion concerns **spectral weight** and leaves open the presence of arbitrarily low positive energies carrying a vanishing fraction of ordinary variance. A positive lower spectral edge would require an additional argument.

