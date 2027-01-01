# Which threshold counts can retain a positive physical energy?

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Threshold covariances](WILSON_ORIENTATION_COUNTS.md) · [Balanced counts](WILSON_BALANCED_COUNTS.md) · [Finite checks](scripts/wilson_count_bands.py) · [Record](data/wilson_count_bands.json) · [Lean](UnifiedTheory/Audit/WilsonCountBands.lean)

An ordinary count on a full line of plaquettes can depend on the empirical density of the entire lattice. Even if that density fluctuates too much for a variance comparison, it contributes the same term to three separated reflected pairings. Subtracting the pairings removes this uncertainty. On a full spatial slice there is a different improvement. To rule out count signals, the total count variance per four-volume can even grow by a small power of the Wilson coefficient.

## 1. Setup and results

Use the ordinary periodic $SU(2)$ Wilson four-cube, $V=n^4$, $4\mid n$, $b\to\infty$, $b^2/n\to0$. Assume the ordinary and diagonal transfers and uniformly bounded rectangular ratio $H$ of [Orientation curvature §1](WILSON_ORIENTATION_CURVATURE.md#1-exact-setting). We use the [direct action mean](WILSON_MEAN_DIRECT.md) and no prescribed recursion or upper bound on the action susceptibility. Let
$$
  B_f=\mathbf1_{\{b(1-\frac12\operatorname{Tr}U_f)\le t\}},
  \qquad
  \chi_n=V^{-1}\operatorname{Var}\sum_{\text{all }6V\text{ faces}}B_f .
$$
Use a common threshold $t$, allowed to vary in a fixed compact subinterval of $(0,\infty)$. A count $N=\sum_{f\in A}\epsilon_f B_f$ uses any $m$ distinct faces, with fixed signs $\epsilon_f=\pm1$. This includes all signs positive. Take $F$ to be a function of $N$ of modulus at most one, centered in the ordinary ring law. The face types, signs, support and test may vary with the mesh.

Use the positive [reflected transfer measure](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) on **signed tick energies**. Suppose the support lies in a time slab of width $r$, with $d=n-2r\to\infty$. Let $\theta_n\ge0$ tend to zero. The following statements hold uniformly over the indicated tests.

* **Full line.** Suppose the lower corners of the faces lie on a fixed number of coordinate lines, with arbitrary omissions. For every $u>0$,
  $$
          \boxed{\displaystyle
          \nu_F\{E\le\theta_n,\ d|E|\ge u\}\longrightarrow0.}     \tag{1}
  $$
  In particular if $d\ge c n$ at a fixed physical period, this excludes every closed positive physical band bounded away from zero. There is **no assumption on $\chi_n$**. This concerns counts of elementary plaquettes along a line, not the trace of a long ordered product of links. The proof also covers all supports satisfying (9) below.
* **Full spatial slice.** Suppose the lower corners lie on a bounded number of parallel coordinate hyperplanes. Then
  $$
            \boxed{\displaystyle
            \chi_n=o(b^{2/87})\quad\Longrightarrow\quad
                       \nu_F(E\le\theta_n)\to0 .}                  \tag{2}
  $$
  This includes zero and negative transitions. Thus even a nonzero finite excess over Gaussian count variance cannot sustain this signal. A surviving signal forces $\chi_n\ge c b^{2/87}$ along a subsequence. This additional upper bound is open under the rectangle assumptions alone. [The two-source calculation](WILSON_THRESHOLD_INSERTION.md#6-an-additional-choice-of-calendar-gives-saturation) gives a stronger conclusion with additional assumptions on a particular family.
* **Full two-dimensional plane.** With a bounded number of parallel coordinate two-planes the conclusion of (2) holds under the weaker condition $\log(2+\chi_n)=o(b^{2/87})$.

In the last two cases the entire integer count decouples in averaged total variation from all links at a distance tending to infinity in ticks. All spectral statements are absolute. A uniform lower bound on the ordinary variance gives the corresponding fraction bound. The power $2/87$ is a convenient explicit choice.

## 2. A uniform estimate for two indicator entries

Write $C_{fh}=\operatorname{Cov}(B_f,B_h)$. For the finite real curl projection $P$ let $g$ have three independent Gaussian components with covariance $P$, and let $C^G$ be the covariance of $B_f^G=\mathbf1_{\{|g_f|^2/2\le t\}}$. Set $L=\lfloor (b/2)^{1/29}\rfloor$. On the ordinary torus,
$$
                    \sup_{f,h}|C_{fh}-C^G_{fh}|\le C_*/L .         \tag{3}
$$
Below $C_*$ denotes a changing constant independent of the lattice and the count.

Use a uniformly translated packing of side $L$ with Dirichlet projection $Q\le P$, freezing all links outside the interiors. We recall the relevant facts from [Sparse links §§2–3](WILSON_SPARSE_LINKS.md#2-choosing-one-packing) and [the box construction](WILSON_QUANTITATIVE_COVARIANCE.md#2-an-independent-gaussian-part-in-each-box). Each box succeeds with conditional probability $\alpha_j$ with $\mathbb E(1-\alpha_j)=O(1/L)$. On success its scaled prices differ by at most $C_*/L$ from $|z_f+r_f|^2/2$, with $z$ a standard normal on the three-color Dirichlet range, restricted by $\|z_j\|\le2L^{5/2}$ in the box. The shift $r$ depends only on frozen links. Different boxes are conditionally independent. The probability a specified face is not strictly interior to one box is $O(1/L)$, and
$$
 \mathbb E[\mathbf1_{\{f\ {\rm interior}\}}\alpha_{j(f)}|r_f|^2]
       \le C_*/L,\qquad \mathbb E_{\rm tr}(P-Q)_{ff}\le C_*/L .
$$
These are the shift energy budget (4) in Sparse links, averaged over translations, and the rank loss bound. They use the upper bound on the **mean** at $b$ from [the interface count (13)](WILSON_MEAN_DIRECT.md). No pressure curvature estimate enters here.

For two distinct strictly interior faces the compression of $Q$ to those faces is at least $I/16$. Choose for each face one edge not in the other and independently prescribe the two curl values by this pair of interior edges. The resulting full curl has norm at most four times the norm of the given pair by the Fourier curl bound, giving a right inverse of norm at most four to the two-coordinate evaluation on the Dirichlet range. The single-face statement follows as well.

On joint success remove the radius restriction at exponentially small cost. Replacing actual bits by the corresponding ball tests costs $C_*/L$ by the bounded density of the three-dimensional Gaussian in a shell of squared-radius width $O(1/L)$, uniformly in the shift. The probability of the two centered balls as a function of the joint shift is even and has uniformly bounded second derivatives. Indeed integrate the Gaussian density derivatives, with all covariance eigenvalues between $1/16$ and one. Removing the shifts therefore costs at most $C_*(|r_f|^2+|r_h|^2)$ on the Gaussian side. In averaging, the probability of joint success is at most either individual $\alpha_j$, even for two faces in one box. This gives an error $O(1/L)$. On the same spectral interval the ball probabilities are Lipschitz in the covariance by differentiating the density. The norm of the compressed $P-Q$ is at most its trace. Average over translations, add the costs of missed faces and failures, and apply the same proof to the marginals. This proves (3), including the repeated-face case.

## 3. Small nonzero momenta

Use unnormalized Fourier sums of covariance kernels in displacement. They are the multipliers for the unitary transform on site coefficients. Put
$$
  \delta=L^{-1/9},\quad R=L^{1/8},\quad
  \beta=\delta^6=L^{-2/3},\quad
  \sigma(p)=\max_i|\sin(p_i/2)|.
$$
We claim for each diagonal entry $S(p)=\widehat C_{\alpha\alpha}(p)$ and $G(p)=\widehat C^G_{\alpha\alpha}(p)$ that
$$
    S(p)-G(p)\le C_*\big(\delta^2+\beta/\sigma(p)^2\big)
                               \qquad(p\ne0).                     \tag{4}
$$
Controlling a small positive frequency by a single larger one loses a power here. We use three interpolation points and a fourth point to bound the error.

### Modes away from the corners

Write $c,g$ for the position kernels of these entries and $|x|$ for shortest sup distance. The indicator covariance satisfies $|g(x)|\le C_*|P_{\alpha\alpha}(x)|^2$ by [the two-ball Gaussian estimate](WILSON_ORIENTATION_COUNTS.md#a-gaussian-projection-estimate-for-indicators). Thus
$$
                 \sum_{|x|\ge J}|g(x)|\le C_* J^{-4} .             \tag{5}
$$
Indeed apply the [third multiplier difference and sixth-power average](WILSON_PLAQUETTE_LIMIT.md#6-quantitative-bound-for-linear-readings) to each coordinate and take their union. This bound concerns the Gaussian projection only.

For $1\le q\le C_0/\delta$ the sum of the absolute $160$th differences of $c-g$ with step $2q e_i$ is at most $C_* L^{-1/2}$. On $\max_j\operatorname{dist}(x_j,(n/2)\mathbb Z)\le R$ use (3) at cost $C_* R^4/L$. Outside, the actual kernel costs $C_* R^4(q/R)^{80}$ by [the variable-step argument](WILSON_QUANTITATIVE_COVARIANCE.md#3-comparing-fourier-modes-away-from-the-corners). For an axial step the split into two good diagonal clocks, if required, retains at least 80 differences. The single-clock estimates apply to bounded bit insertions without any rescaling. The finitely many shifts by $O(q)$ are $o(R)$. The Gaussian cost outside is $C_* R^{-4}$ by (5). Since $q/R=O(L^{-1/72})$, all three costs are $O(L^{-1/2})$.

If some component of $p$ is at least $\delta$ away from $\pi\mathbb Z$, take $q=\lceil(\pi/6)/\operatorname{dist}(p_i,\pi\mathbb Z)\rceil$ for this component. The absolute Fourier difference multiplier is at least one. We obtain $|S(p)-G(p)|\le C_* L^{-1/2}$. If all angles are within $\delta$ of corners and one is near $\pi$ in absolute value, lower that angle to a grid angle in $[\pi-3\delta,\pi-2\delta]$. Use axial monotonicity of $S$ from [the reversal-even transfer proof](WILSON_ORIENTATION_COUNTS.md#3-exact-variance-comparison-for-this-contrast). The change of $G$ is $O(\delta^2)$ since it is even in that coordinate and (5) supplies a second moment. This proves (4) except near the origin.

### Interpolation in one coordinate

Assume all angles have absolute value below $\delta$ and $p\ne0$. Vary a maximizing component, denoting it by $v$ and writing $s=\sin^2(v/2)>0$. Hold the other angles fixed. On the strictly positive grid values of $s$, the transfer formula [following (10)](WILSON_ORIENTATION_CURVATURE.md#4-a-bound-on-all-four-dimensional-fourier-modes) represents $S$ by an affine function plus positive multiples of
$$
                               \frac1{a+s},\qquad a\ge0 .
$$
More precisely the contact-subtracted terms are nonnegative multiples of $(1-s)/[(1-r')^2+4r's]$ for ratios $0\le r'<1$. The $r'=0$ term is affine. For $0<r'<1$ absorb a positive scale and use $(1-s)/(a+s)=(1+a)/(a+s)-1$. The $r'=1$ term vanishes off zero. All interpolation identities below may be used first on finite partial sums of the contact-subtracted series and then passed to the limit at finitely many nonzero angles. This avoids splitting a possibly infinite constant off the full sum.

Take four grid angles nearest to $2\delta,3\delta,4\delta,5\delta$, respectively. Their values $s_j$ of $\sin^2(v/2)$ are of order $\delta^2$, with pairwise spacings and distances from $s$ bounded below by $c\delta^2$ for large $n$. Use $\mathcal I$ for ordinary quadratic interpolation at $s_1,s_2,s_3$. Its coefficients at $s,s_4$ are uniformly bounded. For $K_a(x)=1/(a+x)$,
$$
       K_a(x)-(\mathcal I K_a)(x)
                 =\frac{\prod_{j=1}^3(s_j-x)}
                          {(a+x)\prod_{j=1}^3(a+s_j)} .
$$
Multiply through by $a+x$ and evaluate the cubic at the three nodes and $-a$. The errors at $s$ and $s_4$ have opposite signs and their absolute ratio is at most $C_* \delta^2/s$, since $(a+s_4)/(a+s)\le s_4/s$. Hence
$$
         0\le S(s)-(\mathcal I S)(s)
           \le C_* \frac{\delta^2}{s}
                           ((\mathcal I S)(s_4)-S(s_4)).            \tag{6}
$$

The Gaussian $G$ is within $C_* \delta^4$ of a single quadratic polynomial in $s$ on all five angles. To see this, pair the reflected terms so the varying factor is $\cos(v x_i)$. Discard $|x|>\delta^{-1}$ by (5). Taylor expand to degree four in $v$ on the remaining points. The sixth-order remainder after summation is $O(\delta^4)$ because (5) gives $\sum_{|x|\le\delta^{-1}} |x|^6 |g(x)|\le C_* \delta^{-2}$. The second moment is bounded and the fourth truncated moment is $O(1+|\log\delta|)$. Substituting $v^2=4s+\tfrac43 s^2+O(s^3)$ and $v^4=16s^2+O(s^3)$ therefore gives the claimed error. At the four interpolation and comparison nodes the actual errors from $G$ are $O(L^{-1/2})=O(\delta^4)$. Inserting these estimates in (6) gives $S(s)-G(s)\le C_*(\delta^4+\delta^6/s)$. This proves (4).

## 4. From a frequency bound to an integer count

Write $T(p)=\widehat C(p)-\widehat C^G(p)$ as a six-by-six Hermitian matrix. By the [projection estimate (2)](WILSON_ORIENTATION_COUNTS.md#2-comparing-threshold-covariances-with-gaussian-ones), $T(p)\succeq-o(1)I$ uniformly. At the origin the five-dimensional sum-zero part of $\widehat C(0)$ is bounded by [the orientation comparison (9)](WILSON_ORIENTATION_COUNTS.md#3-exact-variance-comparison-for-this-contrast) and the spanning argument of §5 there. On the unit constant vector its value is $\chi_n/6$. Consequently $\operatorname{Tr}\widehat C(0)\le C_*(1+\chi_n)$. Axial monotonicity bounds all actual diagonal entries by their values at zero. Combining the two diagonal bounds, and bounding the norm of the adjusted positive matrix by its trace, yields
$$
            \|T(p)\|_{\rm op}\le o(1)+C_*\,M_n(p),\qquad
 M_n(p)=\begin{cases}
   \min(1+\chi_n,\,\beta/\sigma(p)^2),&p\ne0,\\
   1+\chi_n,&p=0 .
 \end{cases}                                                       \tag{7}
$$
Here the $o(1)$ includes $O(\delta^2)$. This matrix step uses the lower bound even when $\chi_n$ diverges.

Let $w_f=\epsilon_f/\sqrt m$ on $A$, zero elsewhere, with $\widehat w$ its unitary Fourier transform over base points. If
$$
                        \sum_p M_n(p)\|\widehat w(p)\|^2=o(1),       \tag{8}
$$
then $w^\mathsf T(C-C^G)w=o(1)$. By [conditional projection and coupling (5)](WILSON_ORIENTATION_COUNTS.md#coupling-to-the-projection-in-each-fixed-box), the conditional law of the centered and scaled count given distant links has expected squared transport distance tending to zero from the Gaussian threshold statistic. Thus its unscaled expected $W_1$ distance from the ordinary marginal is $o(\sqrt m)$. For $m\to\infty$ apply [the unit-translation smoothing argument](WILSON_ORIENTATION_COUNTS.md#4-recovering-the-exact-lattice-of-possible-counts). All coefficients of the unscaled count have magnitude one. Greedy packing and the conditional mixtures supply at least $cm$ independent fair bits except on an event of probability $o(1)$. Convolution by a uniform integer on a window of width $\epsilon\sqrt m$ costs $C_*\epsilon+o(1)$ in expected variation. The smoothed comparison costs $o(1)/\epsilon$. Send $\epsilon\downarrow0$. For bounded $m$ use [the direct sparse link bound](WILSON_SPARSE_LINKS.md#1-estimate). This proves the asserted decoupling and the full signed-band conclusion under (8) by placing a reflected copy at a diverging gap $l\le d/2$ with $l\theta_n\le1$.

### Coordinate slices

For a union of $h$ parallel coordinate planes of codimension $a$ split momentum into transverse and parallel parts $p=(q,k)$. At each fixed $k$, Cauchy–Schwarz in the transverse sites gives
$$
            \|\widehat w(q,k)\|^2
                \le\frac h{n^a}\sum_{q'}\|\widehat w(q',k)\|^2 .
$$
With $A_*=1+\chi_n$, the sum in (8) is therefore at most $C_*h$ times
$$
 \begin{cases}
    A_*/n+\sqrt{\beta A_*},&a=1,\\
    A_*/n^2+\beta[1+\log(1+A_*/\beta)],&a=2,\\
    A_*/n^a+\beta,&a\ge3 .
 \end{cases}
$$
Indeed separate $q=0$, bound $\sigma(p)\ge c|q|$ on the shortest angle representatives, and sum the decreasing radial majorant $\min(A_*,C_*\beta/|q|^2)$ over the other grid points. The normalized sum is bounded by a constant times the radial integral from zero to a fixed radius by using consecutive shells in sup norm, with $O(j^{a-1})$ points on shell $j$. Split the integral at $\sqrt{\beta/A_*}$. This proves (2) and the two-plane assertion since $\beta\asymp b^{-2/87}$ and $b^2/n\to0$. The displayed bounds also allow growing $h$ if the corresponding products vanish.

## 5. Removing the zero Fourier mode from the spectral test

Write $S(x)=\sum_\alpha w_{x,\alpha}$ for the sum over orientations. We now prove (1) under the general condition
$$
          \beta\sum_{p\ne0}\frac{|\widehat S(p)|^2}{\sigma(p)^2}
                                \longrightarrow0.                 \tag{9}
$$
This covers a bounded number of coordinate lines. For one line use the preceding codimension-three calculation with the origin excluded. For $q\ne0$ the cost is $O(\beta)$, and for $q=0,k\ne0$ use $1/\sigma(p)^2\le C_*n^2$ at cost $O(\beta/n)$. For several lines even in different directions, split disjointly between them and use Cauchy–Schwarz with the fixed number of pieces. No upper bound on the zero mode occurs in (9).

Let $w_0$ be the projection of $w$ onto the single vector constant in position **and** orientation. Its squared norm is $|\widehat S(0)|^2/6$. It tends to zero automatically. Indeed choose a real zero-mean cutoff $\varphi$ equal to one on the time slab, varying only in time with adjacent differences $O(1/n)$. Subtract from one a triangular tent on the complementary interval normalized to average one. This has bounded height since $r\le n/2$. By Fourier Cauchy–Schwarz,
$$
  \left|\sum_x S(x)\right|^2=|\langle\varphi,S\rangle|^2
       \le \frac{C_* V}{n^2}\sum_{p\ne0}\frac{|\widehat S(p)|^2}{\sigma(p)^2}.
$$
Here $\sum_p \sigma(p)^2|\widehat\varphi(p)|^2\le C_* V/n^2$ by the adjacent difference bound. Now $\beta n^2\to\infty$. For bounded $m$ the sparse argument already gives the stronger full-band result, so work with $m\to\infty$. Let $w'=w-w_0$. Put
$$
    U=w_0\cdot(B-\mathbb EB),\qquad Y'=w'\cdot(B-\mathbb EB).
$$
In particular $N/\sqrt m=Y'+U+\mathbb EN/\sqrt m$ and $\|w_0\|^2\le m/V$. Although this coefficient norm vanishes, we do **not** assume that $U$ tends to zero. The empirical fluctuation $U$ is unchanged by time translations and by time reflection, which permutes the faces of each type. In each Fourier mode split $w'$ into its orientation average and the sum-zero part. For the average use (7) and (9), with no average left at zero. On the sum-zero part [the uniform contrast bound (9)](WILSON_BALANCED_COUNTS.md) gives $o(1)$ in operator norm. Cauchy–Schwarz after adding the uniform $o(1)I$ lower-bound correction therefore gives $(w')^\mathsf T(C-C^G)w'=o(1)$.

We need a coupling in which the Gaussian approximation to $Y'$ is independent of a good approximation to $U$. Use the proof of [conditional coupling (4)–(5)](WILSON_ORIENTATION_COUNTS.md#coupling-to-the-projection-in-each-fixed-box), choosing the translation for $w'$ at fixed box side $J$, then retaining **only** boxes with a variable face in $A$. On discarded boxes $w'=-w_0$ on variable faces. Their lost projected variance is bounded by $C_*\|w_0\|^2$ since projected variances are dominated by $C^G$ on the original set of boxes and $\|C^G\|_{\rm op}$ is uniformly bounded by (5). The cross term identity in that coupling holds even for coefficients on frozen faces since the projected statistic has zero conditional mean.

Let $\mathcal B$ be all frozen links and let $Z=(w')^\mathsf T(B^G-\mathbb EB^G)$ be the full Gaussian statistic in this coupling. Its law is fixed independently of $\mathcal B$, and the expected squared distance from $Y'$ tends to zero in the successive limits $n\to\infty$, $J\to\infty$. With $U_*=\mathbb E[U\mid\mathcal B]$, conditional product structure and Cauchy–Schwarz within each finite box give
$$
       \mathbb E|U-U_*|^2\le C_J\|w_0\|^2=o(1)
$$
at each fixed $J$. Indeed only variable faces contribute and each box contains at most $C_J$ bits. The construction freezes every exterior record $\mathcal E$ at a distance tending to infinity, eventually for each $J$.

### Bounded tests and a common time-independent term

Take a test $f$ of the integer $N$ with modulus at most one. Fix $\epsilon>0$ and smooth the **test** by the mean of its translates by $0,\ldots,h-1$, $h=\lfloor\epsilon\sqrt m\rfloor$. Interpolate the resulting values linearly at points $k/\sqrt m$ to obtain $f_\epsilon$ with Lipschitz constant at most $C_*/\epsilon$ and modulus at most one. Its replacement cost against any exterior test $T$ of modulus at most one is
$$
 \left|\mathbb E[(f(N)-f_\epsilon(N/\sqrt m))T]\right|
                    \le C_*\epsilon+o(1)
$$
by the conditional binomial smoothing from §4. Define the deterministic function
$$
        \psi_\epsilon(u)=
           \mathbb E_G f_\epsilon(Z+u+\mathbb EN/\sqrt m)
$$
with the expectation over the fixed comparison law. This has the same sup and Lipschitz bounds. Replacing $(Y',U)$ by $(Z,U_*)$, conditioning on the frozen links and then replacing $U_*$ by $U$ gives
$$
   \limsup_n\sup_{|T|\le1,\ T\ \mathcal E\text{-measurable}}
           |\mathbb E[(f(N)-\psi_\epsilon(U))T]|\le C_*\epsilon . \tag{10}
$$
Indeed the additional cost is at most $(C_*/\epsilon)(\mathbb E|Y'-Z|+2\mathbb E|U-U_*|)$, which vanishes for fixed $\epsilon$ in the successive limits. All choices of packing yield the same Gaussian marginal in $\psi_\epsilon$. Equation (10) compares pairings and makes no claim of closeness of the two functions on one sample.

Let $C_F(j)$ be the reflected pairing of $F=f(N)-\mathbb E f(N)$ across a gap $j$ with both $j,d-j\to\infty$. Apply (10) to the reflected test as one slot, keeping the other as exterior. The resulting pairing is independent of $j$ up to $C_*\epsilon+o(1)$ in the upper-limit sense. In fact the replacement of the reflected slot is $\overline{\psi_\epsilon(U)-\mathbb E f(N)}$, exactly the same for all these gaps, by reflection invariance of the Gaussian reference and of $U$. The other slot can stay in its original location. There is no use of independence between $U$ and either count.

### Three separated gaps

Take integers $l\to\infty$ with $l=o(d)$ and $l\theta_n\to0$, and let $q=\lfloor(d-2l)/2\rfloor$. At the three gaps $l,l+q,l+2q$ the preceding common term cancels. Let $\epsilon\downarrow0$ after the upper limit. By the positive transfer representation,
$$
 \begin{aligned}
  0&\le C_F(l)-2C_F(l+q)+C_F(l+2q)\\
   &=\int e^{-lE}(1-e^{-qE})^2\,d\nu_F(E)\longrightarrow0 .
 \end{aligned}                                                     \tag{11}
$$
On $E\le\theta_n$ with $d|E|\ge u$ the multiplier is at least $e^{-l\theta_n}(1-e^{-u/3})^2$ eventually, since $q\ge d/3$. This proves (1). In particular the proof does not estimate the contribution of $|E|=o(1/d)$ by a heat test which vanishes at zero. The common time-independent term explains precisely why this restriction remains.

The [finite checks](scripts/wilson_count_bands.py) test the interpolation, lattice frequency weights and three-gap identity. The [Lean declarations](scripts/CheckWilsonCountBands.lean) check individual inequalities and finite spectral identities. The measure comparisons, the limiting statements and the numerical constants implicit in asymptotic estimates are analytical.
