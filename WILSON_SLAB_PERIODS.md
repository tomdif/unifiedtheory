# A two-period upper bound on low-energy Wilson signals

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier signed-band estimate](WILSON_ENTROPY_SEED.md#signed-spectral-mass) · [Strong coupling](WILSON_SHIFTED_RESOLVENT.md) · [Exact examples](scripts/wilson_slab_periods.py) · [Record](data/wilson_slab_periods.json) · [Lean](UnifiedTheory/Audit/WilsonSlabPeriods.lean)

## 1. What to measure

Fix the spatial torus and the coefficient $b$ of the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson action. Change only the time period. Use all sectors, probability Haar and the [positive transfer and reflected insertion](WILSON_RARE_BAND.md#1-a-bounded-test-between-two-low-states). Let $Z_s$ be the **ordinary** partition integral with time period $s$. For a real reading $F$ in a slab of width $w$ and $s>2w$, measure
$$
    m_s=\mathbb E_s F,\qquad
    C_s=\mathbb E_s[(F-m_s)(\theta F-m_s)] .
$$
Here $\theta F$ is the reflected reading on the adjacent slab, with the two copies touching at a cut. Thus $0\le C_s\le\operatorname{Var}_s F$. At width zero $C_s$ is the variance. Use the same function on both periods, with finite second moments. Its support can cover the spatial volume.

Let $B_L(\mu)=\nu_{F-m_L}((-\infty,\mu))$ for $\mu>0$, with signed transfer-energy differences in lattice units. A bound requiring **no gap assumption** is
$$
 \boxed{\displaystyle
 B_L(\mu)\le (1+e^{L\mu})
 \left[C_L-\frac{Z_{2L}}{Z_L^2}
               \big(C_{2L}+(m_{2L}-m_L)^2\big)\right].}            \tag{1}
$$
All terms on the right are ordinary Wilson observables or partition integrals. Doubling means $(L,\mathbf M)\to(2L,\mathbf M)$ with the same spatial lengths $\mathbf M$. An overall normalization per site cancels. The squared difference of the means must be **subtracted** along with the doubled covariance. For a rare indicator, divide by $m_L(1-m_L)$ to test its fraction of the original variance whenever that variance is positive.

There are two extensions. First choose another integer time $0<t\le L$ with trace defined. Put
$$
 \rho=\frac{Z_{L+t}}{Z_L Z_t},\qquad
 D_a=a C_L-\rho\big(C_{L+t}+(m_{L+t}-m_L)^2\big).
$$
Use $a=1$ or any upper bound on the largest thermal probability at time $t$. For instance $a=(Z_{kt}/Z_t^k)^{1/k}$ works for every positive integer $k$. Then
$$
 \boxed{\displaystyle
   \left[a-\frac{1}{1+e^{-t\mu}}\right]_+ B_L(\mu)
   \le \int\left[a-\frac{1}{1+e^{-tE}}\right]_+\,d\nu_{F-m_L}(E)
   \le D_a .}                                                     \tag{2}
$$
Only use the first inequality to divide when the bracket is positive. Smaller $a$ can help by removing a contribution common to all columns. For $a=1$, the integrand is $1/(1+e^{tE})$. In particular the mass at **nonpositive** differences is at most $2D_1$. Formula (1) takes $t=L$.

Second, if a gap and a trace bound are available, [§4](#4-observations-up-to-half-the-period) extends the exponential estimate from $w\le L/4$ to **every** $2w<L$. That result covers the [three certified ranges](WILSON_SHIFTED_RESOLVENT.md#1-result-and-scope) under their analytic inputs.

## 2. Proof at arbitrary coupling

Divide the transfer by its Perron eigenvalue. Let $1=\lambda_1\ge\lambda_2\ge\cdots>0$ be its positive eigenvalues, $E_j=-\log\lambda_j$, $z_s=\sum\lambda_j^s$ and $p_j(s)=\lambda_j^s/z_s$. Let $A$ be the insertion kernel for $F$ in the same units, including the boundary half weights. At $w=0$ use multiplication by $F$. In a real eigenbasis put
$$
 Q_{ij}=\frac{\lambda_j^{L-2w}}{z_L}
       \left|A_{ij}-m_L\lambda_j^w\mathbf1_{i=j}\right|^2 .
$$
The [touching trace](WILSON_ENTROPY_SEED.md#signed-spectral-mass) gives $C_L=\sum Q_{ij}$. Include all rows and positive columns. A null row can contribute to the contact term but has no finite signed energy. The measure at finite energy is the sum over positive pairs with $E=E_i-E_j$. For the longer ring use the same centering $m_L$ first. The unnormalized column weights gain $\lambda_j^t$. Changing its mean back to $m_{L+t}$ gives the exact identity
$$
  \rho\big(C_{L+t}+(m_{L+t}-m_L)^2\big)
    =\sum_{ij}p_j(t)Q_{ij},\qquad
   D_a=\sum_{ij}(a-p_j(t))Q_{ij}.                                \tag{3}
$$
The common eigenvalue scale cancels in $\rho$. This explains the mean correction. All the weights on the right of the second identity are nonnegative.

For $i\ne j$ with positive eigenvalues,
$$
      p_j(t)\le\frac{\lambda_j^t}{\lambda_i^t+\lambda_j^t}
                =\frac{1}{1+e^{-t(E_i-E_j)}}.
$$
This also covers distinct eigenvectors at equal energy. For the diagonal write $x_j=A_{jj}\lambda_j^{-w}-m_L$, so $\sum p_j(L)x_j=0$. We claim
$$
      \sum_j p_j(t)p_j(L)x_j^2
                     \le\tfrac12\sum_j p_j(L)x_j^2 .              \tag{4}
$$
For $t=L$, expand the nonnegative sum $\sum_{j\ne k}p_j(L)p_k(L)(x_j+x_k)^2$. It is $2\sum_j p_j(L)x_j^2-4\sum_j p_j(L)^2 x_j^2$.

For general $t\le L$, let $b_1=p_1(t)$. If $b_1\le1/2$ the claim is immediate. Otherwise $p_1(L)\ge b_1$ by monotonicity of the Perron probability. In the nonzero variance case, centering and Cauchy–Schwarz imply
$$
         u=\frac{p_1(L)x_1^2}{\sum_j p_j(L)x_j^2}
                         \le1-p_1(L)\le1/2 .
$$
All other probabilities at time $t$ are at most $1-b_1$. The ratio in (4) is therefore at most $b_1u+(1-b_1)(1-u)\le1/2$. Together with $p_j(t)\le a$ this proves the zero-energy diagonal estimate in (2). Summing proves (2) and (1). The argument extends by truncating $F$ in both second moments, using the touching covariance bound on differences.

The factor in (1) is sharp given only this spectral calculation. On a two-level list with $\lambda_2/\lambda_1$ just above $e^{-\mu}$, take the only nonzero insertion entry to be $A_{21}$. Then $D_1/B_L=p_2(L)$ tends to $1/(1+e^{L\mu})$. For $w\ge1$ this example works on a two-state comparison chain. Take $h=(1,1)/\sqrt2$, $u=(1,-1)/\sqrt2$, $K=hh^{\mathsf T}+\lambda_2 uu^{\mathsf T}$ with $0<\lambda_2<1$. The endpoint mark $F(x,y)=u_x h_y/(K^w)_{xy}$ produces that insertion, and a common rescaling gives a bounded reading. This is a comparison chain. Sharpness among Wilson observations is open.

## 3. A finite window and an error estimate

The next comparison can avoid the factor $e^{L\mu}$ if the low matrix elements are accessible. Pick $0<\alpha<1$ and write
$$
 J=\{j:p_j(L)>\alpha\},\quad I=\{i:p_i(L)>\alpha e^{-L\mu}\},
 \quad M=\sum_{j\in J}p_j(L),\quad N=1-M .
$$
For $j\in J$, every row of the band is in $I$. Define $W_L$ by retaining only columns in $J$ in the band sum and minimizing over a common subtracted constant in place of $m_L$. This is zero for $J$ empty. Otherwise the minimizer is
$$
     m_J=M^{-1}\sum_{j\in J} p_j(L)\lambda_j^{-w} A_{jj}.
$$
As a quadratic form in the mark, $W_L$ has rank at most $|J||I|-1$ for nonempty $J$. There are at most $1/\alpha$ columns and $e^{L\mu}/\alpha$ rows, with one common diagonal direction removed. At fixed physical period and physical threshold these counts have no dependence on lattice spacing. They can still grow rapidly with physical volume.

### Using only the original normalization

Take $t=L$ in (3). For $M>0$,
$$
  0\le B_L(\mu)-W_L\le \frac{D_1}{M(1-\alpha)} .                  \tag{5}
$$
Indeed the difference is the omitted band weight plus $M|m_J-m_L|^2$. Since the diagonal is centered across both groups, the latter term is at most $N/M$ times the omitted diagonal weight, by Cauchy–Schwarz. Every omitted column pays at least $1-\alpha$ in (3). The same proof gives $D_a/[M(a-\alpha)]$ for $a>\alpha$. The measured purity $\rho=\sum p_j(L)^2$ gives $M\ge(\rho-\alpha)/(1-\alpha)$ by bounding the squares separately. Hence a lower bound on $M$ need not require individual eigenvalues. The value of $W_L$ still requires low-state information.

### Using a shorter period

For $2w\le T<L$, $T>0$, define $B_T$ by the positive eigenvalue pairs with the same threshold, centered at $m_T$. At $T=2w$ this is just a restricted squared norm. The squared Hilbert–Schmidt norm of the centered insertion divided by $z_T$ is the glued covariance on the two slabs. It includes possible null rows and columns. In particular $B_T\le\operatorname{Var}_T F$ also at equality. Use finite second moments on both periods.

If $y\in[0,1]$ bounds $\lambda_j$ on omitted columns, put $r=y^{L-T}$. Then
$$
 \boxed{\displaystyle
  B_L(\mu)-W_L
       \le (rM+N)\frac{z_T}{z_L} B_T
       \le r\left(\frac{z_T}{z_L}\right)^2 B_T .}                  \tag{6}
$$
The second inequality follows from $z_L M\le\sum_{j\in J}\lambda_j^T$ and $z_L N\le r\sum_{j\notin J}\lambda_j^T$.

For the first inequality use the Hilbert space of square-summable coefficients on the band. Let $b_s$ be the diagonal vector with entries $\lambda_j^{s/2}$. The uncentered vector at $s$ has entries $\lambda_j^{(s-2w)/2}A_{ij}$. Centering projects off $b_s$ since the band contains every diagonal. Multiplication $D$ on column $j$ by $\lambda_j^{(L-T)/2}$ carries both uncentered vectors and $b_T$ to their counterparts at $L$.

Let $Q$ project onto the subspace orthogonal to $b_L$ and to all vectors supported on $J$ orthogonal to $b_L$ there. Acting on the uncentered vector at $L$, it has squared norm $z_L(B_L-W_L)$. If $x$ is the centered vector at $T$, the same residual is $QDx$ and $\|x\|^2=z_T B_T$. A unit vector in the range of $Q$ is parallel to $b_L$ on $J$. Orthogonality on the whole band forces its squared length $u$ there to satisfy $Mu\le N(1-u)$ by Cauchy–Schwarz, so $u\le N$. Applying $D$ to this vector gives squared norm at most $u+r(1-u)\le N+rM$. By duality this proves (6), also when one group is empty.

To express the last bound in (6) using only ordinary integrals, use $\lambda_j^L\le\alpha z_L$ on omitted columns. Since $z_L\ge1$, we can drop the extra factor $z_L^{-(1-T/L)}$ after substitution to get
$$
       B_L(\mu)-W_L
          \le \alpha^{1-T/L}
          \left(\frac{Z_T}{Z_L^{T/L}}\right)^2
          \operatorname{Var}_T F .                               \tag{7}
$$
This remains true if $\alpha z_L>1$. For instance $T=L/2$ gives the square root of $\alpha$ divided by the ordinary time-doubling purity at $T$, times the shorter variance. A positive lower bound on that purity at fixed physical size gives a uniform finite rank at any fixed absolute accuracy on bounded readings. No such lower bound at arbitrarily large physical sizes is assumed.

## 4. Observations up to half the period

Assume a simple Perron state and a lattice gap at least $g>0$ on the spatial cube of side $L$. Suppose also that
$$
                S_s=z_s-1\le e^{-gs}\qquad (s\ge L/2)
$$
for integer times. These are precisely the estimates of [the shifted comparison](WILSON_SHIFTED_RESOLVENT.md#1-result-and-scope) for $L\ge280$ under its assumptions. The [finite-size test](WILSON_FINITE_ENTROPY.md#1-statement) gives them at any coefficient satisfying the indicated purity or pressure criterion, for its stated size range.

Take just the Perron column in (6) and $\mu=g$. This choice of $J$ is possible since the top probability is strictly largest. Its only band entry is diagonal and $W_L=0$. Taking $y=e^{-g}$ gives, for every allowed $T$,
$$
        B_L(g)\le
           \frac{(e^{-g(L-T)}+S_L) z_T}{z_L^2}
                      \operatorname{Var}_T F .                    \tag{8}
$$
For $2w\ge L/2$ use $T=2w$. Then (8) is at most
$e^{-g(L-2w)}(1+e^{-2gw})^2\operatorname{Var}_{2w}F/z_L^2$.
For $2w\le L/2$ use [the column bound](WILSON_ENTROPY_SEED.md#signed-spectral-mass) at $L-2w\ge L/2$. Its numerator is at most $e^{-g(L-2w)}(1+e^{-gw})^2$ for $|F|\le1$. Combining the cases gives
$$
 \boxed{\displaystyle
   |F|\le1,\quad 0\le 2w<L
        \quad\Longrightarrow\quad B_L(g)
      \le\frac{(1+e^{-gw})^2}{z_L}e^{-g(L-2w)}
      \le4e^{-g(L-2w)}.}         \tag{9}
$$
The conclusion is uniform even for spatially unrestricted readings as soon as $g(L-2w)\to\infty$. A fixed number of unused ticks at fixed $g$ does not give vanishing by this estimate.

For example, use the $b=0.814$ endpoint, $g=1/25$, $L=600$ and $w=175$. Here $2w=350>L/2$, so (8) with $T=350$ and $|F|\le1$ gives
$$
             B_{600}(1/25)\le e^{-10}(1+e^{-14})^2<0.000045401 .
$$
This is an upper bound on absolute spectral weight, independent of the number of spatial links used. It is not a measurement of a correlation.

### Ordinary moments and rare readings

Set $A_*=\min(1,4e^{-g(L-2w)})$. For $2<p\le\infty$,
$$
      B_L(g)\le A_*^{1-2/p}\inf_c\|F-c\|_{p,L}^2.                 \tag{10}
$$
Indeed the normalized centered band vector is a linear map $J_*$ from the original ring with $L^2$ operator norm at most one by touching Cauchy–Schwarz, and $L^\infty$ operator norm at most $\sqrt{A_*}$ by (9). For every unit target vector $v$, its adjoint image $J_*^*v$ has $L^2$ norm at most one and $L^1$ norm at most $\sqrt{A_*}$ by testing its sign. Hölder gives $L^{p/(p-1)}$ norm at most $A_*^{(1-2/p)/2}$. Use duality and the fact that constants map to zero. The same interpolation works for the residual in (7) with its coefficient capped at one.

In particular if $\mathbb E_L|F-m_L|^4\le K(\operatorname{Var}_L F)^2$ and the variance is positive, the band fraction is at most $2\sqrt K e^{-g(L-2w)/2}$. The [rare two-state example](WILSON_RARE_BAND.md#5-two-limitations-of-the-transfer-argument) shows why a uniform decay assertion with only the original variance would require additional input. It is a comparison transfer, separate from the gauge model.

## 5. What remains

At any coupling (1) suppresses a signal on the scale $\mu=c/L$ if the observed difference in brackets tends to zero. For fixed **physical** energy $\mu_{\rm phys}$, $L\mu$ equals physical period times $\mu_{\rm phys}$. The required precision thus grows exponentially in physical period for the doubling test. Equations (5)–(7) separate a finite sector from the rest but do not bound that sector without further data. The [pressure target along refinement](WILSON_MASS_GAP_PROGRESS.md#where-the-proof-stops) remains open.

The [exact finite checks](scripts/wilson_slab_periods.py) use rational spectra, asymmetric insertions, degeneracies, null rows, an open threshold and a rare indicator. They include 792 comparisons at different times and 2,880 window comparisons. The [Lean audit](scripts/CheckWilsonSlabPeriods.lean) covers the diagonal collision inequality, the shorter-period diagonal estimate, the mean correction and selected scalar bounds. The analytic transfer and infinite-dimensional projection arguments require separate review. Run `python3 -B scripts/check_flux_gaps.py --wilson` to include these checks.
