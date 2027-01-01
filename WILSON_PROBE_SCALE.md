# How much probe cost a nontrivial continuum limit requires

30 December 2026 (New York) · Proof for review · [Project status](WILSON_MASS_GAP_PROGRESS.md) · [Stopped inequality](WILSON_PROBE_PATHS.md) · [Terminal comparison](WILSON_GAUGE_PROBE_DECAY.md) · [Finite checks](scripts/check_wilson_probe_scale.py) · [Record](data/wilson_probe_scale.json) · [Lean deductions](UnifiedTheory/Audit/WilsonProbeScale.lean)

**Correction to §5.** [Accounting for uncertainty at each gauge site](WILSON_GAUGE_PROBE_COST.md) rules out (6) as well under the nontriviality and uniformity assumptions below. The sufficient implication is retained for reference. The [four-copy test](WILSON_CYCLIC_SIGN_TEST.md) uses a different cost.

## 1. The obstruction

A fixed power saving in the proposed bare history estimate would have an unwanted consequence. At **one fixed physical side** $P$, if the saving holds through refinement for the common coefficients of every sufficiently large reference volume, even the first excited energy on each such reference cube must diverge in physical units. With the project's transfer and reconstruction hypotheses, this forces the selected Hilbert space to be one-dimensional. This argument applies to the **distant** predictor, regardless of the failure of the full-orbit comparison.

The conclusion needs a bounded rough earlier trace at fixed $P$ and the common-coefficient quantifiers below. It does not assert triviality of Yang–Mills theory. The finite inequalities in this note alone allow a fixed additive saving below $2\log k$, where $k$ is the number of time cuts. The additional gauge estimate in the correction above closes that possibility for the original cost.

## 2. A finite comparison using only one cut at each end

Use the ordinary periodic four-dimensional $SU(2)$ Wilson law. For spatial side $r$ let $Q_r$ be the symmetric transfer in Perron units, with eigenvalues $1=\lambda_0>\lambda_1\ge\cdots\ge0$. Put $z_r(t)={\rm Tr}(Q_r^t)$, $Y_r(t)=\log z_r(t)$, including all sectors. Take $4\mid r$ and suppose $Y_r(r/4)\le M$, $M\ge1$. For complete spatial cuts $X_i$ set
$$
 D_r=\sup_{|f|\le1}{\rm Cov}(f(X_0),f(X_{r/2})),
$$
using real gauge-invariant tests. No symmetry under spatial translations or the center is imposed. For any integer $\ell>r$ with the **same bare coefficient**, write $a=\ell/r$. Then
$$
 \boxed{\begin{aligned}
 \lambda_1^r&\le 2e^M D_r,\\
 Y_r(r/2)&\le e^M(2e^M D_r)^{1/4},\\
 Y_\ell(r)&\le 2a(2a-1)^2 e^M(2e^M D_r)^{1/4}.
 \end{aligned}}                                                     \tag{1}
$$
Take the first left side as zero in rank one.

For the first step use the [two signs from the lag comparison](WILSON_LAG_VARIANCE.md#4-returning-to-the-energies-and-the-vacuum) directly on a single cut. Write $\psi_i$ for real orthonormal eigenvectors and $p_i=\lambda_i^r/z_r(r)$. The eigenvectors with nonzero eigenvalue are gauge invariant since the cut kernel is projected at both ends. With multiplication by $f$ denoted by the same letter, the covariance is
$$
   \sum_{i,j}\sqrt{p_i p_j}\,
                |\langle\psi_i,(f-\mathbb Ef)\psi_j\rangle|^2 .
$$
Take $A=\int|\psi_0^2-\psi_1^2|$ and $B=\int|\psi_0\psi_1|$. Pointwise $|u^2-v^2|+2|uv|\ge u^2+v^2$, so $A+2B\ge2$. The sign of $\psi_0^2-\psi_1^2$ yields at least $p_0p_1 A^2/(p_0+p_1)$ from the two diagonal terms by minimizing over the centering constant. The sign of $\psi_0\psi_1$ yields at least $2\sqrt{p_0p_1}B^2$ from the two off-diagonal terms. If $A\ge1$ the first bound is at least $p_1/2$, otherwise the second is at least $p_1/2$. Since $z_r(r)\le e^M$ this proves the first line. For the second use
$$
 Y_r(r/2)\le\sum_{i\ge1}\lambda_i^{r/2}
            \le(\lambda_1^r)^{1/4}z_r(r/4).
$$

For clarity we give the [change of spatial size](WILSON_ONE_CUBE_SEED.md#2-finite-comparison-between-a-cube-and-a-later-rectangle) here. Put $t=r/2$ and for any given spatial triple set $H_v=vY(t)-Y(vt)$. Perron factors cancel, so unnormalized partition functions can be used. Change one spatial length from $r$ to $\ell$. Then
$$
   H_{r/t}^{\rm new}\le H_{\ell/t}^{\rm old},\qquad
   H_{\ell/t}^{\rm new}\le
         \frac{\ell-t}{r-t}\,H_{r/t}^{\rm new}.
$$
For the first statement, the two subtracted log partitions coincide by interchanging axes. For the leading terms use $Z(t,\ell)^{1/\ell}\le Z(t,r)^{1/r}$ on those axes with common spectators, by monotonicity of the power norm of transfer eigenvalues. For the second use concavity in $v$ and $H_1=0$. After three changes,
$$
 H_{\ell/t}^{\ell^3}\le(2a-1)^3\,2a\,Y_r(t).
$$
Monotonicity of $Y_\ell$ gives $H_{\ell/t}^{\ell^3}\ge(2a-1)Y_\ell(t)\ge(2a-1)Y_\ell(r)$. This proves (1). It uses integer clocks for all interchanges.

In particular, if a positive eigenvalue other than the Perron value on side $\ell$ has energy in tick units at most $E/r$, then
$$
          D_r\ge d_*(a,E,M):=\tfrac12 e^{-5M}
         \left(\frac{\log(1+e^{-E})}{2a(2a-1)^2}\right)^4>0.          \tag{2}
$$
Indeed $Y_\ell(r)\ge\log(1+e^{-E})$. The bound can be very small at large aspect ratio. Its positivity at each **fixed** ratio is the point.

## 3. What this says about observed histories

Keep $k$ complete cuts at times $\lfloor ir/k\rfloor$ where $8\mid k$, $k\le r$. Use the two parity orbits and the [binary history experiment](WILSON_PROBE_PATHS.md#1-result) with the distant predictor. Let $G$ be an index-only event of probability $p>0$, $S=S[0,n)$ the total log cost and $\epsilon_n$ the mean conditional TV between the two parity orbits and their conditional product. For $s\ge0$ put
$$
       \beta(s)=\Pr(G,\ S>s),\qquad \gamma(s)=p^2 e^{-s}/8 .
$$
For $u\ge1$, $k\ge16u$ and $\gamma(s)\ge256u^2/k^2$,
$$
        D_r\le 10e^{-u}+
                         \frac{\beta(s)+12\epsilon_n}{\gamma(s)} .  \tag{3}
$$
This follows from [stopping at a cost threshold](WILSON_PROBE_PATHS.md#1-result) and [propagation on the circle](WILSON_GUARD_PROPAGATION.md#1-a-variance-test-with-an-absolute-allowance). On gauge-invariant readings conditioning on the whole parity list gives the same conditional expectation as conditioning on its orbit, since the joint law is invariant under independent site gauges on every cut. Single-cut conditional expectations preserve this subspace. The complete cuts have zero separator error by the cyclic product formula. In (3) the support separation is $k/2$, more than the required $k/4$.

For example take $p\ge1/2$ and
$$
       s(u)=2\log k-\log(8192u^2).
$$
This gives $\gamma(s(u))\ge256u^2/k^2$ as soon as the threshold is nonnegative. If (2) applies and $10e^{-u}\le d_*/2$, then
$$
       \Pr(G,\ S>s(u))\ \ge\ 128u^2 d_*/k^2-12\epsilon_n .           \tag{4}
$$
This is a lower bound on the probability of exceeding the displayed threshold. It does not say that typical histories have large cost.

In particular consider sequences with $p$ bounded below, $k\to\infty$, $k^2\gamma(s)\to\infty$ and $(\beta(s)+12\epsilon_n)/\gamma(s)\to0$. For **each fixed** $u$ the hypothesis of (3) eventually holds. Taking the mesh upper limit and then letting $u$ grow gives $D_r\to0$. For $b\asymp\log r$ on the spacings of [the paired calculation](WILSON_PAIRED_PROBE_DECAY.md#the-remaining-interval-with-a-fixed-amount-of-slack) or [the gauge calculation](WILSON_GAUGE_PROBE_DECAY.md#6-consequence-for-the-mass-test), $k=r^{1-o(1)}$. Each proposed fixed-power saving on the intermediate sum, combined with the early estimate there, gives $s=(2-\zeta/6)\log r$, $\beta(s)\le r^{-2}+r^{-3}$ and $\epsilon_n\le r^{-500}$. Thus each has this vanishing consequence. It would also follow from any diverging subtraction from $2\log k$ with $\beta(s)+12\epsilon_n=O(k^{-2})$.

## 4. Why the order of limits matters

Let $D$ denote ticks per physical unit here. Fix $0<P<\infty$ with $r/D\to P$. Use side $\ell$ of the actual reference cube with $\ell/D\to P_{\rm ref}>P$ at **fixed** $P_{\rm ref}$. All auxiliary cubes of the preceding comparison must have the coefficient of this actual reference cube at the corresponding mesh. Suppose that for every sufficiently large fixed reference side we have $D_r\to0$ and the rough bound $Y_r(r/4)\le M$ eventually in the mesh limit. In this paragraph $M$ can even depend on $P_{\rm ref}$.

By (1), $Y_\ell(r)\to0$ at every such fixed reference side. Thus $z_\ell(r)-1\to0$ and the first excitation energy times $r$ tends to infinity. Converting to physical units divides this last quantity by $r/D\to P$, so the physical energy also tends to infinity. No uniform estimate in $P_{\rm ref}/P$ has been used.

To check the effect on the selected theory, take a fixed bounded local reading of modulus at most one in a slab of width $w$ ticks of fixed bounded physical width. Take $P_{\rm ref}$ large enough that $\ell-2w\ge r$. Fix any compact positive physical energy band $[a_0,b_0]$. In the [reflected trace formula](WILSON_ENTROPY_SEED.md#signed-spectral-mass) the Perron column contributes nothing to this band once the first excitation exceeds $b_0$ in physical units. The remaining columns have squared norms at most one by kernel domination of the insertion by the unmarked slab. Their total contribution is at most
$$
        \frac{z_\ell(\ell-2w)-1}{z_\ell(\ell)}
                        \le z_\ell(r)-1\longrightarrow0 .           \tag{5}
$$
This concerns signed energy differences and allows arbitrarily close pairs of excited levels. Centering has no effect on a positive band. The estimate is uniform over readings for the given width and also holds for complex insertions by modulus domination.

Take the mesh limit first, then the increasing reference periods. With the continuum, copy, M20 and placement hypotheses in [the bounded local test](WILSON_LOCAL_TO_SELECTED.md#1-statement), that implication now applies for **every** finite mass threshold. A self-adjoint Hamiltonian on a nonzero vacuum complement cannot have its spectral projections vanish on every bounded interval there. With the selected unique vacuum this leaves only the vacuum line. In particular, for a nontrivial selected theory under these assumptions, the old power saving must fail somewhere in the required family. This argument gives no unconditional existence or nontriviality assertion about a continuum extraction.

## 5. A sufficient bound with a fixed margin

Take $M\ge1$ bounding $Y_r(r/4)$ at a fixed physical side $P$, uniformly through the required fine meshes of all sufficiently large reference sides. Suppose $b\asymp\log r$ with fixed comparisons. Keep $p\ge1/2$ and $k\to\infty$ with $k/r\to0$. Choose cuts and terminal $n$ by **either** of the two calculations in §3, so $\epsilon_n\le r^{-500}$ eventually. Put
$$
        J_0=\lfloor c_0 r^3\sqrt b\rfloor,\quad u=8M+64,\quad
        s_c=2\log k-\log(8192u^2)-1 .
$$
Consider the following **sufficient estimate**, now superseded, with $u$ fixed as the mesh shrinks.
$$
 \boxed{\displaystyle
          \Pr\{G,\ S[J_0,n)>s_c\}\le r^{-2}.}                       \tag{6}
$$
One may replace the right side by $o(k^{-2})$. Here $c_0>0$ is sufficiently small and fixed. The difference from a fixed-power saving is important. The subtracted constant in (6) may depend on the physical size and rough trace bound. It is fixed throughout refinement, and the number of cuts appears explicitly.

For the early interval use [the direct estimate (1)](WILSON_RARE_PROBES.md#1-results-for-the-beginning-of-the-sum) at tail mass $r^{-3}$, $Z=c_0\sqrt b$. Its right side is at most $C c_0^4+o(1)$. The operator of the distant predictor is bounded in norm by twice the raw covariance norm by conditional projection separately on each of its two coordinate groups. Since $\log(1+x)\le x$, summing the upper means bounds the upper mean of $S[0,J_0)$ by $(2/3)C c_0^4+o(1)$. Choose $c_0$ so this is below one, giving probability at most $r^{-3}$ of exceeding one. This shorter early interval pays a constant cost. The earlier $r^3 b^{3/4}$ endpoint only gave a bound of order $\log r$ by this method.

Thus (6) gives $\beta(s(u))\le r^{-2}+r^{-3}=o(k^{-2})$. By (3), eventually $D_r\le11e^{-u}$ since $u$ is fixed. Using (1),
$$
       Y_r(r/2)\le 22^{1/4}e^{(5M-u)/4}
                    =22^{1/4}e^{-3M/4-16}< 3/2^{16}.
$$
Here $e>2$ suffices. At $\ell=2r$ the three spatial changes in §2 give
$$
  2Y_{2r}(r)-Y_{2r}(2r)
    \le 4Y_{2r}(r/2)-Y_{2r}(2r)
    \le108Y_r(r/2)<0.06 .
$$
The purity is therefore greater than $1-0.06=0.94$. This exceeds the threshold $0.9369$ in [the one-scale entropy implication](WILSON_ENTROPY_SEED.md#1-results). Consequently (6), with the hypotheses of that implication and [the common-coefficient physical transfer](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion), would give a selected mass of at least $1/(60P)$. This route uses the rough earlier trace and single-cut comparisons. It needs no additional information budget on a rotated pair of diameters.

With that extra budget one may alternatively take $u=140\log P$ for sufficiently large fixed $P$, often giving a smaller subtraction in (6). The proof through (3) applies to both paired supports in [the quarter-turn test](WILSON_QUARTER_TURN_TEST.md#1-the-two-tests) since their separations are $k/4$. Both covariances are eventually below $P^{-128}$, giving the same conditional mass conclusion by that test.

### A lower bound on the very same interval

Take a sequence with $a\le A$, $E\le E_0$ and $M\le M_0$ in (2), with fixed finite bounds. Set $d_0=d_*(A,E_0,M_0)$ and $u_0=\log(20/d_0)$. The same early estimate, subtracted from (4), gives
$$
 \Pr\{G,\ S[J_0,n)>2\log k-\log(8192u_0^2)-1\}
     \ge \frac{128u_0^2 d_0}{k^2}-12r^{-500}-r^{-3}
     \ge \frac{64u_0^2 d_0}{k^2}                                    \tag{7}
$$
eventually. The last inequality uses $k\le r$. Thus under this finite-energy hypothesis an upper bound $o(k^{-2})$ cannot hold at every constant subtraction. An estimate at a particular subtraction must retain the physical constants.

The lower estimate (7) alone concerns a subtraction which may be much larger than the one in (6). The [stronger lower estimate](WILSON_GAUGE_PROBE_COST.md#4-the-log-log-gain-through-refinement) exceeds $2\log k$ by a growing amount. It excludes (6) under the same finite-energy hypothesis.

## 6. An exactly soluble check of the scale

For even $k\ge4$ consider a circle of spins $\sigma_i\in\{-1,1\}$ with cyclic transfer kernel $Q(x,y)=(1+qxy)/2$, $0<q<1$. Its two eigenvalues are $1,q$. The parity conditional variance sum $R$ has sharp constant
$$
  \inf_{{\rm Var}(f)>0}\frac{R(f)}{{\rm Var}(f)}
       =1-\rho=\frac{(1-q)^2}{1+q^2},\qquad
                   \rho=\frac{2q}{1+q^2}.                           \tag{8}
$$
Indeed conditioned on one parity the other spins are independent with means $\rho(\sigma_{i-1}+\sigma_{i+1})/2$ by multiplying the two kernels. The sum of spins of either parity therefore predicts the other with coefficient $\rho$. The two sums have equal variance $v$, and covariance $\rho v$. Their total has variance $2(1+\rho)v$ and $R=2(1-\rho^2)v$, proving attainability.

For the lower bound couple two outputs of a conditional update by identical uniform coins at each site. Each input disagreement costs at most $\rho/2$ in disagreement probability at each of two neighbors. Thus expected Hamming distance contracts by $\rho$ in one change of parity, and by $\rho^2$ on returning. On functions of the even spins the return kernel is the product of a conditional expectation operator with its adjoint. Its action contracts the Hamming Lipschitz seminorm by $\rho^2$. Every nonconstant eigenfunction on this finite set has positive seminorm, hence every eigenvalue on the centered subspace is at most $\rho^2$. The maximal correlation of the two parity spaces is therefore at most $\rho$. For centered $f$ let $g,h$ be its two parity projections and put $N=\|g\|^2+\|h\|^2$. Then
$$
      N^2=\langle f,g+h\rangle^2
           \le \|f\|^2 (N+2\rho\|g\|\|h\|)
           \le (1+\rho)\|f\|^2 N .
$$
Since $R(f)=2\|f\|^2-N$, this proves (8).

For $q=e^{-m/k}$ with fixed $m>0$, $k^2(1-\rho)\to m^2/2$ while the opposite-spin covariance is $2q^{k/2}/(1+q^k)=1/\cosh(m/2)>0$ by the two kernels. This example checks the scale of the propagation inequality. It gives no Wilson history bound.

## 7. Verification

The [exact finite tests](scripts/check_wilson_probe_scale.py) check the two sign branches in 1,100 periodic transfer examples, 18 axis-symmetric product models, the threshold arithmetic and all 5,440 configurations of 16 spin rings. The [Lean file](UnifiedTheory/Audit/WilsonProbeScale.lean) and [audit](scripts/CheckWilsonProbeScale.lean) check 17 algebraic deductions including the dichotomy, trace inequalities, tail constant and spin variance identities. The operator formulas, transfer hypotheses, probability estimates and reconstruction arguments are outside this formal verification.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_probe_scale.py | diff -u data/wilson_probe_scale.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_probe_scale.py --lean
~~~
