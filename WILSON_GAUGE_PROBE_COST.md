# Local gauge uncertainty changes the required probe cost

30 December 2026 (New York) · Proof for review · [Previous target](WILSON_PROBE_SCALE.md#5-a-sufficient-bound-with-a-fixed-margin) · [Stopping argument](WILSON_PROBE_PATHS.md) · [Two-slab alternative](WILSON_PAIRED_SLAB_INFORMATION.md) · [Checks](scripts/check_wilson_gauge_probe_cost.py) · [Record](data/wilson_gauge_probe_cost.json) · [Lean](UnifiedTheory/Audit/WilsonGaugeProbeCost.lean)

## 1. Correction to the fixed-margin proposal

The unweighted cost $S$ used in [the fixed-margin criterion (6)](WILSON_PROBE_SCALE.md#5-a-sufficient-bound-with-a-fixed-margin) has a further loss. Accounting for the gauge uncertainty remaining at each visited site rules out **even that criterion** for a nontrivial selected theory under the same rough trace, common-coefficient and reconstruction hypotheses. The old sufficient implication still holds. The problem is that the premise implies much more than a positive finite mass gap.

Use $r$ for the refining side, $d=16r^4$ and $k$ for the number of time cuts. Let $G$ be an event of the indices alone with probability at least $1/2$. Use the same two parity orbits, distant predictor, $J_0$ and either terminal $n$ as in the previous criterion. If there is an excitation of energy at most $E/r$ per tick on side $\ell>r$ at the same coefficient, with $\ell/r,E$ bounded above and $\log z_r(r/4)$ bounded, then for every fixed $\xi<9/13$ there is $c>0$ such that, eventually,
$$
 \boxed{\displaystyle
     \Pr\{G,\ S[J_0,n)>2\log k+\xi\log\log r\}\ge c/k^2.}           \tag{1}
$$
The constant can depend on the three upper bounds. This need only hold along the sequence realizing these assumptions. It concerns a tail, with no claim that most histories have such a cost. In particular $r^{-2}=o(k^{-2})$ at the cited spacings.

## 2. A gauge estimate at every prefix

The following calculation works for any measure on unit quaternion links invariant under independent site rotations on a graph without self-loops. The binary observations are independently drawn given the field and indices, with $\Pr(S=\epsilon\mid Y,i)=(2+\epsilon Y_i)/4$ for $\epsilon=\pm1$. Fix any prefix $L$ of indices and answers. For a vertex $x$ let $N_x$ count visits to all links incident on $x$, with multiplicity and including both orientations. For a real coordinate $i$ of a link joining $x,y$ and any gauge-invariant record $H$,
$$
 \left|\mathbb E[Y_i\mid L,H]\right|^2
          \le \frac{m_i}{m_i+9},\qquad m_i=\min(N_x,N_y).          \tag{2}
$$

Indeed generate the initial field by drawing it from the prior and then independently applying a Haar site rotation $g$ at $x$ alone. Expose the initial draw before this extra rotation. The invariant record is already fixed. Conditional on this draw and $L$ the density of $g$ on the round unit three-sphere is proportional to $e^{\phi(g)}$ with
$$
      \phi(g)=\sum_{\nu=1}^{N_x}\log(2+u_\nu(g)),
          \qquad u_\nu(g)=a_\nu\cdot g,\quad |a_\nu|=1 .
$$
Real coordinates after multiplication on either side, inversion and sign multiplication have this form. For any such $u$, $\Delta u=-3u$ and $|\nabla u|^2=1-u^2$ on the unit sphere. Thus
$$
 -\Delta\log(2+u)=\frac{3u}{2+u}+\frac{1-u^2}{(2+u)^2}
        =1-\frac{(1-u)(3+u)}{(2+u)^2}\le1.
$$
Integration by parts on the compact sphere gives $\mathbb E|\nabla\phi|^2=-\mathbb E\Delta\phi\le N_x$. The coordinate of interest is a linear $v(g)$ with the same sphere identities. A second integration by parts gives
$$
  9(\mathbb E v)^2=(\mathbb E\langle\nabla v,\nabla\phi\rangle)^2
                 \le N_x(1-\mathbb E v^2)
                 \le N_x(1-(\mathbb E v)^2).
$$
Average the resulting mean bound over the unexposed draw conditional on $L,H$. Repeat at $y$. This proves (2) without independence of the incident field values, any locality of the gauge-invariant record, or any smallness hypothesis on the Wilson action.

### Sharpness of the site estimate

The order and leading constant in (2) cannot be improved uniformly using the count alone. Make $n$ visits to one coordinate of one link and obtain all plus signs. The link is Haar before observation, even given its orbit. For the observed coordinate $v$ put $t=1-v$. Its posterior density on $[0,2]$ is proportional to $t^{1/2}(2-t)^{1/2}(1-t/3)^n$. Compare to the law on $[0,3]$ proportional to $t^{1/2}(1-t/3)^n$, of mean $9/(2n+5)$ by a beta integral. The extra factor $\sqrt{(2-t)_+}$ is nonincreasing, so by the independent-copy covariance identity it can only decrease the mean. Thus
$$
       \frac9{n+9}\le1-(\mathbb E v)^2\le2\mathbb E t
                                  \le\frac{18}{2n+5}.
$$
This example saturates the local estimate asymptotically. An isolated observed link carries zero orbit information, so this sharpness makes no corresponding claim for the path bound.

## 3. A smaller predictable cost

Let $A,B$ be the gauge-invariant records, $H_i$ the assigned one for coordinate $i$, and write, conditionally on the current prefix $L_j$,
$$
 \begin{aligned}
  \widehat Y_i&=\mathbb E[Y_i\mid L_j,A,B],\qquad
        Z_i=\mathbb E[Y_i\mid L_j,H_i],\qquad
        K_j={\rm Cov}(Z\mid L_j),\\
  D_{j,i}&=4-\mathbb E[\widehat Y_i^2\mid L_j],\qquad
  \widehat\lambda_j=\|D_j^{-1/2}K_jD_j^{-1/2}\|_{\rm op},\\
  \widehat S[i,n)&=\sum_{i\le j<n}\log(1+\widehat\lambda_j/d),
   \qquad S[i,n)=\sum_{i\le j<n}\log(1+\|K_j\|_{\rm op}/(3d)).
 \end{aligned}
$$
Here $D_j$ is diagonal. By (2), $D_{j,i}\ge3+9/(9+m_i)$. The diagonals only use conditional laws at the current prefix. The following holds for any design-only event $G'$ of probability $p'$ and any real $|f(A,B)|\le1$,
$$
 \frac{(p')^2}{8}e^{-s}{\rm Var} f
  \le R_0+\Pr\{G',\widehat S[0,n)>s\}+12\epsilon_n,\qquad s\ge0,    \tag{3}
$$
where $R_0=\mathbb E{\rm Var}(f\mid A)+\mathbb E{\rm Var}(f\mid B)$ and $\epsilon_n$ bounds the mean terminal conditional TV from independence.

Here are details of the change to [the stopped proof](WILSON_PROBE_PATHS.md#2-one-observation-with-a-future-design-constraint). Use $\mu_i=\mathbb E[Y_i\mid L_j]$, $c_i={\rm Cov}(Y_i,f\mid L_j)$ and $V={\rm Var}(f\mid L_j)>0$. These covariances are unchanged on replacing $Y_i$ by $\widehat Y_i$. Thus $\mu_i^2+c_i^2/V\le\mathbb E[\widehat Y_i^2\mid L_j]$. In the reciprocal sign calculation
$$
 \left(1-\frac{c_i^2}{V(4-\mu_i^2)}\right)^{-1}
   =1+\frac{c_i^2/V}{4-\mu_i^2-c_i^2/V}
   \le 1+\frac{c_i^2}{V D_{j,i}} .
$$
Let $p_j=\Pr(G'\mid L_j)$ and $W_j=p_j^2 V$. Conditional Cauchy–Schwarz over the next index gives
$$
 W_j\le\left(1+\frac{\|D_j^{-1/2}c\|^2}{dV}\right)
                                  \mathbb E[W_{j+1}\mid L_j].
$$
Decompose $c_i={\rm Cov}(Z_i,f\mid L_j)+b_i$ as in [the two-parity proof](WILSON_PROBE_PATHS.md#4-when-the-predictor-uses-only-the-far-parity). The weighted norm of the first vector is bounded by $\sqrt{\widehat\lambda_j V}$. For the second, $D_{j,i}\ge3$ gives $\|D_j^{-1/2} b\|^2/d\le4h_j/3$, where $h_j$ is the one-step conditional expected drop of the sum of the two residual variances. This follows by Jensen on each conditional covariance and the binary variance identity with the corresponding record known. Hence (7) of that proof holds with $a_j=\widehat\lambda_j/d$ and the same $b'_j=4h_j/3$, including $V=0$. Its stopping and level integration arguments, which only use predictability and nonnegativity of $a_j$, give (3).

If all endpoint counts up to the current prefix are at most $R$, then
$$
    \widehat\lambda_j/d\le (1-3/(R+12))x_j,\qquad
     x_j=\|K_j\|_{\rm op}/(3d)\le1/12 .
$$
The trace bound uses $\sum_i\mathbb E[Z_i^2\mid L_j]\le\sum_i\mathbb E[Y_i^2\mid L_j]=d/4$, even with mixed conditioning lists. For $0\le\delta\le1$,
$$
 \log(1+x)-\log(1+(1-\delta)x)\ge\frac{\delta x}{1+x}
                       \ge\frac{12}{13}\delta\log(1+x)
               \quad (0\le x\le1/12).
$$
It follows that on a history whose final maximum count is at most $R$,
$$
  \widehat S[i,n)\le(1-\omega_R)S[i,n),\qquad
                     \omega_R=\frac{36}{13(R+12)} .                \tag{4}
$$

## 4. The log-log gain through refinement

Take $b\asymp\log r$ and either $n=\lceil Kd\sqrt{b\log b}\rceil$ on [the closer cuts](WILSON_PAIRED_PROBE_DECAY.md#7-how-much-of-the-bare-path-criterion-this-settles) or $n=\lceil d b^{999/2000}\rceil$ on [the wider cuts](WILSON_GAUGE_PROBE_DECAY.md#6-consequence-for-the-mass-test). Both have $\log k\sim\log r$, $k/r\to0$ and $\epsilon_n\le r^{-500}$ with their respective endpoint calculations. It suffices here that $n/d\le(\log r)^{1/2+o(1)}$.

For any constant $C>8$ put $R=\lceil C\log r/\log\log r\rceil$ and $G'=G\cap\{\max_x N_x\le R\}$, using final counts. This is determined by the indices alone. Each site has a binomial count with mean $\mu=32n/d$, since eight incident links have four coordinates each. Thus
$$
     \Pr(G\setminus G')\le r^4(e\mu/R)^R\le r^{4-C/2+o(1)}=o(1).
$$
Only the multiplicative probability $p'$ in (3) needs to be controlled. No count-exception probability is added to the tail being tested. In particular $p'\ge1/3$ eventually. Also
$$
      2\omega_R\log k
            =\left(\frac{72}{13C}+o(1)\right)\log\log r .
$$

Under the excitation hypothesis in §1 take $d_0>0$ from [the single-cut bound (2)](WILSON_PROBE_SCALE.md#2-a-finite-comparison-using-only-one-cut-at-each-end) using the fixed upper bounds. Choose $u=\log(20/d_0)$ and $s'=2\log k-\log(18432u^2)$. For large $k$ we have $s'\ge0$ and $(p')^2e^{-s'}/8\ge256u^2/k^2$. Apply [the propagation argument](WILSON_PROBE_SCALE.md#3-what-this-says-about-observed-histories) to (3) with these parameters. Since the opposite-cut covariance supremum is at least $d_0$,
$$
 \Pr\{G',\widehat S[0,n)>s'\}
                \ge128u^2 d_0/k^2-12\epsilon_n .
$$
As in [the early comparison](WILSON_PROBE_SCALE.md#5-a-sufficient-bound-with-a-fixed-margin), $S[0,J_0)\le1$ except with probability $r^{-3}$, where $J_0=\lfloor c_0 r^3\sqrt b\rfloor$ and $c_0$ is small and fixed. By (4) the remaining **unweighted** sum must exceed
$$
          \frac{s'}{1-\omega_R}-1
        = 2\log k+\left(\frac{72}{13C}+o(1)\right)\log\log r .
$$
Here the constant subtractions are absorbed in the lower-order term. Choose $C>8$ sufficiently close to eight for the desired $\xi<9/13$. This proves (1), since $12\epsilon_n+r^{-3}=o(k^{-2})$.

## 5. Physical scope

For an upper bound of order $o(k^{-2})$ on the left of (1), the same argument can be read forwards without assuming an excitation. The adjusted threshold for $\widehat S$ is $(1-\omega_R)(2\log k+\xi\log\log r+1)$. The rate in (3) times $k^2$ then diverges, and the error divided by that rate vanishes. Therefore the opposite-cut covariance supremum tends to zero. In particular this applies to [the original fixed-margin bound (6)](WILSON_PROBE_SCALE.md#5-a-sufficient-bound-with-a-fixed-margin), which has a still lower threshold.

With the common coefficient at one fixed auxiliary physical size for all sufficiently large reference sizes, the rough earlier trace bound, and the ordered continuum and reconstruction assumptions, [the fixed-aspect argument](WILSON_PROBE_SCALE.md#4-why-the-order-of-limits-matters) then excludes all finite positive energies of the selected theory. Nontriviality rules this out. These hypotheses and the order of limits are essential. This is a restriction on the probe statistic in a proposed proof, independent of whether a nontrivial theory has a positive mass gap.

A fixed margin for $\widehat S$ in (3) is a different hypothesis. No assertion of its sharpness is made. The [two-slab calculation](WILSON_PAIRED_SLAB_INFORMATION.md) instead prices direct mutual information and controls the total excess over the two-cut information.

## 6. Verification

The [finite checks](scripts/check_wilson_gauge_probe_cost.py) integrate polynomial likelihoods over the unit sphere in 72 cases with 288 coordinate checks, verify the repeated-coordinate comparison through 256 visits and check 1,800 logarithmic contractions by intervals. The [Lean audit](scripts/CheckWilsonGaugeProbeCost.lean) covers 15 scalar deductions. The sphere integration by parts, stopping argument and physical implications still require mathematical review. For a statistic based on direct prediction differences see [the cyclic test](WILSON_CYCLIC_SIGN_TEST.md).

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_gauge_probe_cost.py | diff -u data/wilson_gauge_probe_cost.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_gauge_probe_cost.py --lean
~~~
