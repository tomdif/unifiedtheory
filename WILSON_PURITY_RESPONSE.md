# High purity from the response of an ordinary Wilson ring

[Finite amplification](WILSON_FINITE_ENTROPY.md) · [Three-clock bound](WILSON_THREE_CLOCK_SCORE.md) · [Checks](scripts/wilson_purity_response.py) · [Record](data/wilson_purity_response.json) · [Fixed window](WILSON_RESPONSE_WINDOW.md) · [Size average](WILSON_SIZE_AVERAGE.md) · [Signed score](WILSON_REGRESSION_SCORE.md) · [Dilation](WILSON_DILATION_RESPONSE.md)

A single ordinary covariance measured at an even time $n$ bounds the loss of purity as the bare coefficient increases. The integral need only be below a **fixed constant** at one physical size. A second argument restricts the required response bound to a narrow interval of purity values near $0.990116$. The latter test allows an unlimited total integral over the coupling range. Neither bound is proved here on the physical high-coupling trajectory.

## 1. The single-clock inequality

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson action, probability Haar and all sectors. At a common coefficient $\beta$ use the symmetric positive transfer $K$ on a fixed periodic spatial triple. Take $e^{\beta\operatorname{Re} U_p}$ per face in unit quaternion convention. A common scalar normalization of $K$ cancels. In derivative formulas replacing $K$ by $h(\beta)K$ shifts all $\mu_t$ by $(\log h)'$. Write $Z_t=\operatorname{Tr}K^t$ and $M_i$ for the sum of the real parts of temporal plaquettes at step $i$ plus half of the spatial plaquette sum at each of its two ends. At an even integer $n\ge4$ define
$$
 C_n=\operatorname{Cov}_{n,\beta}(M_0,M_{n/2}),\qquad
 R_n=2\log Z_n-\log Z_{2n},\qquad
 \mathcal P_n=e^{-R_n},\qquad \theta_n=2\arccos e^{-R_n/4}.
$$
$\mathcal P_n$ is the sum of squares of the normalized weights of the transfer levels at time $n$. On the **single ring of length $n$**, $C_n$ divided by spatial volume is a spatial sum of connected correlations of local plaquette combinations.

For any $0\le a\le b$,
$$
 \boxed{\displaystyle
    |\theta_n(b)-\theta_n(a)|\le
                   n\int_a^b\sqrt{C_n(\beta)}\,d\beta .}         \tag{1}
$$
At zero coupling the transfer is rank one and $\theta_n(0)=0$. In particular if the right side from zero is $A<\pi$, then $\mathcal P_n(b)\ge\cos^4(A/2)$.

**Proof.** Put $\mu_t=\mathbb E_{t,\beta}M_0$, so $R_n'=2n(\mu_n-\mu_{2n})$. With $Q=K'-\mu_n K$ and $r=n/2-1$ the [reflected insertion formula](WILSON_LOCAL_SUPPRESSION.md#2-the-entropy-gradient-at-one-integer-clock) gives the Hilbert–Schmidt vectors
$$
 u=K^{n/2}/\sqrt{Z_n},\qquad
 v=K^{r/2}QK^{r/2}/\sqrt{Z_n},
 \qquad \|u\|=1,\quad v\perp u,\quad \|v\|^2=C_n .
$$
In particular $C_n\ge0$. Pair $v$ with $\sqrt{Z_n} K^{3n/2}/Z_{2n}-u$. The inner product is $\mu_{2n}-\mu_n$ and the squared norm of the second vector is $Z_n Z_{3n}/Z_{2n}^2-1$. Since $Z_{3n}\le Z_{2n}^{3/2}$, we obtain
$$
 |R_n'|\le 2n\sqrt{C_n}\sqrt{e^{R_n/2}-1}.                       \tag{2}
$$
The derivative of $2\arccos e^{-R/4}$ is $1/(2\sqrt{e^{R/2}-1})$ for $R>0$. Integrate with $R+\epsilon$ and take $\epsilon$ down to zero. Only the proof uses $Z_{3n}$.

One may subtract terms from $C_n$ without changing the pairing. For example the [local change of variables](WILSON_LOCAL_SUPPRESSION.md#6-a-variational-subtraction-by-local-link-changes) has zero pairing against every power of $K$. More generally only the block diagonal of $v$ between equal transfer eigenvalues enters (2). In the proof one can replace $C_n$ by any measurable upper bound on the squared norm of this block diagonal.

**Direct bound on excitation weight.** If $\rho$ is the Perron eigenvalue, set $p=\rho^n/Z_n$. The strictly positive kernel has a simple top eigenvalue. Its unit eigenvector $f$ gives $\rho'=\langle f,K'f\rangle$ by differentiating the isolated eigenvalue. For $P$ the projection on $f$,
$$
 \langle P,u\rangle=\sqrt p,\quad
 \langle P,v\rangle=\sqrt p\,(\rho'/\rho-\mu_n),\quad
 \|P-\sqrt p\,u\|^2=1-p.
$$
Thus $|p'|\le n\sqrt{p(1-p)C_n}$. Applying the angle comparison to $2\arccos\sqrt p$ gives the same length bound. At $p=1$ use, for example, $2\arccos\sqrt{(1-\epsilon)p}$ and pass to the limit. Consequently
$$
             z_n(b)-1:=Z_n/\rho^n-1\le\tan^2(A/2)               \tag{3}
$$
for $A<\pi$. With $A<\pi/2$ every individual excited level has tick energy above the vacuum at least $-2\log\tan(A/2)/n$, using the infinite-gap convention at zero. No derivative of an excited eigenvector is needed.

## 2. A fixed numerical threshold and a signal upper bound

Use spatial side $2n$ in all three directions and put $A_n=n\int_0^b\sqrt{C_n(\beta)}\,d\beta$. The following are finite implications of (1) and the indicated earlier results.

| $n$ even | Sufficient $A_n$ | Certified purity exceeds | Gap on all spatial cubes $L\ge2n$ |
|---|---:|---:|---:|
| $n\ge10$ | $0.14$ | $0.99$ | $0.785/n$ |
| $n\ge1000$ | $0.31$ | $0.95$ | $0.175/n$ |
| sufficiently large | $0.36$ | $0.9369$ | $1/(60n)$ |

For the first two rows use [the explicit amplification](WILSON_FINITE_ENTROPY.md#1-statement), and for the last use [the earlier-clock bound](WILSON_ENTROPY_SEED.md#1-results). The threshold comparisons only require $\cos^4(A_n/2)$, for example $\cos^4(0.18)>0.93692$. The arc length is a bound over the whole coupling interval. The low-coupling part vanishes as $n\to\infty$ through any fixed endpoint below $\pi/24$ by [the single-link estimate](WILSON_LINK_INFLUENCE.md), and through $0.819$ under the additional [Route C assumptions](WILSON_LOCAL_SUPPRESSION.md#5-suppression-on-the-initial-coupling-interval). To start at a later coefficient one must include its initial angle.

For the first row, on a periodic cube of side $L\ge 2n$ and a centered real slab reading obtained from $|F|\le1$ with width $w$, the signed spectral weight obeys
$$
 \boxed{\displaystyle
  \nu_{F-\mathbb E_LF}((-\infty,0.785/n))
        \le4\exp[-0.785(L-2w)/n],\qquad 2w<L.}                   \tag{4}
$$
This uses the trace part of the same amplification result. If the actual bare sequence admits these bounds with $n\to\infty$, $n/D\le U<\infty$ for $D$ ticks per physical unit, the corresponding energy floor in physical units is at least $0.785/U$. Passing to the fields still uses the [ordered-limit, density and reconstruction hypotheses](WILSON_ENTROPY_SEED.md#8-applying-the-criterion). Having a small integral only at sizes with $n/D\to\infty$ would not give this floor.

## 3. Enlarging the box restores a margin

Here is a way to avoid paying for the entire coupling history in (1). We keep the same spatial aspect $2$ while changing both $n$ and the coefficient. Use
$$
 \begin{gathered}
 Y(x)=\log(1+e^{-x}),\qquad f(x)=(1+e^x)^{-1},\qquad H(x)=Y(x)+xf(x),\\
 G_2(x)=2Y(x/2)-Y(x),\quad x=53/5,\quad t=x/2,\quad
 G=G_2(x),\qquad \chi=2\sqrt{e^{G/2}-1}.
 \end{gathered}
$$
The target is $R_n\le G$, equivalently $\mathcal P_n\ge e^{-G}=0.9901157349\ldots>0.99$. Thus it gives the same consequences as the first row and (4).

For even $n\ge10000$ let $m=n+2$, $v=m/n=1+\epsilon$, $d=8\epsilon$. Define
$$
 \begin{aligned}
 S_n &=x f(vt)+4Y(x)-6v^2Y(t)-4v^3H(x-d),\\
 S &= x f(t)-6Y(t)-4x f(x)=\lim_{n\to\infty}S_n .
 \end{aligned}
$$
Then at every fixed coefficient,
$$
 \boxed{\displaystyle
 R_n\le G\quad\Longrightarrow\quad
       R_m\le G-S_n\epsilon,\qquad
 S_n>0.02164,\quad S_n/\chi>0.1533 .}                             \tag{5}
$$
In particular being below the threshold propagates to all later even sizes at that coefficient. The small interval of length $S_n\epsilon$ will be used to pay for a coupling change.

**Proof.** The required intermediate inequality from [the finite enlargement](WILSON_FINITE_ENTROPY.md#3-a-single-enlargement) with both orders equal to two is
$$
           v^3G+(v^3-1)H(x-d)\le G_2(x-d).
$$
For $1\le u\le v$ the right side at fixed $d$ is unchanged if the enlargement is reduced to $u$, so the same inequality holds there. To check the displayed inequality for the entire range $\epsilon\le1/5000$, put $v_0=1+1/5000$, $d_0=8/5000$. Its left side minus $G$ is at most $3v_0^2\epsilon[G+H(x-d_0)]$. Its right side minus $G$ is at least $8\epsilon[f(t)-f(x-d_0)]$ by integrating $-G'_2$. The latter coefficient is larger by the interval check.

For detail, write the side as $l=2n$. For a spatial triple with $i$ enlarged sides put $p_i$ equal to its pressure at time $l$, and use $p_4$ for the new four-cube pressure. In the notation of that argument, the order-two cost on the $i$-th triple at time $l/2$ is bounded by $u^iG+(u^i-1)H(x-d)$ for $0\le i\le3$. Indeed, provided the earlier triples satisfy this bound, the [binary power comparison](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods) bounds their entropy at $l$ by $H(x-d)$. Exchange the next short side with time and apply the one-side pressure inequality there. Summing gives $l^4(p_0-p_i)\le(1-u^{-i})H(x-d)$, and monotonicity at the shorter time gives the claimed cost. This also bounds the four-side drop. Only the actual target $u=v$ needs to be an integer enlargement in ticks.

At time $m=vl/2$ use the intermediate power comparison of order $2/v$ on the old cube, spatial pressure monotonicity and the four-side drop. This is [equation (6) of the finite test](WILSON_FINITE_ENTROPY.md#3-a-single-enlargement), giving
$$
 R_m\le F(v),\qquad F(u)=2u^3Y(ut)-u^4Y(x)+(u^4-1)H(x-d).
$$
Since $F(1)=G$, differentiate at fixed $d$. For $1\le u\le v$,
$$
 F'(u)=6u^2Y(ut)-xu^3f(ut)-4u^3Y(x)+4u^3H(x-d)\le-S_n .
$$
This proves (5). The lower bounds on $S_n$ use the single worst endpoint $v_0,d_0$. Also $0\le S-S_n=O(1/n)$ by smoothness. Numerically,
$$
 G=0.0099334387\ldots,\qquad
 S=0.0217166217\ldots,\qquad S/\chi=0.1538820571\ldots .
$$

## 4. Only a narrow purity interval needs to be tested

Keep the even sizes above. Let
$$
 b_n^*=\inf\{\beta\ge0:R_n(\beta)>G\},\qquad\inf\varnothing=+\infty .
$$
No monotonicity of $R_n$ in $\beta$ is assumed. By (5) the $b_n^*$ increase with $n$, strictly up to infinity by continuity. If some $b_n^*$ is infinite that one size works at every coupling. Otherwise $R_n(b_n^*)=G$. Define
$$
 \mathcal B_n=\{\beta\in[b_n^*,b_m^*]:
                      G-S_n\epsilon\le R_m(\beta)\le G\}.
$$
Let $U_n$ bound the average of the positive part of $R_m'$ on this set. Three choices, from least to most information, are
$$
 \chi\,\sup_{\mathcal B_n} m\sqrt{C_m},
 \qquad
 \sup_{\mathcal B_n} [2m(\mu_m-\mu_{2m})]_+,
 \qquad
 \frac{\int_{\mathcal B_n} [2m(\mu_m-\mu_{2m})]_+\,d\beta}
      {|\mathcal B_n|}.
$$
For the third choice only an average bound is needed. All measurements here are on the new spatial cube of side $2m$. Larger sets, for example the whole band without the first-crossing condition, are allowed for the suprema. The width in $R_m$ is at most $2S/n$.

At $b_n^*$ we have $R_m\le G-S_n\epsilon$ by (5). Before reaching $G$ the new cost must gain at least $S_n\epsilon$ inside the band. Formally integrate the derivative of $R_m$ clipped to $[G-S_n\epsilon,G]$. Thus $|\mathcal B_n|>0$ and
$$
   b_m^*-b_n^*\ge S_n\epsilon/U_n .
$$
Define
$$
 d_n=\log(m/n),\qquad r_n=\min(1,S/U_n),\qquad
 T_N=\sum_{\substack{n_0\le n<N\\ n\ {\rm even}}} d_n r_n
$$
for fixed even $n_0\ge10000$ and even $N$. Use $S/\infty=0$. Since $\epsilon\ge d_n$, $S_n/S=1-O(1/n)$ and $\sum d_n/n<\infty$,
$$
                   \boxed{b_N^*\ge b_{n_0}^*+T_N-O(1).}          \tag{6}
$$
The cap at one is just a convenient way to make this last error uniform. Any fixed finite positive cap works with its own error.

In fact the loss in (6) is at most $66/n_0$. The endpoint bounds $Y(t),f(t)<0.005$, $H(x-d)<0.00029$ and $f(x-d)<0.000025$ give
$$
 0\le S-S_n=x[f(t)-f(vt)]+6(v^2-1)Y(t)+4[v^3H(x-d)-H(x)]
   \le 0.353\epsilon .
$$
Use $|f'|\le f$ and $|H'(s)|\le sf(s)$ for positive arguments. Hence $S_n/S\ge1-33/n$ and $33d_n/n\le66/n-66/(n+2)$. The [Lean calculation](UnifiedTheory/Audit/WilsonPurityResponse.lean) checks this telescope and the finite scalar implications conditional on their explicit hypotheses. The [interval calculation](scripts/wilson_purity_response.py) supplies the binary function enclosures.

## 5. A prescribed sequence of short coupling intervals

No first crossings have to be found to apply the following version. Choose a strictly increasing unbounded sequence $a_n$ on the even sizes, starting at $a_{n_0}=0$ or any verified $R_{n_0}(a_{n_0})\le G$. For each step define
$$
 I_n=\{\beta\in[a_n,a_m]:G-S_n\epsilon\le R_m(\beta)\le G\},\qquad
 \xi_n=(a_m-a_n)/d_n .
$$
A sufficient condition is
$$
 \boxed{\displaystyle
   \int_{I_n} [2m(\mu_m-\mu_{2m})]_+\,d\beta < S_n\epsilon
          \quad\text{for every step}.}                           \tag{7}
$$
Indeed (5) gives the required initial margin on the new box at $a_n$. Reaching $G$ anywhere in the interval would cost the full margin by the clipped variation argument. Hence $R_m<G$ throughout $[a_n,a_m]$, which continues the induction. A sufficient pointwise test on $I_n$ is $[R_m']_+\le S_n/\xi_n$ since $d_n<\epsilon$. In particular (2) allows $m\sqrt{C_m}\le S_n/(\chi\xi_n)$ there. The tests allow equality in the pointwise bounds and arbitrary responses outside the specified sets.

For example, whenever $\xi_n\le0.373$, **either** of the following upper bounds on $I_n$ suffices,
$$
    \boxed{m\sqrt{C_m}\le0.41}
    \qquad\text{or}\qquad
    \boxed{[2m(\mu_m-\mu_{2m})]_+\le0.058}.                      \tag{8}
$$
Indeed $0.373\cdot0.41<0.1533$ and $0.373\cdot0.058<0.02164$. For the nominal slope $\xi=11/(3\pi^2)$ one can increase $0.058$ to $0.0582$. Both the tested coefficient interval and the thickness in $R_m$ are $O(1/n)$. Conversely if the induction first fails by reaching $G$, there must be a point in $I_n$ exceeding both bounds in (8) simultaneously. This finite observation does not assert repeated failures along this one prescribed path.

For a bare coefficient $b$ choose the first even $N\ge n_0$ with $a_N\ge b$. For $a_{n_0}=0$ the proof covers every $b\ge0$. In the special case $a_n=\xi\log(n/n_0)$,
$$
             n_0e^{b/\xi}\le N<n_0e^{b/\xi}+2 .
$$
Thus (7) would give the explicit lattice floor $0.785/(n_0e^{b/\xi}+2)$ on cubes $L\ge2N$ and the signal bound (4) with $n=N$. If the **actual** coefficients satisfy $b_{\rm ref}(D)\le B+\xi\log D$ eventually, then $\limsup N/D\le n_0e^{B/\xi}$. By (5) we may always enlarge to a fixed larger physical size. Under the hypotheses of §2 this gives a physical floor of at least $0.785 e^{-B/\xi}/n_0$. More generally any schedule reaching the actual coefficients with $N/D$ bounded suffices. The [nominal calendar](WILSON_MATCHED_PRESSURE.md#1-conditional-pressure-estimate) alone does not establish a bounded error for the actual coefficients.

**Improvement using a third period.** On the old cube at $a_n$ write $F(s)=\log Z_s$, $R=2F(n)-F(2n)$ and
$$
 L=2[F(n)-F(m)]+\epsilon F(2n),\qquad
 M=v^3(G-R+L)-(v^3-1)G-(v^4-1)H(x-d).
$$
All scalar normalizations cancel. Before imposing the binary bound in §3 the spatial comparison gives $R_m(a_n)\le v^3(R-L)+(v^4-1)H(x-d)=G-M$. The intermediate moment bound at time $m$ gives $v^3(R-L)\le 2v^3Y(vt)-v^4Y(x)$, so $M\ge S_n\epsilon$. One may use any width between $S_n\epsilon$ and $M$ in both the band and the right side of (7).

In terms of the Rényi entropy $H_v=-\epsilon^{-1}\log\sum_i\pi_i^v$ at the old time $n$, $L/\epsilon=2H_v-R$. Therefore
$$
 M/\epsilon=v^4(G-R)/\epsilon+2v^3H_v-(1+v+v^2+v^3)(G+H(x-d)).
$$
The last cost is less than $0.04092$. For example, if $H_v\ge0.05$, the enlarged band can tolerate a positive derivative of $0.159$ at the nominal slope.

## 6. A cumulative alternative and a necessary spectral signal

An alternative allows occasional large responses. Suppose
$$
 b_{\rm ref}(D)\le B+a(D),\qquad
 0<c\le\frac{a(y)-a(x)}{\log(y/x)}\le C<1\qquad(y>x\text{ sufficiently large}).
$$
Use $\xi_n=(a(m)-a(n))/d_n$ on this tail. In (6) it suffices to show
$$
        \sup_N\sum_{\substack{n_0\le n<N\\ n\ {\rm even}}}
                     d_n(\xi_n-r_n)<\infty .                    \tag{9}
$$
Indeed (6) would give $b_N^*\ge a(N)-C_0$ for a fixed constant. Choose $N$ the next even integer above $KD$ with $c\log K>B+C_0$ and $K>1$. Then $b_{\rm ref}(D)<b_N^*$ and (4) applies with $N/D$ bounded. If a first crossing is infinite the conclusion already holds by (5).

There is a useful integral version. For finite crossings let
$$
 J_n=\int_{\mathcal B_n}\left([R'_m]_+-S/\xi_n\right)_+\,d\beta .
$$
Then $S_n\epsilon\le (S/\xi_n)(b_m^*-b_n^*)+J_n$. Summing shows
$$
 b_N^*\ \ge\ b_{n_0}^*+a(N)-a(n_0)-66/n_0-
                            S^{-1}\sum_{n_0\le n<N}\xi_n J_n .   \tag{10}
$$
Thus $\sum J_n<\infty$ also suffices. The intervals of integration have disjoint interiors in the coupling variable. An integrable envelope in $\beta$ for the **excess** over the critical response, restricted only to the thin bands, would prove the estimate.

**Which part of the covariance matters?** Use the spectral notation of [the strict subtraction](WILSON_SCORE_TRANSPORT.md#1-a-strict-wilson-subtraction). Let $C_m^{=}$ denote the squared norm of the equal-eigenvalue blocks in §1. In each eigenspace with positive eigenvalue $\lambda_i$ diagonalize the compression of $K'$ and put $s_i=K'_{ii}/\lambda_i$. With multiplicities and $\pi_i=\lambda_i^m/Z_m$,
$$
 C_m^{=}=\sum_i\pi_i(s_i-\mu_m)^2,\qquad
 C_m^{=}\le C_m^{\rm opt}\le C_m^*< C_m\quad (\beta>0).
$$
The last two bounds use ordinary time translates. The strict inequality is for the unmodified Wilson score on these boxes. The first quantity also follows by retaining only the terms with $\lambda_i=\lambda_j$ in the positive sum for $C_m$. This representation is measurable, for example by taking the limit of the same sums with factors $e^{-k(\lambda_i-\lambda_j)^2}$ using the continuous functional calculus of left minus right multiplication by $K$. In (1), (2) and (8) any of the three smaller quantities may be used.

Let $\Lambda_n$ be the mean of $m\sqrt{C_m^{=}}$ on $\mathcal B_n$, or any upper bound on it. Use $U_n=\chi\Lambda_n$ in (6) and $\Lambda_{*,n}=S/(\chi\xi_n)$. Then
$$
          \sum_n d_n(\Lambda_n-\Lambda_{*,n})_+<\infty           \tag{11}
$$
suffices. Indeed $(\xi_n-r_n)_+\le\xi_n(\Lambda_n-\Lambda_{*,n})_+/\Lambda_{*,n}$. For a nominal envelope with bounded error, $\xi_n=\xi$ gives
$$
   \Lambda_*=\frac{S}{\chi\xi}=0.4142059169\ldots,\qquad
   S/\xi=0.0584548543\ldots .
$$

**Allowing an unbounded error.** Suppose only $\limsup b_{\rm ref}(D)/\log D\le \xi$. One can choose $a(D)=\xi\log D+g(\log D)$ with $\xi_n\to\xi$. For example take
$$
 M_k=\sup_D(b_{\rm ref}(D)-\xi\log D-(\log D)/k)_+,\qquad
 g(u)=\inf_{k\ge1}(u/k+M_k).
$$
Take the supremum over the refining sequence with $D\ge1$, after discarding any finite prefix. Each $M_k$ is finite. This nonnegative nondecreasing concave majorant of the excess is $o(u)$, so its secant slopes on the tail tend uniformly to zero. In §5 use $a_n=a(n)-a(n_0)$ with $n_0$ sufficiently large. Then $\xi_n\le0.373$ and $a_N\ge b_{\rm ref}(D)$ once $N\ge KD$ with $\xi\log K\ge a(n_0)$. This constructs the schedule independently of the purity data. It does not justify using the constant critical value in (11) if the correction grows.

Consequently under the leading upper bound and the field hypotheses, accumulation of positive energies at zero would force an unbounded deficit in (9) and divergence of $\sum J_n$. In particular infinitely many bands contain points with $R_m'>S/\xi_n$. At those points (2) requires
$$
             \boxed{\liminf m^2 C_m^{=}\ge\Lambda_*^2>0.17156 .}  \tag{12}
$$
This is weight at **exactly zero** in the positive measure $m^2\sum_{ij}a_{ij}\delta_{m\log(\lambda_i/\lambda_j)}$ of [the time-translate calculation](WILSON_SCORE_TRANSPORT.md#2-a-projection-using-additional-time-translates). Any finite weak limit along those points retains an atom of at least $\Lambda_*^2$ by the closed-set inequality. The necessity of (12) needs no assumption of weak convergence or uniform exponential moments. Off-diagonal entries joining distinct eigenvalues, even very close ones, cannot produce the required derivative alone.

## 7. Disjoint bands and an integrated upper bound

There is a way to remove the first-crossing locations and the supremum over sizes from the last test. For each even $m=n+2$ define
$$
 E_m=\{\beta\ge0:G-S_n\epsilon<R_m(\beta)<G\}.
$$
**The sets $E_m$ are pairwise disjoint.** If $R_m<G$, (5) puts every subsequent even size at or below the lower endpoint of its own band. Thus at a given coupling at most one size contributes, even over all $m$.

Fix a finite even upper size $N$. Set $W_N(\beta)=m\sqrt{C_m^{=}}$ and $V_N(\beta)=2m(\mu_m-\mu_{2m})$ when $\beta\in E_m$ for $n_0<m\le N$, and zero otherwise. Write $[y]_0^w=\min(w,\max(0,y))$ and $w_n=2S_n/n$. The finite identity is
$$
  \int_0^b V_N\,d\beta
     =\sum_{\substack{n_0\le n<N\\n\ {\rm even}}}
                  [R_{n+2}(b)-G+w_n]_0^{w_n}.                    \tag{13}
$$
Indeed at zero all terms vanish since $w_n<G$. Differentiate each clipped term almost everywhere. The level sets at the two endpoints contribute zero derivative almost everywhere. This identity retains every signed cancellation in the coupling variable.

If $R_N(b)>G$, (5) forces all earlier sizes above $G$, so every term in (13) is saturated. In particular, for $b>0$,
$$
 \boxed{\displaystyle
 \log(N/n_0)-66/n_0
    \le \frac1S\int_0^b V_N
    \le \frac{\chi}{S}\int_0^b W_N
    \le \frac{\chi}{S}\sqrt{b\int_0^b W_N^2}.}                  \tag{14}
$$
Here the first inequality uses $w_n/S\ge d_n(1-33/n)$. The other two hold without a failure at $N$. Thus an upper bound on any integral strictly below the required amount forces (4) on **all** sufficiently large spatial cubes, starting at $2N$. In particular a directly testable sufficient condition uses ordinary time translates,
$$
 b\sum_{\substack{n_0<m\le N\\m\ {\rm even}}}
           \int_{[0,b]\cap E_m} m^2 C_m^*\,d\beta
     < (S/\chi)^2[\log(N/n_0)-66/n_0]^2 ,                       \tag{15}
$$
provided the bracket is positive. The same test works with $C_m$ or $C_m^{\rm opt}$. The integrals have no volume or multiplicity factor beyond what is displayed.

For the histories obeying [J2–J3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/calendar.md#1-histories-and-the-extra-inputs), $b=b_{\rm ref}(D)\sim \xi\log D$ in this normalization. Choose $N$ the next even integer above $KD$ at any one fixed $K>0$. With the ordered limits and field hypotheses in §2, accumulation of positive energies at zero would require failures of the purity test at arbitrarily fine cutoffs. At those failures (14) implies
$$
 \boxed{\displaystyle
   \limsup_{D\to\infty}\frac1{b_{\rm ref}(D)}
      \sum_{\substack{n_0<m\le N\\m\ {\rm even}}}
        \int_{[0,b_{\rm ref}(D)]\cap E_m} m^2 C_m^{=}\,d\beta
    \ \ge\ \frac{S^2}{\chi^2\xi^2}=0.1715665416\ldots .}        \tag{16}
$$
This is an average over the **entire** bare interval, counting zero where no band is active. Even arbitrarily large peaks must supply this integrated weight. A strict upper bound below this number for the ordinary opposite-step covariance, or for the smaller shifted covariance, suffices. The exact critical case can be treated with the finite inequality (14) or with a schedule that accounts for subleading errors as in §6.

The [finite checks](scripts/wilson_purity_response.py) verify the numerical constants, spectral inequalities on control matrices and clipped integration on piecewise linear controls. The [Lean audit](scripts/CheckWilsonPurityResponse.lean) covers 41 declarations, including the projection estimates, finite telescope, disjoint bands and energy test. The integral identities enter the formal calculation as hypotheses. The Wilson operator analysis and physical passage are mathematical arguments for review. **No bound below (16) on the physical Wilson trajectory is proved here.**
