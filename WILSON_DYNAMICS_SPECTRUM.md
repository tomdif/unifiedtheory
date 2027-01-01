# One spatial link in an alternating sweep with a noisy time-zero slice

31 December 2026 · Finite proof for review · [Pinned single-link estimates](WILSON_DYNAMICS_STRIPS.md) · [Plaquette control](WILSON_FACE_LAPLACE_ORDER.md) · [Checks](scripts/check_wilson_dynamics.py) · [Finite Lean deductions](UnifiedTheory/Audit/WilsonDynamics.lean)

## 1. A spectral bound with finite total weight per spatial site

Use the ordinary periodic four-dimensional $SU(2)$ Wilson action at half-trace coefficient $b>0$, with $N=2m\ge6$ time ticks, three spatial sides $n\ge 6$, $S=n^3$ and $3S$ spatial links per cut. Use all electric sectors. Write $Q$ for the gauge-projected transfer in Perron units, $Z=\operatorname{Tr}Q^N$, $X_j$ for the spatial cut at tick $j$, and $Y=X_m$. There is no change of coefficient. All information quantities are in nats.

Observe the whole time-zero slice by $O_s=\sqrt s X_0+G$, with independent standard Gaussian noise in all $12S$ real coordinates, for $0<s<\infty$. Keep the law of the original field fixed. Select one fixed spatial link $e$ at zero and write $U=(X_0)_e$ as a real four-vector. Form
$$
   F_s=\mathbb E[U\mid X_{-1},X_1,O_s]-\mathbb E[U\mid O_s] .
$$
On the joint law of all spatial cuts and the observation, let $P_{\rm o},P_{\rm e}$ be conditional expectations retaining respectively the odd and even cuts, **both retaining $O_s$**. Put $R_s=P_{\rm o}P_{\rm e}P_{\rm o}$. This is a positive self-adjoint contraction. Define a finite measure by
$$
     \nu(B)=\tfrac12\int_0^\infty
              \langle F_s,\mathbf1_B(R_s)F_s\rangle\,ds ,
$$
using the ordinary $L^2$ inner product summed over the four coordinates. Equivalently define its moments by the powers of $R_s$ and extend from polynomials on $[0,1]$. The projections integrate complete alternating time slices, including the likelihood of the single observation at zero. Conditional averages are defined by positive finite lattice kernels and Gaussian densities.

For $k=\lfloor(m-1)/2\rfloor$, the result is
$$
 \boxed{\begin{aligned}
   \log Z &\le 3S\inf_{\deg p\le k,\ p(1)=1}
                         \int_0^1 |p(x)|^2\,d\nu(x),\\
   3S\,\nu([0,1]) &= I(X_0\mathbin{,}(X_{-1},X_1))\\
    &\le (2S-2)\tfrac32(1+\log 6)+3\log(1/w(6b)),\\
   \nu(\{1\})&=0,\qquad
   w(z)=\int_{SU(2)}\exp[-z(1-\operatorname{Re}v)]\,dv .
 \end{aligned}}                                                     \tag{1}
$$
Here $dv$ is normalized Haar. Thus on the logarithmic Wilson trajectory the total weight **per link** is uniformly bounded, with no loss of $\log N$ and no truncation of link densities. There is just one homogeneous observation experiment, without ordered exact constraints on old links in the sweep. The proof uses the ordering only for the entropy estimate. The point $x=1$ can still be approached as the cutoff changes. The rate of approach is the central unsolved issue.

## 2. Information as an integral of prediction errors

For any other finite collection of cuts $B$ excluding zero, independent of the observation noise given $X_0$, use
$$
 I(X_0,B)=\tfrac12\int_0^\infty
 \mathbb E\left\|\mathbb E[X_0\mid B,O_s]-\mathbb E[X_0\mid O_s]\right\|^2 ds . \tag{2}
$$
This follows from the [Gaussian information and estimation identity of Guo, Shamai and Verdú](https://arxiv.org/abs/cs/0412108) applied without and with $B$. For detail, if $p_s$ is the density of $O_s$ and $a_s(h)=\mathbb E[X_0\mid O_s=h]$, then
$$
 \partial_s p_s=-\operatorname{div}(p_s a_s)/(2\sqrt s),\qquad
 \nabla\log p_s=-h+\sqrt{s}\,a_s(h).
$$
Differentiate the differential entropy and integrate by parts, using $\mathbb E[a_s(O_s)\cdot O_s]=\sqrt{s}\mathbb E\|X_0\|^2$. Its derivative is half the squared prediction risk. Conditional densities give the same identity, and subtraction gives the integrand in (2) by orthogonality. At each fixed lattice the signal is bounded, giving Gaussian domination on compact positive strength intervals. At strength zero the information $I(O_s,B)$ tends to zero by the bound $s\mathbb E\|X_0\|^2/2$ on $I(X_0,O_s)$. As $s\to\infty$, $O_s/\sqrt s$ converges in probability to $X_0$. Lower semicontinuity of relative entropy under weak convergence of both laws and data processing give $I(O_s,B)\to I(X_0,B)$.

Translation and cubic symmetry give equal integrated contributions from each of the $3S$ spatial links, including their four coordinates together. This proves the equality in (1). Using $B=Y$ instead and writing
$$
   G_s=\mathbb E[U\mid Y,O_s]-\mathbb E[U\mid O_s],
$$
gives $I(X_0,Y)=(3S/2)\int_0^\infty\|G_s\|_2^2ds$. In this notation $I(A,B)$ denotes mutual information of two variables. Also $\log Z\le I(X_0,Y)$ since the square root of their joint density is the pointwise kernel $Q^m/\sqrt Z$. Its affinity with the product of its marginals is at most $1/\sqrt Z$ by the operator norm and at least $\exp[-I(X_0,Y)/2]$ by Jensen.

## 3. Why the polynomial comparison survives the observation

Conditioning on $O_s$ multiplies the cyclic density by a positive function of $X_0$ alone. Given the opposite parity, cuts of the integrated parity are still independent with nearest-neighbor conditional laws. Thus $\mathbb E[F_s\mid Y,O_s]=G_s$. The locality argument in [the pinned proof §3](WILSON_DYNAMICS_STRIPS.md#3-one-density-in-two-alternating-projections) gives
$$
                  \langle R_s^j F_s,G_s\rangle=\|G_s\|_2^2
                             \quad(0\le j\le k).                    \tag{3}
$$
Indeed $F_s$ starts on times at distance one from zero, with the observation always available. The first rightmost odd projection fixes it. Each further parity integration enlarges its time support by at most one layer. Immediately before each of the $2j$ integrations, the support is within distance $2j\le m-1$ of zero. If the antipodal site is integrated too, disjoint integrated sites are conditionally independent. If it is retained, the pairing is preserved by projection. This proves (3) for either parity of $m$.

Cauchy–Schwarz gives $\|G_s\|_2^2\le\|p(R_s)F_s\|_2^2$ for every allowed polynomial. Integrating proves the first line of (1). At fixed $s$ the conditional measure given the observation is equivalent to product Haar on the list of spatial cuts. The intersection of the two retained subspaces consists only of functions of the observation. Equality in norm for the projections forces membership in this intersection. The centering in $F_s$ excludes this eigenspace.

## 4. The Wilson action bounds the whole integral

Apply the chain rule for $I(X_0,(X_{-1},X_1))$ in the [tree and square order](WILSON_DYNAMICS_STRIPS.md#2-ordering-the-cut-and-disposing-of-the-winding-data). The $S-1$ tree links are independent of the neighboring cuts by vertex gauge invariance at time zero. Reveal the three closing links through the origin. After that, each remaining link completes a spatial square with its other three links revealed. There are $2S-2$ such links.

Every unrevealed link conditioned on all other raw spacetime links has density proportional to $e^{b v\cdot A}$ with $|A|\le6$, hence maximum at most $1/w(6b)$. A mixture has the same bound. Therefore its conditional entropy relative to Haar given the preceding entries and the two neighboring cuts is at least $\log w(6b)$. Before those cuts are shown, the entropy is at most zero on each of the first three closing links. On a square completion it is at most $\log w(b)+b\mathbb E S_f$ after averaging over the prefix, by comparison with the density $e^{-b S_f}/w(b)$ around the known three-link path. Here $S_f$ is the price $1-\operatorname{Re}U_f$.

The [single-face estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) gives $b\mathbb E S_f\le3/2$ and $w(b)/w(6b)\le6^{3/2}$. Sum the entropy differences to obtain (1). Also $\log(1/w(6b))\le C+(3/2)\log(1+b)$ by integrating on a cap of radius $(1+b)^{-1/2}$. If $n\ge2(1+b)$, the three closing contributions together are bounded by $C e^{-c n/(1+b)}$ by the [straight loop argument](WILSON_DYNAMICS_STRIPS.md#2-ordering-the-cut-and-disposing-of-the-winding-data), since both neighboring slices lie in the conditioned exterior there.

## 5. The slow part and a numerical threshold

Write $W_N(u)=\nu([1-u,1])$ for $0\le u\le1$ and $l=k+1$. The Fejér polynomial
$$
     p(x)=\left(\frac{\sin(l\theta/2)}
                       {l\sin(\theta/2)}\right)^2,\qquad
                  \cos\theta=2x-1
$$
has degree $k$ and $p(1)=1$. Its square is at most $\min(1,l^{-4}(1-x)^{-2})$. Integrating this envelope by layers gives
$$
    \log Z\le\frac{3S}{l^4}
           \left[\nu([0,1])+2\int_{l^{-2}}^1 W_N(u)u^{-3}\,du\right]. \tag{4}
$$
The term for all $1-x\le l^{-2}$ is already counted, including any atom at the threshold. Conversely $W_N$ is a nonnegative quantity defined by stationary conditional predictions. No signed subtraction between different physical volumes occurs.

For example, take $n=2N$ and $b=O(\log N)$. For any fixed $0<u_0<1$, on the required simultaneous witnesses, the single-link estimate
$$
    W_N(u)\le 0.0000217\,u^{3/2}\quad(l^{-2}\le u\le u_0)             \tag{5}
$$
would give $\limsup\log Z\le6144\cdot0.0000217=0.1333248<\log(1.14315)$. Indeed a coefficient $A$ gives at most $4Al$ for the integral term including its factor two, the rest is $O_{u_0}(1)$ inside the brackets, and $l/N\to1/4$. The decimal comparison follows already from the first four alternating terms for $\log(1+0.14315)$. Thus (5) would activate the [finite corner implication](WILSON_COUPLED_CORNERS.md#1-result) with its separate physical extraction requirements. A bound $C u^{3/2+\epsilon}$ for fixed $\epsilon>0$ all the way down to $l^{-2}$ would instead force $Z\to1$. At fixed nonzero physical size such a conclusion can conflict with [nontriviality](WILSON_PATCH_NECESSITY.md), which is why a small positive allowance matters.

One can also use the Chebyshev polynomial in [the pinned proof §5](WILSON_DYNAMICS_STRIPS.md#5-which-part-of-the-conditional-dynamics-still-matters). For $0<\lambda<1$,
$$
      \log Z\le 3S\left[W_N(\lambda)
                       +4e^{-4k\sqrt\lambda}\nu([0,1])\right].        \tag{6}
$$
For $n\asymp N$, $b=O(\log N)$ and $\lambda=(\gamma\log N/N)^2$ with $\gamma>3$, the second term including the spatial multiplier is $O(N^{3-\gamma})$. The finite upper bound on the whole measure does not control $W_N$ at either scale.

## 6. A second estimate when each step spans several ticks

Sample the original ring every $h$ ticks, assuming $N=2mh$, $m\ge3$, and retain its original spatial size and coefficient. Use this new $m$ in $k$ and replace $Q$ by $Q^h$ in the sweep. The true partition in Perron units is still $Z=\operatorname{Tr}Q^N$. The likelihood of the time-zero observation has not changed. Denote the corresponding measure by $\nu_h$ and $z(r)=\operatorname{Tr}Q^r$. Then
$$
   3S\nu_h([0,1])=I(X_0,(X_{-h},X_h))
                     \le 2\log z(2h)-\log Z .                       \tag{7}
$$
This supplies a bound independent of mesh size on the **sum over the whole slice** if the earlier trace is bounded at a fixed physical lag. The equality in (1) and the polynomial comparisons carry over, since the sampled cyclic process has exactly the required nearest-neighbor factorization.

Here is a proof of (7). Use probability Haar for the reference, $K_j=Q^j$, $\pi_j(x)=K_j(x,x)/z(j)$, $M=\int\pi_N\log\pi_N$, and $H_j=\mathbb E\log K_j(X_0,X_j)$ on the $N$ ring. The three-cut density at $x=X_0$, $y=X_{-h}$, $z=X_h$ is
$$
   p(x,y,z)=K_h(x,y)K_h(x,z)K_{N-2h}(y,z)/Z .
$$
Integrating out $x$ yields the two-endpoint density. Consequently $I(X_0,(X_{-h},X_h))=2H_h-H_{2h}-M$. Compare $p$ to
$$
   q(x,y,z)=\frac{K_h(x,y)^2 K_h(x,z)^2}{z(2h)^2\pi_{2h}(x)} .
$$
This has mass one by composition. Expansion gives the exact correction
$$
 \begin{aligned}
 I(X_0,(X_{-h},X_h))
   &= 2\log z(2h)-\log Z\\
   &\quad-D_{\rm KL}(p\Vert q)-D_{\rm KL}(\pi_N\Vert\pi_{2h})
                    -(H_{2h}-H_{N-2h}).
 \end{aligned}                                                       \tag{8}
$$
The last difference is nonnegative since $4h\le N$ and the $H_j$ decrease by the [bridge identity](WILSON_ALIGNMENT_GAIN.md#3-the-slope-at-the-middle-of-the-ring). In particular one may pay for the faster modes in (6) using $4 e^{-4k\sqrt\lambda}(2\log z(2h)-\log Z)$ instead of the bound proportional to $S$. This comparison requires no application of a Wilson plaquette estimate at a coarsened bare coupling.

**Remaining issue.** The estimate (5), or another sufficiently small bound for the integral in (4), needs control of the actual slow response. These are conditional sweep rates. They have no direct identification with physical energies. The Gaussian observation identities, trace comparisons and finite examples do not by themselves prove such control.

## 7. A larger allowance at the same critical exponent

The coefficient in (5) can be increased to **$0.0000261$** with all other conditions unchanged. Keep the squared Fejér polynomial but use its shape at the endpoint. Put $r=l\sqrt{1-x}$,
$$
 P(r)=1-r^2/6+r^4/120-r^6/5040+r^8/362880 .
$$
A decreasing envelope, up to an additive $o(1)$ uniform on $0\le r\le4$, is
$$
 g(r)=
 \begin{cases}
 1 &0\le r<1,\\
 P(r)^4+1/256&1\le r<5/2,\\
 1/256 &5/2\le r\le4,\\
 r^{-4}&r>4.
 \end{cases}
$$
Indeed on the compact interval the exact squared polynomial $(\sin(l\arcsin(r/l))/r)^4$ converges uniformly to $(\sin r/r)^4$, taking removable limits. The alternating series upper bound $P$ is positive through $5/2$. Its derivative is negative there for positive $r$, by grouping the first two nonzero derivative terms and the last two. On $[5/2,\pi]$, $\sin r/r$ is decreasing and at $5/2$ it is bounded by $P(5/2)<1/4$. From $\pi$ to 4 use $|\sin r|\le r-\pi$. Outside the compact interval the envelope holds exactly by the numerator bound.

For $1\le r\le l\sqrt{u_0}$ the cumulative measure in $r$ is at most $A r^3/l^3$ by (5) with coefficient $A$. For $r<1$ use its bound at 1. The uniform approximation error on $[0,4]$ therefore contributes $o(l^{-3})$. Compare against the decreasing envelope by layers. On $r>l\sqrt{u_0}$ use the total mass bound, costing $O_{u_0}(l^{-4})$. The coefficient of $A/l^3$ is at most
$$
   3\int_0^\infty r^2g(r)\,dr
     = 1+63/256+3/4+3\int_1^{5/2}r^2 P(r)^4\,dr<3.33 .
$$
This comparison needs the cumulative bound only above 1 since $g$ is constant below 1. At downward jumps use the upper value at the jumping point, which leaves the comparison integral unchanged. The last integral is an exact rational number by expansion. The resulting bound is $1536(3.33)(0.0000261)=0.133498368<\log(1.14315)$.

## 8. Two ranges of the observation strength

Here $\nu_I$ denotes the part of $\nu$ integrated over strengths in $I$. For $n\ge16$, $0<s\le1$ and $T\ge1$,
$$
 \nu_{(0,s)}([0,1])\le C\left(\frac{s^4}{(1+b)^2}+s^5\right),
 \qquad
 \nu_{(T,\infty)}([0,1])\le C(1+b)/T .                             \tag{9}
$$
In particular, for $b=O(\log N)$ and $n\asymp N$ the two ends contribute $o(1)$ even after summing all spatial links if $s=o((1+b)^{1/2}N^{-3/4})$ and $T/((1+b)N^3)\to\infty$.

### Low strength

By (2) up to strength $s$, $3S\nu_{(0,s)}([0,1])$ is the information between $O_s$ and the two neighbors. Before observing apply fresh independent Haar gauges at all vertices of time zero. This preserves the joint law with the neighbors. Bound the information by the expected divergence of the observation given the original field from the reference channel on the identity spatial array with independent Haar gauges. This follows by data processing and the relative entropy chain rule.

Reveal observations edge by edge. We give the conditional density estimate needed in this chain. Write $a=\sqrt s$, and at the next edge $e$ let $D$ consist of vertices at graph distance at most five from either endpoint. Fix the outside gauges temporarily. The previously observed edges meeting $D$ form a bounded list $J$. Write $z_f$ for the observed vectors including $z_e$, $U_f^g$ for the edge after the gauge, and
$$
       L_I(a)=\log\int\exp\!\left(a\sum_{f\in I}z_f\cdot U_f^g\right)
                                      \prod_{v\in D}dg_v .
$$
Relative to standard Gaussian the conditional log density is $-a^2/2+L_{J\cup\{e\}}(a)-L_J(a)$. Terms in the prior observations disjoint from $D$ cancel. The Taylor coefficients through degree four in this difference are sums of joint cumulants of lists of at most four edge variables including $e$. These vanish for a disconnected list by independence, since the joint log moment function splits. Connected lists this short miss the boundary of $D$. Center signs of Haar at each vertex force even incidence everywhere, including in each nonzero product of moments in the cumulant expansion.

On the cubic graph with these periods the only remaining supports are trees with even edge multiplicities and four-cycles. On trees all link matrices can be removed by changes of integration gauges. On a four-cycle with each edge used once, proper nonempty subsets have zero joint moment by the same parity argument. Remove three link matrices along the tree and average the remaining holonomy by common conjugation. The fourth factor is real linear in that holonomy and its conjugation average is $\operatorname{Re}U_f$ times the identity, here with $f$ denoting the square. Thus the change from the flat channel is bounded by $C(1+H)^4$ times the sum of the local square prices, where $H=\sum_{J\cup\{e\}}|z_f|$.

Derivatives of $L_I$ of order five are bounded by $CH^5$ since they are fixed-order cumulants of a variable bounded by $H$ under its tilted law. All estimates are uniform in the outside gauges. With $B_e$ the sum of the finitely many relevant square prices, the log densities of the actual and flat channels differ by at most $C(1+H)^5(a^4 B_e+a^5)$. They lie between $-a|z_e|-a^2/2$ and $a|z_e|-a^2/2$. The absolute density difference thus costs an additional factor $e^{a|z_e|}$. This bound holds between any two outside choices and passes to mixtures even with different conditional mixing laws. The reference density is bounded below by $e^{-a|z_e|-a^2/2}$.

Use relative entropy at most chi-square divergence at this step. Integrate $z_e$ against standard Gaussian and then average the earlier observations given the original field. All polynomial and the required exponential moments on the bounded list are uniformly finite since the shifts have modulus at most one. This leaves $C(a^8 B_e^2+a^{10})$. Each square price has second moment at most $C/(1+b)^2$ by the face estimate and boundedness at small $b$. Sum and divide by $3S$.

### High strength

Let $y=(O_s)_e/\sqrt s$ and $w=y/|y|$ off the null event $y=0$. Use either conditioning in $F_s$. Let $p$ be the conditional prior density of the link given all data in that conditioning except its own Gaussian observation. Its tangential log gradient is a conditional average of the full six-staple score given these data and $U$. Consequently $\mathbb E|\nabla\log p(U)|^2\le18b$. Indeed condition on all the other raw links and integrate the squared log score of $e^{b U\cdot A}$ by parts on the unit three-sphere, using $\Delta U=-3U$ and $|A|\le6$. The other noises are independent.

Write $\Pi_U=I-UU^\top$ and take posterior expectation at the indicated data. Sphere integration by parts with density proportional to $p(U)e^{s y\cdot U}$ gives
$$
       s|y|\,\mathbb E[\Pi_U w\mid\text{data}]
                =\mathbb E[3U-\nabla\log p(U)\mid\text{data}].
$$
Use $U-w=-\Pi_U w+U(1-U\cdot w)$ on $|y|\ge1/2$. The second term has mean square $O(s^{-2})$ since $1-U\cdot w=|U-w|^2/2$ and $|U-w|\le2|U-y|$. The exceptional event has exponentially small probability in $s$. Conditional Jensen thus bounds the squared distance of either predictor from $w$ in expectation by $C(1+b)/s^2$. Integrate to get the second part of (9).

The two omitted intervals still leave a growing range of strengths. No estimate in these arguments makes the remaining slow weight satisfy (5).

## 9. A single raw link after two random waiting times

There is a version without estimating a sweep spectrum or a conditional link density. Keep $l=k+1$ from §5. Draw two independent random integers $J_1,J_2\ge0$ with probability generating function
$$
       \mathbb E x^{J_i}=\frac1{1+B(1-x)},\qquad B=(l^2-1)/3 .
$$
These are geometric waiting times counting failures, each with mean $B$. Draw the ordinary field and $O_s$. Keeping $O_s$ fixed throughout, first resample the even cuts given the odd cuts. Then repeat the following pair of operations $J_1+J_2$ times. Resample the odd cuts given the even ones, then the even cuts given the odd ones. Each update uses the exact conditional law including the observation. Denote the original tagged quaternion link by $U$ and the final one by $U'$. Take a third value $U''$ independently from the conditional law given only $O_s$. Define
$$
                 C_N(s)=\mathbb E[U\cdot (U'-U'')].
$$
All three use the same coordinates and observation. The subtraction removes the agreement due to the shared observation alone. Then
$$
        C_N(s)\ge0,\qquad
        \boxed{\displaystyle \log Z\le \frac{3S}{2}
                                 \int_0^\infty C_N(s)\,ds .}         \tag{10}
$$
For $n=2N$, a sufficient test for the first row of [the finite corner theorem](WILSON_COUPLED_CORNERS.md#1-result) is
$$
     \boxed{\displaystyle
       \limsup N^3 \int_{s_-}^{s_+} C_N(s)\,ds\le0.01114 ,}           \tag{11}
$$
using the endpoint scales of §8 on the common-coefficient witnesses. Indeed $12(0.01114)=0.13368<\log(1.14315)$. The test uses one tagged link and full spatial updates. It still requires a bound on a collective mode through the law of these updates.

To prove (10), set $f=U-\mathbb E[U\mid O_s]$. For a fixed value $j=J_1+J_2$, the covariance is
$$
   \langle f,P_{\rm o}(P_{\rm e}P_{\rm o})^j f\rangle
                          =\langle F_s,R_s^j F_s\rangle .
$$
Here $P_{\rm o}f=F_s$, and the independent third sample accounts for the centering. Average the two waiting times to get the spectral weight $(1+B(1-x))^{-2}$. In particular $C_N(s)\le\|F_s\|_2^2$, so the endpoint errors in (9) apply directly.

For completeness let $v=1-x=\sin^2(\theta/2)$. The Fejér polynomial in §5 has the product representation
$$
           p(1-v)=\prod_{j=1}^{l-1}
                     \left(1-\frac{v}{\sin^2(\pi j/l)}\right).
$$
This follows from its zeros and degree, with pairs $j,l-j$ giving double zeros and a single endpoint zero if $l$ is even. The normalization is $p(1)=1$. Its linear coefficient in $v$ is $-(l^2-1)/3$ by Taylor expansion of the sine quotient. Before the first zero, multiply $1-u\le e^{-u}$ for the factors to obtain $p(1-v)\le e^{-Bv}\le1/(1+Bv)$. Beyond it, $v\ge\sin^2(\pi/l)\ge4/l^2$ for $l\ge2$, so $p(1-v)\le1/(l^2v)\le1/(1+Bv)$. For $l=1$ the polynomial is constant. Insert the squared bound in (1). This proves (10).

**Scope.** The stationary covariance in (11) has not been bounded at the required scale on the refining Wilson family. The [Lean file](UnifiedTheory/Audit/WilsonDynamics.lean) covers finite algebra, including the weighted polynomial comparison. The [diagnostics](data/wilson_dynamics.json) exercise separate steps using finite models. Neither verifies the analytic continuum passage.
