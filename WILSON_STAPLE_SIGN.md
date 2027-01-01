# A local Wilson observable defeats the bare orbit covariance bound

30 December 2026 (New York) · Proof for review · [Raw bound](WILSON_BALANCED_PATCH.md) · [Fixed resolution](WILSON_ORBIT_PATCH.md) · [Test (11)](WILSON_RARE_PROBES.md#6-the-remaining-interval) · [Distant bands](WILSON_REMOTE_PROBES.md) · [Lean deductions](UnifiedTheory/Audit/WilsonStapleSign.lean) · [Finite replay](scripts/check_wilson_staple_sign.py) · [Record](data/wilson_staple_sign.json)

## 1. Result on a refining Wilson lattice

Use the periodic four-dimensional isotropic $SU(2)$ Wilson integral of side $r$ and density proportional to $\exp(b\sum_f\operatorname{Re}U_f)$. Suppose $c_1\log r\le b\le c_2\log r$ for fixed $0<c_1\le c_2<\infty$. With $d=16r^4$ real link coordinates, sample $j$ independent uniform indices with replacement and conditionally independent signs of means $Y_e/2$ on the selected coordinates of the same field. Write $L_j$ for the indices and signs, $O$ for the gauge orbit and $t=j/d$. Use
$$
  \Sigma_j^{\rm inv}=\operatorname{Cov}\big(\mathbb E[Y\mid O,L_j]\mid L_j\big),
  \qquad C_\theta[i,n)=\frac1d\sum_{j=i}^{n-1}
                       U_\theta(\|\Sigma_j^{\rm inv}\|_{\rm op}),
$$
where $U_\theta$ averages the largest probability mass $\theta$, splitting ties.

For every fixed $a>0$, uniformly for $(\log b)^{12}\le t\le b/\log b$,
$$
  \boxed{\displaystyle U_{r^{-a}}(\|\Sigma_j^{\rm inv}\|_{\rm op})
             \ \ge\ (4+a-o(1))\frac{\log r}{t}.}                 \tag{1}
$$
In particular for $J=o(d)$ and $\liminf M/(bd)>0$,
$$
  \boxed{\displaystyle\liminf_{r\to\infty}
    \frac{C_{r^{-a}}[J,M)}{\log r\,\log\log r}\ \ge\ 4+a.}       \tag{2}
$$
At $a=2$ this rules out [the bare test (11)](WILSON_RARE_PROBES.md#6-the-remaining-interval) **even on the orbit matrix**. The displayed lower coefficient agrees with that in the [raw calculation](WILSON_BALANCED_PATCH.md#5-a-stronger-elementary-proof-on-the-bare-lattice) for $a>0$. The [typical-history argument](WILSON_TYPICAL_ORBIT.md) gives the lower coefficient in (2) also for $a=0$.

Only **two real invariant readings in a fixed neighborhood** will be used at any one patch. At growing $b$ we cannot pay the fixed-level factor $e^{2A}$ of [the earlier proof](WILSON_ORBIT_PATCH.md#5-choosing-one-possible-completion-of-a-partial-record). Instead we keep three links free of data until the last answers are specified. The local Wilson conditional law resolves a displacement much smaller than a unit link. Comparing the three displacements recovers a sign that almost all of a long boundary shares. This will be a direction chosen after seeing the record, as allowed by the operator norm.

## 2. Design and probability

Put $x=\log r$, $l=\log b$. Fix $\eta>0$ small enough that $\alpha=(1-\eta)(4+a)>4$. Use a segment $Q$ of $L$ sites $0,\hat1,\ldots,(L-1)\hat1$ and take $L$ largest with
$$
                    m=6L+2\le \alpha x/t.
$$
Thus its $m$ exits satisfy $m=(1-o(1))\alpha x/t\to\infty$ uniformly. Orient them outwards. Reversing a link conjugates the quaternion, which only reverses the convention for its imaginary signs. The positive-coordinate sampling rule remains the same after this change of convention.

Set $w_i=-i\hat1$ for $0\le i\le3$. The three links $q_i:w_i\to w_{i+1}$ for $0\le i\le2$ run straight outwards at the left end. Only $q_0$ is a boundary link. Define $u_i:w_i\to w_i+\hat2$ for $0\le i\le3$ and $v_i:w_i+\hat2\to w_{i+1}+\hat2$ for $0\le i\le2$. Only $u_0$ of these seven links is on the boundary. The boundary together with $q_1,q_2$ is a forest of stars with one extended arm, so all its links are independent Haar and independent of the orbit by vertex gauge integration.

Take
$$
 n=2\lfloor t/2\rfloor,\quad N=2\lfloor b/(2l^2)\rfloor,\quad
 h=\lceil\sqrt b\,l^2\rceil,\quad
 \delta=1/l,\quad \rho=l^2/\sqrt N .
$$
The following event $E$ pertains to the indices and part of the answers.

* On each of the $m-2$ exits other than $q_0,u_0$ use zero real visits and $n$ visits in each of the three imaginary coordinates with equal sign counts. Use the same rule with $N$ in place of $n$ on $u_0$.
* On the six links $u_1,u_2,u_3,v_0,v_1,v_2$ prescribe $N$ visits per coordinate, leaving all signs unrestricted.
* On each of $q_0,q_1,q_2$ prescribe $h$ visits in each of the first two imaginary coordinates and no others. Hold back all their $6h$ answers. Include all other answers and all indices in the partial record $L^-$.

These are exact counts on $4(m+8)$ coordinates. All remaining visits are elsewhere. No change to the sampling law is made. Write $p=\Pr(E)$. Then
$$
                  \log p=-mt+o(x)=-\alpha x+o(x).                 \tag{3}
$$
Indeed put $K=3(m-2)n+27N+6h$. With $H_s$ the balanced Haar integral and $B_s=2^{-s}\binom{s}{s/2}$ as in [the forest calculation (4)–(6)](WILSON_BALANCED_PATCH.md#2-a-balanced-record-on-the-boundary-of-a-square),
$$
 p=\frac{(j)_K(1-4(m+8)/d)^{j-K}}
          {d^K(n!)^{3(m-2)}(N!)^{27}(h!)^6}
          (B_n^3 H_n)^{m-2} B_N^3 H_N .
$$
Here the avoidance of the eight additional links costs $O(t)$ in the logarithm. The exceptional counts cost $O(t+(N+h)\log b)=o(x)$, and each ordinary exit contributes $-t+O(\log t)$ by Stirling and $c s^{-3/2}\le H_s\le1$. Replacing $(j)_K/d^K$ by $t^K$ and the avoidance factor by $\exp(-4(m+8)t)$ has relative error $o(1)$ since $K=O(x)$ and $m=O(x)$. For two sufficiently separated translates the joint probability of their two events $E$ is $(1+o(1))p^2$. Their prescribed sets are disjoint and the combined forest still has the Haar property, so only the same design errors enter.

Conditional on $E$ alone the orbit law is unchanged. The balanced exits have independent tilted Haar laws, and the three $q_i$ remain independent Haar. The six unrestricted high-count estimates retain their ordinary sign laws given the field and indices. The remaining trials, after forgetting their positions, use independent uniform indices outside the prescribed coordinates at density at least $t/2$ for large $r$, since $K=O(x)$.

## 3. A set of partial records stable under all completions

Estimate links outside the boundary and outside the three held links by twice the coordinate sign means clipped to $[-1,1]$, with zero for empty counts. Hats denote these estimates. Let $D$ be the maximum of the following finite list of errors.

* The distance of $u_0$ to its nearer real sign and the six estimation errors on $u_1,u_2,u_3,v_0,v_1,v_2$.
* The face chords $|1-U_f|$ for all faces touching any $q_i$, including the three used to compare $q_i$ with $u_i v_i\bar u_{i+1}$.

For absolute $c,C>0$,
$$
                      \mathbb E[e^{cND^2}\mid E]\le b^C .         \tag{4}
$$
For $u_0$ use [the balanced Haar tail (4)](WILSON_BALANCED_PATCH.md#2-a-balanced-record-on-the-boundary-of-a-square), or its proof for any chord up to $\sqrt 2$. For the six estimates use the bounded independent sign estimate with $N$ visits. For a face use [the face Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at $u=1/4$, giving $\mathbb E\exp(b|1-U_f|^2/8)\le2^{3/4}$ since the orbit law is unchanged. Summing the moments of the separate errors bounds the moment of their maximum.

Form the partial-record estimates
$$
 Z_0=\widehat v_0\overline{\widehat u_1},\qquad
 Z_i=\widehat u_i\widehat v_i\overline{\widehat u_{i+1}}
                                                      \quad(i=1,2).
$$
For $s=\operatorname{sgn}\operatorname{Re} u_0$ the three errors from $s q_0,q_1,q_2$ respectively are at most $C_0D$ by the plaquettes and multiplication of bounded factors. Require $Z_0$ within $(1+C_0)\rho$ of either real sign and $Z_1,Z_2$ within that distance of $+1$. Call this partial-record condition $B$. Then
$$
                        \Pr(B\mid E)\ge c'\rho^9.                  \tag{5}
$$
Indeed the three true links are within $\rho$ of $+1$ with probability at least $c''\rho^9$ by their product Haar law. The chance $D>\rho$ is at most $b^C e^{-c l^4}$ by (4). Subtraction suffices. In particular on $B$ we have the deterministic bound
$$
       |q_0-\sigma_0|+|q_1-1|+|q_2-1|\le C(D+\rho),
             \qquad \sigma_0=\operatorname{sgn}\operatorname{Re} q_0.
                                                                    \tag{6}
$$

### Reading the long boundary

Use the [line comparisons](WILSON_BALANCED_PATCH.md#5-a-stronger-elementary-proof-on-the-bare-lattice) on a fixed spanning tree of the exits rooted at $q_0$. At each site join perpendicular exits by the opposite two links of their square, connecting opposite exits through a perpendicular one. At consecutive sites join their positive third-direction exits via the internal and translated links. All off-boundary links used in these comparisons are outside the three held links. In particular a perpendicular comparison involving $q_0$ uses a transverse step at $w_1$ and a translated copy of $q_0$. If the other exit is $u_0$ these steps use $u_1,v_0$. No comparison needs $q_1$ or $q_2$.

Write $F$ for failure of any of these requirements.

* $D\le\delta$, and each ordinary balanced exit is within $\delta$ of a real sign.
* Every comparison face has chord at most $\delta$, and every estimate used in a comparison has error at most $\delta$.

The union bound over $O(m)$ tests, (4), the ordinary balanced tail, the same face estimate, and [the sign estimate](WILSON_DENSE_PROBE_TAILS.md#2-a-joint-exponential-moment) at density at least $t/2$ give
$$
               \Pr(F\mid E)\le b^C e^{-c\min(t,N,b)\delta^2}
                               \le e^{-c' l^{10}} .                \tag{7}
$$
Decrease $c'$ if needed. This event does not require $q_0$ close to a sign until we impose $B$. On $B\cap F^c$, (6) gives that last estimate, and all relative signs in the tree are correct since the total chord error in each comparison tends to zero. Let $\widehat\sigma_e$ be the signs read from the tree with the root assigned $+1$. For the exit orientations put
$$
               f=\frac1m\sum_{e\in\partial Q}\widehat\sigma_e
                                     \operatorname{Re}Y_e.
$$
Then $|f|\le1$ and $|f-\sigma_0|=O(\delta)$ on $B\cap F^c$. The likelihood of the **whole partial record** on $E$ is unchanged by the central gauge flip of $Q$. This reverses $q_0,f$ and fixes $q_1,q_2$.

### Keeping the estimates after the last answers

By (4), (5), (7) and Markov's inequality, there is a set of partial records of conditional probability at least $c\rho^9$ given $E$, all satisfying $B$ and
$$
   \mathbb E[e^{cND^2}\mid L^-]\le b^{C'},\qquad
   \Pr(F\mid L^-)\le e^{-c'' l^{10}} .                              \tag{8}
$$
Choose $C'$ large and $0<c''<c'$. Fix any such partial record. Write $W$ for the likelihood of any string of the last $6h$ signs, divided by $2^{-6h}$. We also allow nonnegative real counts with the same totals in each coordinate for interpolation. Since $|\log(1\pm u/2)|\le |u|$ for $|u|\le1$, (6) gives
$$
          |\log W|\le Ch(D+\rho).
$$
By (8), $D\le\rho$ with conditional probability at least $1/2$ eventually. Thus $\mathbb E[W\mid L^-]\ge \tfrac12 e^{-Ch\rho}$ after changing $C$. Completing a square gives
$$
 \frac{\mathbb E[W^2\mid L^-]}{\mathbb E[W\mid L^-]^2}
       \le b^{C'}\,4\exp(C h\rho+C h^2/N)\le e^{C_1 l^6},         \tag{9}
$$
since $h\rho=O(l^5)$ and $h^2/N=O(l^6)$. By Cauchy–Schwarz, after every such tilt $F$ has probability $o(1)$, uniformly. This is why the extra precision on the nearby links is affordable. It replaces a worst-case likelihood factor exponential in $h$ by a cost whose logarithm is $O(l^6)$.

## 4. Centering the sign and reading a small displacement

Use the two unit imaginary quaternions $\mathbf i,\mathbf j$. For a vector $v$ of length one in their plane prescribe plus counts $h(1+v_k)/2$ on the two imaginary coordinates of $q_0$, for $k=1,2$. On $q_1,q_2$ use the same recipe with vectors $\mathbf i,\mathbf j$ respectively, rounding the latter two links' counts now. Keep these two strings fixed.

By the central flip the tilted expectation of $f$ is an odd continuous function of $v$ before rounding the first link's counts. Along a semicircle it is zero somewhere. Pick such a $v$ and round its counts to the nearest integers. For any fixed ordering at each coordinate, the extra likelihood multiplier after removing constants is
$$
        \prod_{k=1}^2
       \left(\frac{1+(q_0)_k/2}{1-(q_0)_k/2}\right)^{\Delta_k},
                    \qquad |\Delta_k|\le 1/2 .
$$
It is bounded above and below by absolute positive constants and is $1+O(\delta)$ on $F^c$ by (6). Equation (9) applies also before rounding. Thus after rounding we have a genuine completed record with
$$
       \mathbb E[f\mid L_j]=o(1),\qquad
       \Pr(F\mid L_j)=o(1),\qquad
       \mathbb E[f^2\mid L_j]=1-o(1).                             \tag{10}
$$
The use of imaginary coordinates matters. The multiplier is close to one near **both** signs. At fixed $r,j$ the records are finite, so we can designate one such string separately for each successful partial record.

### Conditional law of one held link

Fix the completed record and one of the three links. Write $U=q_i$ for this link and $v_i^*$ for its chosen unit vector, in order $v,\mathbf i,\mathbf j$. Let $S_i$ be the sum of the six three-link paths with the same endpoints and orientation as $U$, one around each incident square. These paths are often called staples. Write $S=S_i$, $n_*=S/|S|$ when $S\ne0$. On $F^c$ all six paths are within $\delta$ of $U$, giving
$$
                 |S|\ge5,\qquad
                 |n_*-s_i|=O(\delta),\qquad
                 (s_0,s_1,s_2)=(\sigma_0,1,1).
$$
For the next conditional estimate use only that $|S|\ge5$ and $n_*$ is within $C\delta$ of **some** real sign. These conditions are measurable off $U$ and hold with probability $1-o(1)$ by (10). We do not condition the link on $F^c$.

Given the remaining true links and this record the density of $U$ relative to Haar is proportional to
$$
       \exp(b S\cdot U+\psi(U)),\qquad
       \psi(z)=\sum_{k=1}^2
      \left[p_k\log(1+z_k/2)+(h-p_k)\log(1-z_k/2)\right],
$$
where $p_k$ are the rounded counts for this link. Indeed the six incident Wilson terms are the real parts of $U$ times the conjugate paths. There are no other observations on this link. On the coordinate cube the Hessian of $\psi$ lies between $-hI$ and zero. The gradient $g$ at $n_*$ has only two possible nonzero coordinates,
$$
     g_k=\frac{2(2p_k-h)-h(n_*)_k}{4-(n_*)_k^2},
               \qquad g=(h/2)v_i^*+O(h\delta+1).                  \tag{11}
$$
Put $A=bS+g$, $z_*=A/|A|$. The tangent upper bound and the quadratic lower bound for $\psi$ sandwich the density, after the same constant is removed from both sides, between
$$
        e^{-|A||U-z_*|^2/2-h|U-n_*|^2/2}
                  \quad\text{and}\quad e^{-|A||U-z_*|^2/2}.
$$
Here $|A|\asymp b$ and $|z_*-n_*|=O(h/b)$. On a cap of radius $b^{-1/2}$ about $z_*$ the extra exponent is $O(h/b+h^3/b^2)=o(1)$. This proves a normalizer lower bound $c b^{-3/2}$ in these units. Hence
$$
       \Pr\{|U-z_*|>l/\sqrt b\mid L_j,\ \text{other links}\}
                          \le C b^{3/2}e^{-c l^2}=o(1).            \tag{12}
$$
The error $l/\sqrt b$ is $o(h/b)$. All estimates are uniform in the allowed staples and counts. Integrate (12) and take a union over the three links. No independence among the three estimates is needed.

### Two invariant scalars

Use the pure imaginary quaternion
$$
                   D_i=\frac{2b}{h}\operatorname{Im}(q_i\bar S_i).
$$
With probability $1-o(1)$ in the completed posterior,
$$
                  D_0=\sigma_0 v+o(1),\quad
                  D_1=\mathbf i+o(1),\quad D_2=\mathbf j+o(1).
                                                                    \tag{13}
$$
Indeed replacing $U$ by $z_*$ costs $O(b l/(h\sqrt b))=o(1)$ after scaling. The Wilson term drops out of the imaginary part because $S\bar S$ is real. Consequently the scaled imaginary part at $z_*$ is
$$
       \frac{b|S|}{|A|}
          \operatorname{Im}\big((2g/h)\bar n_*\big)
                  =s_i v_i^*+o(1)
$$
by (11), $|A|/(b|S|)=1+O(h/b)$ and the sign approximations on $F^c$.

The scalar pair
$$
    T_1=D_0\cdot\operatorname{Ad}_{q_0}D_1,\qquad
    T_2=D_0\cdot\operatorname{Ad}_{q_0q_1}D_2,\qquad
           \operatorname{Ad}_u D=uD\bar u                         \tag{14}
$$
is gauge invariant. Both $q_i$ and every path in $S_i$ transform with the same frames at their ends. Hence $D_i$ is conjugated at its starting vertex. Transport in (14) brings both arguments to the same vertex, and the dot product is preserved. These scalars are functions of closed walks in a fixed neighborhood, using $\operatorname{Im}X=(X-\bar X)/2$ and $x\cdot y=\operatorname{Re}(x\bar y)$. The factors $2b/h$ amplify the small displacement. We do not assert a uniform bound for $T_1,T_2$.

On $F^c$ the two transports in (14) are within $O(\delta)$ of the identity as orthogonal transformations, even if $\sigma_0=-1$. By (13),
$$
                    v_1 T_1+v_2 T_2=\sigma_0+o(1)
$$
with probability $1-o(1)$, since $v_1^2+v_2^2=1$. Clip this combination to $[-1,1]$ to obtain $G$. The direction $v$ depends only on the partial record. Thus $G$ is measurable given $(O,L_j)$ and $\mathbb E[(f-G)^2\mid L_j]=o(1)$. By (10) and least squares projection,
$$
       \operatorname{Var}(\mathbb E[f\mid O,L_j]\mid L_j)
                         \ge1-o(1).                               \tag{15}
$$
The unit vector with entries $\widehat\sigma_e/\sqrt m$ on the real coordinates of the exits and zero elsewhere has linear reading $\sqrt m f$. This yields $\|\Sigma_j^{\rm inv}\|_{\rm op}\ge(1-o(1))m$ on the designated records. Neither the unaveraged link directions nor the choice of gauge frame need be physical observables.

## 5. Cost over translated segments and trial counts

Given the partial record each designated completion has probability at least $4^{-6h}$. By (3), (5) and (8) the success probability on any one segment is at least
$$
                         c p\,\rho^9 4^{-6h}=r^{-\alpha-o(1)} .
$$
The notation on the right denotes a lower bound up to a subpower factor. Take $R=r^{4-o(1)}$ translates with disjoint enlarged neighborhoods, for example by spacing boxes of side $4L+40$. A pair of successful records implies both partial design events $E$. The joint probability is therefore at most $(1+o(1))p^2$. This avoids any assumption that the choices of final signs for different translates are independent. The first two inclusion-exclusion terms give
$$
 \Pr(\text{some success})\ \ge\
    R c p\,\rho^9 4^{-6h}-\binom{R}{2}(1+o(1))p^2
                        \ge r^{4-\alpha-o(1)} .
$$
Indeed $4-\alpha<0$, $h=o(x)$ and $|\log\rho|=o(x)$. Since $4-\alpha>-a$, this exceeds $r^{-a}$ eventually. This strict pair of inequalities is the reason for requiring $a>0$. Combining with (15) proves (1) by taking $\eta$ arbitrarily small.

After multiplying (1) by $1/d$, the harmonic sum on the indicated interval contributes
$$
       \log\!\left(\frac{b/\log b}{(\log b)^{12}}\right)+o(1)
         =\log b-13\log\log b+o(1)
         =(1-o(1))\log\log r .
$$
This proves (2). The choice of a separate direction at each $j$ and at each record is permitted by the test being disproved. The argument does not produce one observable with a large integrated variance loss.

### Deleting nearby covariance entries

Consider also [the cutoff by distance](WILSON_NOISY_BANDS.md#6-the-distant-part-and-the-missing-inequality). Set all blocks at distance at most $R$ to zero in the orbit covariance, and write $C_\theta^{>R}$ for the sum of the resulting operator norms with the same averaging convention. For $0\le\kappa<1$ and $R\le(\log r)^\kappa$,
$$
        \liminf_{r\to\infty}
        \frac{C_{r^{-a}}^{>R}[J,M)}{\log r\,\log\log r}
                          \ge (1-\kappa)(4+a).                     \tag{16}
$$
Indeed on the support of the unit vector after (15), each row loses only $O(1+R)$ entries. There are a bounded number of exit coordinates per segment site, with link starts displaced at most one tick from that site, and each entry has magnitude at most one. Thus the loss on this vector is $O(1+R)$ regardless of positivity after truncation. Restrict the time range to $l^{12}\le t\le\min(b/l,x^{1-\kappa}/l)$. Then $m/(1+R)\to\infty$ uniformly, and the harmonic multiplier divided by $\log\log r$ tends to $1-\kappa$. This proves (16). The invariant readings can remain confined to the left end even when two exits in the large covariance entry are widely separated.

## 6. Scope and checks

This is a local mechanism for large conditional eigenvalues. Although the decoding needs only two invariant scalars, the segment, direction and decoding coefficients can depend on the record. A fixed invariant observable in the unobserved law need not lose much variance this way. In particular no lower bound has been shown on [prediction by a distant band](WILSON_REMOTE_PROBES.md). The [variance estimate along one sequence of probes](WILSON_PROBE_PATHS.md) can exclude these large empty stretches in the design. [Shorter segments](WILSON_TYPICAL_ORBIT.md) still defeat the orbit path test. A mass gap does not follow from eliminating this obstruction.

The [finite checks](scripts/check_wilson_staple_sign.py) and [record](data/wilson_staple_sign.json) test the tree and its disjointness from the held links on six segments, including all 1,538 exits at length 256. They check exact multinomial allocations, 3,510 score and curvature cases, and 32 triples of linearized centers. In each of 48 noncommuting rational quaternion examples both transported readings are unchanged under independent changes of vertex frames. Omitting transport changes each of the 48 values of each reading. The scale checks use ideal counts before integer rounding at large test parameters.

The [Lean file](UnifiedTheory/Audit/WilsonStapleSign.lean) and [axiom audit](scripts/CheckWilsonStapleSign.lean) check 19 deductions including the weighted failure bound, score, curvature, radial cancellation, sign reading and exponent interval. The joint field argument, concentration and limits are mathematical proofs for review. Neither the finite tests nor these Lean deductions certify the complete theorem.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_staple_sign.py | diff -u data/wilson_staple_sign.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_staple_sign.py --lean
~~~
