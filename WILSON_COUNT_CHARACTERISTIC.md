# A Gaussian mixture for separated Wilson threshold counts

[Separated insertions](WILSON_THRESHOLD_INSERTION.md) · [Fair bits](WILSON_EXPONENTIAL_TESTS.md) · [Signed counts](WILSON_BALANCED_COUNTS.md) · [Count bands](WILSON_COUNT_BANDS.md) · [Finite checks](scripts/wilson_count_characteristic.py) · [Record](data/wilson_count_characteristic.json)

On the scheduled reference cubes, the joint integer law of two large separated counts approaches a mixture of independent, rounded normal laws. The two random variances can remain dependent. They are computed from squares of small block counts in the original Wilson law. The result excludes every bounded odd test of either signed or unsigned counts at bounded physical energy. This uses a one-insertion estimate and avoids a source on two plaquettes at a growing separation.

## 1. Statement and assumptions

Use the ordinary four-dimensional periodic $SU(2)$ Wilson cube and **all** the prescribed construction inputs of [Separated insertions §§1–4](WILSON_THRESHOLD_INSERTION.md#1-result-and-inputs), with the period index fixed before refinement. In particular $b\asymp\log n$, and we use the uniform bounds on the chessboard roots from that note, including placement and the calendar of allowed cell sizes. These are additional hypotheses beyond the direct Wilson mean estimate. Write $n^{o(1)}$ for an upper cost bounded by $C_\epsilon n^\epsilon$ for each $\epsilon>0$.

Let $A,A'$ each consist of $m$ distinct faces, $n^\gamma\le m\le6n^4$ with any fixed $\gamma>0$. Assume the two sets of lower corners are at periodic sup distance at least $4m^{1/5}$. Put
$$
 B_f=\mathbf1_{\{b(1-\frac12\operatorname{Tr} U_f)\le t_f\}},\qquad
 N=\sum_{f\in A}\epsilon_f B_f,\qquad
 x_f=\epsilon_f(B_f-\mathbb E B_f),\qquad
 Y=\frac{N-\mu}{\sqrt m},\quad \mu=\mathbb E N .
$$
Use the same conventions with primes on $A'$. All signs are arbitrary in $\{-1,1\}$ and all thresholds may vary in a fixed compact subinterval of $(0,\infty)$. The means are in the ordinary Wilson law.

Partition each set into blocks of diameter at most $C m^{1/50}$ using the shifted grid specified below. Define
$$
             Y_j=\frac1{\sqrt m}\sum_{f\in A_j}x_f,\qquad
             Q=\sum_j Y_j^2
$$
and similarly $Q'$. Sample $(Q,Q')$ in the original joint Wilson law and independently sample two independent standard real normals $G,G'$. Let $[\,\cdot\,]$ denote nearest integer with any deterministic tie rule. For some $\kappa>0$,
$$
 \boxed{\displaystyle
 \left\|\mathcal L(N,N')-
       \mathcal L\left([\mu+\sqrt{mQ}\,G],
                       [\mu'+\sqrt{mQ'}\,G']\right)\right\|_{\rm TV}
                           \le C n^{-\kappa}.}                    \tag{1}
$$
Use total variation tested against functions bounded by one. The constants and powers can depend on $\gamma$, the threshold interval, the physical side and the prescribed estimates. This is a comparison of two joint laws. It does not identify a conditional Wilson law at a fixed observed value of $Q$.

In particular, for $K$ any nearest integer to $2\mu$, every integer test $f$ with $|f|\le1$ and
$$
                             f(K-j)=-f(j)                            \tag{2}
$$
satisfies $|\mathbb E[f(N)g(N')]| \le C n^{-\kappa}$ for **every** $|g|\le1$, with a possibly smaller power. This includes the centered sign about $K/2$, with value zero at equality. For a count on a time slab leaving a fixed positive fraction of the period free between reflected copies, the centered test has vanishing absolute weight at every bounded physical energy, including zero and negative transitions. General bounded tests reduce to functions of the block variances, as shown in §6.

## 2. Local estimates in a product of phases

We use three features of the [separated insertion argument](WILSON_THRESHOLD_INSERTION.md#4-uniform-choices-of-levels-and-placements). All are at the prescribed finite levels.

* For a scale $J$ between a fixed positive power of $n$ and $n$, one can choose a cell side $L=D_N/D_i$ with $J n^{-o(1)}\le L\le J/16$. Here $N$ in $D_N$ denotes the refinement level. Choose the first allowed index past the fixed reference with that upper bound. Successive ratios are $n^{o(1)}$, at least three, and the number of cells in each axis is even. Smaller polynomially separated scales can be chosen in this way with the smaller side dividing the larger.
* Write $d_L=D_N/D_{i+5}\le L/243$. The chessboard root on the $L$-tiling of a single $x_f$ with lower corner at least $3d_L$ from every wall is at most $n^{o(1)}L^{-25/8}$. Indeed $d_L\ge L n^{-o(1)}$, so the [one-site estimate (6) and placement](WILSON_THRESHOLD_INSERTION.md#4-uniform-choices-of-levels-and-placements) apply. The smoothed insertion has the same disseminated expectation as the original bit by the conditional resampling identity there. The copies have disjoint enlarged stencils since the anchor is interior. This estimate also holds on translated tilings and after pulling a copy back by the cell reflections. The transformed anchor may be a different corner of its face, within one tick of the new lower corner.
* Uniformly over the source faces,
$$
                    \sup_f\sum_h|\mathbb E x_f x_h|\le n^{o(1)}    \tag{3}
$$
by [the two-site tail (2)](WILSON_THRESHOLD_INSERTION.md#1-result-and-inputs). In particular $\mathbb E Y^2+\mathbb E Q\le n^{o(1)}$. The latter estimate follows by restricting the double sum to pairs within blocks.

### Closed cells

For a function on a closed cell let its root be the absolute expectation of its reflected product over the tiling, raised to the reciprocal number of cells. Each single-axis reflection includes complex conjugation. The chessboard inequality bounds the absolute expectation of one function per cell by the product of the respective roots. This remains valid for functions using links on site walls.

Here are details of this last point. For either of two opposite site walls used to bisect the tiling, no elementary face crosses a wall with vertices strictly on both sides. Freeze the links lying on the two walls. The interiors on the two sides have independent reflected conditional laws, and the wall factors are common. Thus ordinary Cauchy–Schwarz bounds the squared modulus of the expectation of a product on the two closed halves by the product of the two reflected expectations. Factors on their shared walls can be included in either or both half functions.

Pull each cell function back to a common cell according to the parity of its coordinates, with conjugation for odd total parity. For a finite list of such functions divide each by its root plus a positive number $\varepsilon$. Among all assignments of the normalized functions, choose one maximizing the absolute product expectation. If this maximum is positive, reflecting either half in a bisecting pair of walls gives another maximizing assignment by the preceding inequality. On the pulled-back labels this just copies in reverse order. In one direction take a run of identical consecutive **whole slices of labels**, starting with length one if necessary. Reflect the half ending at the end of the run to double that run, or to fill the direction when the run already contains a half. Repeat in every direction, preserving earlier uniformity. The resulting constant assignment has expectation of modulus at most one. Undo normalization and let $\varepsilon\downarrow0$. The zero-maximum case is immediate. Expanding a disseminated sum and applying this product inequality shows that the root is subadditive. It is also bounded by the supremum norm.

Every elementary face lies in at least one closed cell of any such integer site tiling. Assign each phase occurrence to exactly one containing cell. After dissemination and subdivision by a divisor, each occurrence can again be assigned to one closed subcell of its own parent. In particular no volume factor for phases touching a seam is needed.

### Two scales around two marks

Fix $f$ and a second face $h$ at distance $j$ between their bases, where $j\ge n^\eta$ for a fixed $\eta>0$. Write $\tau=25/8$. Let $P$ be a product of unit phases, one per remaining used face at most, supported on faces at base distance at least $j$ from $f$. In the estimates below phases near $h$ are of the form $\exp(i\lambda_g x_g/\sqrt m)$ with $|\lambda_g|\le D$ and $D\ge1$. We will use $j\le m^{1/5}$ so the separated second count cannot enter the neighborhood of $h$. Then
$$
 \begin{aligned}
 |\mathbb E[x_f P]| &\le n^{o(1)}j^{-\tau},\\
 |\mathbb E[x_fx_h P]| &\le n^{o(1)}j^{-\tau}
                  \left(j^{-\tau/3}+D j^{4/3}/\sqrt m\right).     \tag{4}
 \end{aligned}
$$
The first estimate permits extra factors of modulus at most one on faces at least $j$ away as well.

For the first estimate take a coarse tiling of side $L\asymp j$ up to the stated $n^{o(1)}$ losses, with $L\le j/16$. Keep $f$ in its interior at the margin needed above. No other factors occur in that cell. The remaining cell roots are at most one. For the second estimate choose also a fine side $l$ at scale $j^{1/3}$, dividing $L$. Choose the common translation with $f,h$ at margins $6d_L$ on the coarse grid, and $h$ at margin $6d_l$ on the fine grid. Indeed a uniform translation fails one of the twelve coordinate constraints with probability at most $(12d_L+1)/L$ or $(12d_l+1)/l$ per constraint, whose sum is less than one for large $n$.

Apply the coarse chessboard inequality. In the root of the coarse cell containing $h$, disseminate that cell with all its factors, and use the fine chessboard inequality on the resulting product. There is one distinguished fine cell per coarse copy, containing its reflected $h$, with the required interior margin. In that fine cell dropping the other phases changes the function by at most $C D l^4/\sqrt m$ in supremum norm since it holds at most $C l^4$ face occurrences. Its root is at most $n^{o(1)}l^{-\tau}+CD l^4/\sqrt m$ by subadditivity. Every other fine cell costs at most one. Taking the coarse root cancels exactly the number of distinguished copies. Multiplying by the root for $f$ proves (4).

When all other phases avoid both bases to distance at least $j/4$, the single coarse tiling with the two isolated cells gives the stronger bound $n^{o(1)}j^{-2\tau}$ for the pair. All these estimates concern ordinary products of phases with the specified support. They do not require factorization of a general bounded exterior observation.

## 3. Differentiating the characteristic function

Take integer parts in
$$
              q=m^{1/500},\qquad a=m^{1/50},\qquad R=m^{1/5}.
$$
Use cyclic intervals of lengths in $[a,2a]$ on each axis, with translated origins, to partition the bases into blocks. Choose a translation with at most $C m q^5/a$ ordered pairs in $A$ at distance at most $q$ lying in different blocks. Indeed there are at most $C m q^4$ candidate pairs, and each is split with probability at most $Cq/a$ for uniform translations. Use the same rule separately for $A'$. Each block has at most $Ca^4$ faces. The proof works for any partition with these bounds and block diameters at most $Ca$.

Fix real coefficients $|\lambda_f|\le D$, $D\ge1$, on $A$. Write $P(I)=\exp(i\sum_{f\in I}\lambda_f x_f/\sqrt m)$, and $T$ for an arbitrary product of such phases on $A'$, with unrestricted coefficients there. For $j(f,h)$ the distance of the bases, we first show
$$
 \frac i{\sqrt m}\sum_{f\in A}\mathbb E[x_f P(A)T]
   =-\frac1m\sum_{j(f,h)\le q}\lambda_h
                \mathbb E[x_fx_h P(A)T]
     +O\left(D^2 n^{o(1)}m^{-1/3000}\right).                      \tag{5}
$$
In the pair sum both indices run over $A$, including the diagonal. For each $f$ remove first all factors with $j(f,h)\le q$. Expanding the difference as $P(A)(1-\exp(-i\sum_{j(f,h)\le q}\lambda_h x_h/\sqrt m))$ gives the displayed main term. The total second-order error is at most $C D^2 q^8/\sqrt m$.

Now delete the remaining factors out to distance $R$ one at a time in increasing distance order, breaking ties arbitrarily. The last expectation after all deletions costs at most $n^{o(1)}\sqrt m R^{-\tau}$ in the normalized sum by (4). For a deletion of $h$ at distance $j$, the difference contains
$$
                   e^{i\lambda_h x_h/\sqrt m}-1
                      = i\lambda_h x_h/\sqrt m+O(D^2/m).
$$
All surviving phases have distance at least $j$ from $f$. The remainder divided by its bound is just an extra bounded factor on $h$, so the first line of (4) applies. For the linear term use the second line of (4). On a dyadic shell $J\le j<2J$ there are at most $C J^4$ choices per $f$. Thus the normalized contribution of that shell is at most
$$
 \begin{aligned}
 C D^2 n^{o(1)}
       \left[J^{4-\tau-\tau/3}
            +\frac{J^{4-\tau+4/3}+J^{4-\tau}}{\sqrt m}\right]
 \le C' D^2 n^{o(1)}\left[J^{-1/6}+\frac{J^{53/24}}{\sqrt m}\right].
 \end{aligned}
$$
Summing the two geometric series costs $O(D^2 n^{o(1)}(q^{-1/6}+R^{53/24}/\sqrt m))$. The powers of $m$ here are $-1/3000$ and $-7/120$. Also $\sqrt m R^{-\tau}=O(m^{-1/8})$. All the scales in (4), including the fine sides, exceed fixed positive powers of $n$ by the lower bound on $m$. This proves (5).

We also need
$$
 \left|\frac1m\sum_{j(f,h)\le q}\mathbb E[x_fx_h P(A)T]
              -\mathbb E[Q P(A)T]\right|
   \le C n^{o(1)}\left(q^5/a+q^{-9/4}+D a^8/\sqrt m\right).       \tag{6}
$$
The crossing pairs cost $C q^5/a$ by construction. For the other discrepancy, consider pairs in a common block with $q<j\le Ca$. Delete all phases within distance $j/4$ of either base at cost $C D a^4/\sqrt m$ per pair. None is in the other count. The isolated pair estimate following (4) bounds what remains by $n^{o(1)}j^{-2\tau}$. There are at most $C m a^4$ pairs in blocks. Summing the decay over shells gives $C n^{o(1)}q^{4-2\tau}$ after division by $m$, proving (6).


## 4. From local pairs to a random variance

For real $t,u$ and $s,v\ge0$ put
$$
 \Phi(t,s,u,v)=\mathbb E H,\qquad
 H=e^{itY-sQ+iuY'-vQ'} .
$$
A quadratic weight on a whole block need not fit inside a chessboard cell. To keep the one-face factorization, use independent standard normals $g_j,g'_j$ for the blocks, independent of Wilson links. In (5) choose
$$
               \lambda_f=t+\sqrt{2s}\,g_{j(f)}
$$
where $j(f)$ now denotes the block of $f$, and use the corresponding $u,v$ coefficients on $A'$. The Gaussian average of $P(A)T$ at fixed links is exactly $H$. Its average with the extra factor $\lambda_h$ is $(t+2isY_{j(h)})H$ by differentiation of the normal characteristic function. If $D=1+\max_{f\in A}|\lambda_f|$, then $\mathbb E_g D^2\le C(1+t^2+s)\log(2m)$ by the union bound for normal tails.

Average (5) over these independent variables. The $2isY_{j(h)}$ contribution is at most $C s q^4 a^4/\sqrt m$ in modulus since $|Y_{j(h)}|\le Ca^4/\sqrt m$. Use (6), averaged in the same way, on the term with coefficient $t$. This gives
$$
 \left|\partial_t\Phi-t\,\partial_s\Phi\right|
      \le (1+t^2+s)\,n^{o(1)}m^{-1/3000}.                         \tag{7}
$$
Indeed the main term on the right of (5) becomes $-t\mathbb E[Q H]$ up to the stated errors, and every power in (6) beats $m^{-1/3000}$. The factor $|t|\mathbb E_g D$ there is at most $C(1+t^2+s)\log(2m)$. The estimate is uniform in $u,v$. Exchanging the roles gives the corresponding inequality for $\partial_u\Phi-u\partial_v\Phi$.

Integrate the first inequality along $(z,(t^2-z^2)/2)$ from $z=0$ to $z=t$, and the second along the analogous path in $u$. All variance arguments are nonnegative. For some $\kappa_0>0$,
$$
 \left|\mathbb E e^{itY+iuY'}-
           \mathbb E e^{-t^2Q/2-u^2 Q'/2}\right|
          \le C(1+|t|+|u|)^3 n^{-\kappa_0}.                      \tag{8}
$$
For instance one can take $\kappa_0=\gamma/6000$ after absorbing the subpower costs. Only the facts that $Q,Q'$ are sums of block squares and that each block is small were used for (7). No independence of block variances is assumed.

## 5. Returning to the exact integers

For $|t|,|u|\le\pi\sqrt m$,
$$
           |\mathbb E e^{itY+iuY'}|
                  \le e^{-c(t^2+u^2)}+C e^{-cm}.                  \tag{9}
$$
Use [the availability estimate (5)](WILSON_EXPONENTIAL_TESTS.md#2-many-exceptions-are-exponentially-unlikely) and the two-outcome conditional mixtures on compatible lists of at least $cm$ target edges from each count. The lists can be packed greedily and are mutually separated. With probability at least $1-Ce^{-cm}$ there are at least $c'm$ fair bits in each, by applying the estimate separately and thinning independently. After all other outcomes are fixed, the characteristic function has modulus bounded by
$|\cos(t/(2\sqrt m))|^{c'm}|\cos(u/(2\sqrt m))|^{c'm}$. This proves (9) by the quadratic cosine bound in that interval. The estimate allows both signs.

Taking $t=\sqrt{\log n}$ and $u=0$ in (8)–(9) yields $\mathbb E e^{-Q(\log n)/2}\le C n^{-c_1}$ for some $c_1>0$. Hence for some fixed $v_0,c_2>0$,
$$
                         \Pr(\min(Q,Q')<v_0)\le C n^{-c_2}.       \tag{10}
$$
Use the same argument for $Q'$ and choose $v_0<2c_1$. In the comparison law and in (8) replace both variances by their maximum with $v_0$. This costs at most $C n^{-c_2}$ in variation or in a characteristic function.

For a fixed variance $w\ge v_0$ write $Z_w=[\mu+\sqrt{mw}\,G]$. The characteristic function of $(Z_w-\mu)/\sqrt m$ equals
$$
  \sum_{k\in\mathbb Z}
     e^{2\pi i k\mu}
     \operatorname{sinc}\!\left(t/(2\sqrt m)+\pi k\right)
                  e^{-w(t+2\pi k\sqrt m)^2/2},                    \tag{11}
$$
with $\operatorname{sinc}(x)=\sin(x)/x$ and value one at zero. To verify this, the integer probabilities are samples of the Gaussian density convolved with $\mathbf1_{[-1/2,1/2]}$. Periodize this smooth rapidly decreasing function times $e^{itx/\sqrt m}$ with period one, evaluate its absolutely convergent Fourier series at zero, and remove the centering phase. For $|t|\le\pi\sqrt m$ the terms with $k\ne0$ total at most $C e^{-c m}$. Thus (11) is bounded by $e^{-v_0t^2/2}+C e^{-cm}$ and differs from $e^{-wt^2/2}$ by at most $C t^2/m+C e^{-cm}$.

Apply (11) to the two independent normal draws at the floored variances. On $|t|,|u|\le \sqrt{C_0\log n}$ the difference between this joint characteristic function and the Wilson one is bounded by (8), the cost in (10) and $O((\log n)/m+e^{-cm})$. On the rest of the square $[-\pi\sqrt m,\pi\sqrt m]^2$ use (9) and the just-proved Gaussian tail bound. Taking $C_0$ sufficiently large, the integral of the absolute difference over the square is $O(n^{-c_3})$ for some $c_3>0$. Integer Fourier inversion with frequencies $t/\sqrt m,u/\sqrt m$ therefore bounds **each point mass** difference by $C n^{-c_3}/m$.

Restrict the two normalized centered coordinates to absolute value at most $n^{c_3/8}$. There are at most $C m n^{c_3/4}$ integer pairs in that window. Outside it the total mass is at most $n^{-c_3/4+o(1)}$ for both laws by (3), Chebyshev's inequality and the bounded rounding error. Summing and then removing the variance floors by (10) proves (1).

## 6. What can remain in a reflected pairing

For a bounded test $f$ define
$$
                M_f(w)=\mathbb E_G f([\mu+\sqrt{mw}\,G]).
$$
Define $M'_g$ using $\mu'$ for the second count. For $|f|,|g|\le1$ the joint and marginal comparisons in (1) imply
$$
 \left|\operatorname{Cov}(f(N),g(N'))-
       \operatorname{Cov}(M_f(Q),M'_g(Q'))\right|\le C n^{-\kappa}. \tag{12}
$$
Here one can take conjugation in the first slot throughout. Each of these functions of the variance is uniformly Lipschitz in $\log w$ for $w>0$. Indeed the $L^1$ norm of the derivative of the normal density with respect to $\log w$ is $\tfrac12\mathbb E|G^2-1|$, and rounding can only decrease variation.

If $f$ satisfies (2), the expectation at any $w\ge v_0$ changes sign under reflection of the rounded variable about $K/2$. Reflection commutes with rounding except at half-integers, a null event for that normal. The unrounded reflected law has mean $K-\mu$ instead of $\mu$, at distance at most $1/2$. The variation cost is at most $C/\sqrt{mw}$ by integrating the derivative of the normal density. Hence $|M_f(w)|\le C/\sqrt m$ on this range. Combining (10) with (1) proves the assertion after (2), including the same small bound for the ordinary mean of the odd test. A one-sided threshold test splitting exactly at the reflection center is covered after centering, with any ambiguity of a single central integer costing $O(m^{-1/2})+O(n^{-\kappa})$ by (1) and (10).

For the spectral consequence let the support of $N$ lie in a slab of width $r$ with $n-2r\ge c n$. Take the reflected copy $N'$ at free gap $j=\lfloor(n-2r)/2\rfloor$. Their lower corners have separation at least $j-1$, which exceeds $4m^{1/5}$ eventually. The copied signs and thresholds are allowed in (1). For $F=f(N)-\mathbb E f(N)$ the [positive reflected pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) equals $\int e^{-jE}d\nu_F(E)$. For each fixed $M\ge0$ the integrand is at least $e^{-M}$ on $E\le M/n$. Consequently for (2),
$$
                         \nu_F(E\le M/n)\le C_M n^{-\kappa}.
$$
This is an absolute bound, and a fraction bound when the variance stays bounded below. For a general bounded test a nonvanishing band weight requires a nonvanishing covariance of the variance responses in (12) along a subsequence. In particular, concentration of $\log\max(Q,v_0)$ in probability around any deterministic sequence would suffice to remove this obstruction by boundedness and the Lipschitz estimate.

The argument leaves open whether these empirical block variances retain a long-distance signal. It also uses a polynomial lower bound on the number of tested faces, and the reference construction at fixed period. Neither a thermal mass gap nor saturation of the scalar threshold susceptibility is concluded.

