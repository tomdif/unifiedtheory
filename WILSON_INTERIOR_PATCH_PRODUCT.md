# Many Wilson observations via sparse records and products of channels

31 December 2026 · Argument for review · [One patch](WILSON_INTERIOR_ADVANCE.md) · [Ordinary Gaussian response](WILSON_POSTERIOR_RESPONSE.md) · [Longer interval with replica inputs](WILSON_POSTERIOR_WINDOW.md) · [Checks](scripts/check_wilson_interior_patch_product.py) · [Record](data/wilson_interior_patch_product.json)

## 1. Results and scope

Use the ordinary periodic four-dimensional $SU(2)$ Wilson lattice of time $N$, spatial sides $n=2N$, $S=n^3$, $b\asymp\log N$, with all sectors. Use two adjacent cuts $X,Y$ in the common temporal frame as in the [ordinary experiment](WILSON_POSTERIOR_RESPONSE.md#1-what-the-response-measures). Write $Z=X+Y$ and $O_s=\sqrt s Z+G$ with independent standard real Gaussian coordinates. For a gauge-invariant Hilbert feature $\Phi$ of the entire ordinary field of norm at most one and an observation $R$, put
$$
              V_\Phi(R)=\mathbb E\|\mathbb E[\Phi\mid R]-\mathbb E\Phi\|^2 .
$$
In particular the unit row $\Psi(X)=H(X,\cdot)$ satisfies $V_\Psi(O_s)=\int_0^s r(t)\,dt$. The prior is always at $b$.

**A sparse comparison without an additive prediction error.** For every $0<s\le b$ there is one countable random record $R_s$, independent of the choice of feature, with
$$
 \boxed{\displaystyle
    V_\Phi(O_s)\le V_\Phi(R_s),\qquad
    {\rm Ent}(R_s)\le C S(s/b)^{3/4}.}                            \tag{1}
$$
Entropy is in nats, including the locations of the nonempty entries. The record consists of signs with integer labels and discrete translations, on a hierarchy of spatial blocks. No independence is required of the inputs to the different observation channels. Only the mean squared chord bound on Wilson rectangles is used for the entropy cost. Equation (1) means that for any $s=o(b)$ even the **whole observation** is dominated for squared prediction by a record of vanishing entropy per spatial site. Section 6 also gives a simpler version with exact quaternion readings and bounds the number of original links needed for the active readings.

**Conditional product bound.** Section 7 gives a second reduction to spatial walls and a small exceptional set. For any number of disjoint spatial cells of comparable side $L$, take the full temporal cylinders and condition on their exterior. After also supplying a flag per cell and the observations of flagged cells, the additional gain from **all** remaining observations is bounded by $C s K L^4/b$ times the remaining variance, where $K\ge1$ is a chosen cutoff. The expected fraction flagged is at most $C/K$. The multiplicative bound has no cell-count factor.

**A weak interval under fewer inputs.** Write $W_e=X_e\cdot Y_e$ for a temporal plaquette half-trace on the observed step. For an absolute $s_0>0$ and $0\le s\le s_0$,
$$
 \boxed{\begin{aligned}
 V_\Phi(O_s)&\le C S s^2/b^2 &&\text{from the finite Wilson law},\\
 V_\Phi(O_s)&\le C(s^2+S s^4/b^2)&&\text{with the one-layer bound (3)}.
 \end{aligned}}                                                   \tag{2}
$$
For the second line assume, for some $\eta>0$, deterministic centers $w_e\in[-1,1]$ and a mesh-independent $C$,
$$
       \sup_{\|d\|_2=1}
       \mathbb E\exp\{\eta(\sum_e d_e(W_e-w_e))^2\}\le C .           \tag{3}
$$
The unscaled small signed source bound on **just this layer** implies (3). Indeed in testing $td$ drop the terms with $|td_e|>c_0$ at deterministic cost $2t^2/c_0$ since $|W_e-w_e|\le2$. The remaining log moment is at most $C+Ct^2$, so a small Gaussian integral gives (3). No common center between lattices, opposite-slab assumption, pressure, diagonal transfer, or replica convergence enters this implication.

Thus (2) gives two intervals for vanishing response, respectively $s=o(bN^{-3/2})$ and $s=o(\sqrt b\,N^{-3/4})$. The [replica result](WILSON_POSTERIOR_WINDOW.md) reaches a larger power range with its extra inputs. The present argument does not establish that larger power under (3).

**Refinements.** With the finite interior Ward estimate, §8 extends the source-free conclusion to $s=o(b^2 S^{-1/2}/\log^2(2b))$. With one-layer small signed sources at variance proxy $O(1/b)$, (20) reaches $s=o(b^{3/4}S^{-1/4})$. These estimates also need no opposite-slab hypothesis.

The missing estimate for the gap is still an **absolute** bound for the collective feature. The entropy upper bound in (1) diverges at fixed positive $s$. Neither a low entropy density nor a small conditional gain outside the walls bounds the amount of the unit row that the retained data can predict.

## 2. Comparing independent output channels with arbitrary shared inputs

Let $U$ denote a hidden input. A channel $B$ dominates $A$ here if $V_F(A)\le V_F(B)$ for every distribution of $U$ and every square-integrable real Hilbert feature $F$ of $U$. It suffices to verify this on centered $F$. Such an inequality persists on adjoining any other observation $D$ conditionally independent of the channel given $U$. In fact
$$
 V_F(D,A)=V_F(D)+\mathbb E\|\mathbb E[F\mid D,A]-\mathbb E[F\mid D]\|^2 .
$$
Use the comparison with the conditional input law given $D$. Thus all independent output channels given $U$ may be replaced one at a time **without errors adding**. This also applies when a channel reads only a part of $U$, by conditioning $F$ on that part in the single-channel comparison. Independent extra randomness in an input is allowed.

### A bounded input compared to a random sign

Consider $v=v(U)\in\mathbb R^4$ with $|v|\le r/2$, $0<r\le1/10$. The channel $v+G_4$ is dominated by the following one. For each nonzero multi-index $\alpha\in\mathbb N^4$ choose the label $\alpha$ with probability
$$
                p_\alpha(r)=\frac{(16r^2)^{|\alpha|}}{\alpha!},
$$
and otherwise give the empty symbol. Given $\alpha$, output it and a sign of conditional mean $(v/r)^\alpha$. Here $\alpha!$ is the product of component factorials. The total nonempty probability is $e^{64r^2}-1<1$.

To check this let $\gamma$ be standard Gaussian measure, $L_v(y)=e^{v\cdot y-|v|^2/2}$ and $p(y)=\mathbb E L_v(y)$. Let $c_\alpha(y)$ be the coefficient of $v^\alpha$ in $L_v$, with $c_0=1$. For centered $F$ the square root of its prediction variance is $\|\mathbb E[F(L_v-1)]\|_{L^2(d\gamma/p)}$. We have
$$
             \int c_\alpha^2\,d\gamma/p
             \le e^{1/4}(5/4)^{|\alpha|}/\alpha!.
$$
Indeed $p\ge\exp(\bar v\cdot y-\mathbb E|v|^2/2)$ with $\bar v=\mathbb E v$. The resulting Gaussian translation by $-\bar v$ costs at most $e^{1/4}$ since $|v|\le1/2$. The identity $\int L_u L_z\,d\gamma=e^{u\cdot z}$ gives orthogonality and squared norms $1/\alpha!$ for the coefficients before translation. Translating multiplies the generating function by $e^{-v\cdot\bar v}$, so the squared norm after translation is
$\sum_{j\le\alpha}\bar v^{2j}/[(\alpha-j)!(j!)^2]\le(1+|\bar v|^2)^{|\alpha|}/\alpha!$.

For any positive probabilities $p_\alpha$ used with these sign means, Cauchy–Schwarz gives the squared prediction at most
$$
  \left(\sum_{\alpha\ne0}
       \frac{r^{2|\alpha|}\|c_\alpha\|^2_{L^2(d\gamma/p)}}{p_\alpha}\right)
       \sum_{\alpha\ne0}p_\alpha\|\mathbb E[F(v/r)^\alpha]\|^2.       \tag{4}
$$
For $p_\alpha(r)$ the first factor is bounded by
$e^{1/4}[(1-5/64)^{-4}-1]<1$. These bounds justify summing the Taylor series by absolute convergence in the indicated norm. The second factor is at most the sign record prediction by conditional Cauchy–Schwarz applied to the observed sign at each label. This proves the comparison.

### Arbitrary input size and the entropy cost

For general $v$ put $r_0=1/10$ and $r_k=2^{-k}r_0$. When $0<|v|\le r_0/2$, use the shell $r_k/4<|v|\le r_k/2$. Emit label $(k,\alpha)$ with probability $4^{-k}p_\alpha(r_0)$ and the sign of mean $(v/r_k)^\alpha$ in that case. Otherwise output the same empty symbol for every shell. At $v=0$ always output the empty symbol.

For an input supported on $|v|\le r_0/2$, decompose $\mathbb E[F(L_v-1)]$ by shell, then bound its squared norm by the probability-weighted sum of squared conditional norms by Jensen. On each shell apply (4) to the series without constant term, with conditional expectations given the shell and still with the common denominator $p$. No conditional centering is required in this series. The first factor only decreases since $4^{-k|\alpha|}\le4^{-k}$. The second factor, times shell probability, is bounded by that shell's contribution to the squared prediction on the nonempty outputs. Indeed the sign has modulus one and the shell is then known. The unused empty-symbol contribution is nonnegative.

When $|v|>r_0/2$, announce the large case and a nearest point $h$ on the grid $(1/20)\mathbb Z^4$. The residual has norm at most $1/20$ and is reported by the bounded-input sign rule at $r_0$. This also dominates the Gaussian channel by first granting its receiver the large-case indicator and the indicated grid point in that case. On each conditional distribution the centered comparison applies.

For $x=\mathbb E|v|^2$ the entropy of this countable channel is at most $C\theta(x)$, where
$$
  \theta(0)=0,\qquad
  \theta(x)=\begin{cases}
       x(1+\log(1/x)),&0<x\le1,\\
       1+\log x,&x>1 .
       \end{cases}                                                   \tag{5}
$$
Indeed the total probability of any nonempty symbol is at most $\min(1,Cx)$ by the shell lower radii and the large-case threshold. The entropy of this event costs at most $C\theta(x)$. Given a nonempty small output, the cost of $\alpha$ and the sign is bounded uniformly since the normalized label probabilities have factorial tails. With $p_k$ the unconditional chance to report shell $k$, its expected description cost is bounded by $C\sum_k(k+1)p_k$ using a geometric comparison distribution. Here $p_k\le4^{-k}$ and $\sum p_k\le Cx$. Splitting at $\lceil\log_4(1/x)\rceil$ for $x<1$ gives the stated bound. If $p_*$ is the large-case probability, the grid point costs at most $C p_*[1+\log(1+x/p_*)]$ by comparison to probabilities proportional to $(1+|h|)^{-6}$ and Jensen. This is $O(\theta(x))$ since $p_*\le\min(1,Cx)$. All zero-probability terms are omitted.

## 3. Small observations become signs on temporal plaquettes plus an error

Apply the bounded-input rule of §2 independently at each edge to $v_e=\sqrt s Z_e$ and $r=4\sqrt s$, for $0<s\le s_0$ sufficiently small. The design consists of independent labels, with active probability
$$
          p=e^{1024s}-1\le C s .
$$
Given the labels and field, the signs have means $(Z_e/4)^{\alpha_e}$. We can apply independent Haar gauges at all first-slice vertices before this comparison because $\Phi$ is gauge invariant and the ordinary field is invariant in law. The comparison is made with the gauges as extra hidden variables. For the signs we can now integrate the extra gauges. Conditional on the original field and design, the resulting components of the graph of active edges are independent.

In any tree component the signs are independent after gauge averaging. Remove a leaf and average its independent Haar gauge. The transformed quaternion at that edge is uniform on the sphere of radius $|Z_e|$ regardless of the parent gauge. Iterating proves the assertion. Thus for a label of degree $d$ the sign mean is
$$
     (|Z_e|/4)^d\int_{S^3}u^{\alpha_e}\,d\sigma(u).
$$
Odd degrees and degree-two off-diagonal labels give fair signs. For degree two on one coordinate the mean is exactly
$$
           m_e=|Z_e|^2/64=(1+W_e)/32 .                              \tag{6}
$$
For even $d\ge4$ the difference of the mean from its value at $|Z_e|=2$ is at most $C(1-W_e)$ uniformly in $d$, by $|Z_e|^2=2+2W_e$ and the geometric factor $2^{-d}$. All sign means have modulus at most $1/2$.

Use a first record $D_0$ consisting of the design and independent signs of mean (6) on **all** degree-two diagonal labels, even those on cyclic components. A supplementary record $D_1$ gives the higher even degrees in tree components and all signs of cyclic components, conditionally independently of the first signs given field and design. Drop the unused signs of $D_0$ and add fair signs to recover the compared channel. Let $\mathcal U$ denote the original Wilson field. We claim
$$
             I(\mathcal U;D_1\mid D_0)\le C S s^4/b^2 .                \tag{7}
$$
Use as reference for each component its sign law at $Z_e=2I$ everywhere, with $I$ the identity quaternion. The expected divergence to this design-dependent reference dominates the left side by the entropy chain rule and conditional independence. For tree signs of degree at least four the claim follows since the label probability per edge is $O(s^4)$, the Bernoulli divergence is bounded by a constant times the squared difference of means and
$\mathbb E(1-W_e)^2\le C/b^2$ by [the simultaneous face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound).

For clarity, consider a specified connected cyclic component of $k$ edges, conditional on the labels. It has $k\ge4$. If $k<N/2$, select a spanning tree by geometry and use its $X$ links to put them in the identity frame, transforming $Y$ by the same gauges. This leaves the conditional sign law unchanged. Any other transformed $X$ link is a closed word of length at most $2k+1$ without winding. It can be reduced by sorting steps along coordinate axes using $O(k^2)$ elementary plaquette interchanges, then canceling inverse steps. Each interchange changes the quaternion chord by a plaquette chord. By the fourth moment of that chord and the triangle inequality the transformed link $X'_e$ satisfies
$$
            \mathbb E|X'_e-I|^4\le C(1+k)^8/b^2.
$$
The same holds for $Y'_e$ since $|Y'_e-X'_e|^2=2(1-W_e)$. All frame changes here are inside the gauge-integrated sign probabilities.

A fixed sign pattern has probability at least $4^{-k}$ at the reference. As a function of the arguments $z_e$ of norms at most two, this probability is the integral of the product of the factors $(1+\sigma_e((h_i z_e h_j^{-1})/4)^{\alpha_e})/2$. Each derivative of order at most two in specified coordinates is bounded by $C^k$, uniformly in the labels because $\sup_{d\ge1}(1+d)^2 2^{-d}<\infty$. At $(2I)_e$ all first derivatives in imaginary directions vanish by simultaneous quaternion conjugation invariance. In the actual arguments $X'_e+Y'_e$ the real displacement is $-(|X'_e-I|^2+|Y'_e-I|^2)/2$. Taylor's formula therefore bounds the change of each pattern probability by $C^k\sum_e(|X'_e-I|^2+|Y'_e-I|^2)$. Summing the squared changes divided by the reference probabilities bounds the expected divergence by $C_1^k/b^2$, including all polynomial costs.

There are at most $S\,6^{2k}$ connected edge sets of size $k$, since doubling each edge permits a walk traversing the doubled graph, and each specified set is active with probability $p^k$. For $k\ge N/2$ use simply $k\log 4$ for divergence. Summing the two geometric tails proves (7) for sufficiently small absolute $s_0$, since $b\asymp\log N$. In particular the winding tail is bounded by $C S s^4 e^{-cN}$.

Because $\|\Phi\|\le1$, conditional Pinsker and the variance decomposition in §2 give
$$
 V_\Phi(O_s)\le V_\Phi(D_0)+2 I(\mathcal U;D_1\mid D_0).
$$
The degree-two diagonal mask in $D_0$ has independent probability
$p_2=2(256s)^2$ at each edge. Its extra label details have no predictive content given the mask and the signs. Against the constant sign reference at $W_e=1$, the mean divergence in $D_0$ is at most $C S p_2/b^2$ by the same one-face bound. This proves the first line of (2).

## 4. A posterior covariance estimate using only one layer

Dominate $D_0$ by observing independent rate-one Poisson processes on the edges through time $\lambda=-\log(1-p_2)=O(s^2)$, each event carrying an independent sign of mean (6) given the field. Use the first sign at every visited edge to obtain the desired law. Let $D(t)$ be the history and $Q_t$ the conditional field law given the history. The sign reference at $W=1$ still gives
$$
       \mathbb E D(Q_t\Vert\mu)= I(\mathcal U;D(t))\le C S t/b^2,       \tag{8}
$$
where $\mu$ is the original ordinary field law and $D(\cdot\Vert\cdot)$ is relative entropy. This includes revisits because conditional on the field and event locations the signs are independent.

For any posterior $Q$ the gain in squared prediction from a fresh sign at $e$ is exactly
$$
       \frac{\|\operatorname{Cov}_Q(\Phi,m_e)\|^2}
                        {1-(\mathbb E_Qm_e)^2}.
$$
This follows by projection onto the centered sign, since that spans the centered functions of the new output. For every $Q\ll\mu$,
$$
 \begin{aligned}
 \sum_e\|\operatorname{Cov}_Q(\Phi,W_e)\|^2
   &\le \mathbb E_Q\|\Phi-\mathbb E_Q\Phi\|^2
                           \|\operatorname{Cov}_Q(W)\|_{\rm op}\\
   &\le C\,[1+D(Q\Vert\mu)] .                                      \tag{9}
 \end{aligned}
$$
For the first line take the scalar components of $\Phi$ in an orthonormal basis, apply Cauchy–Schwarz for their covariance with each unit linear combination of $W$, take the supremum separately for each component and sum. For the second line use (3) in the entropy inequality for the square of any such combination after subtracting $w$. This also bounds its variance with its own posterior center.

Event times and locations are independent of the field. The expected total gain is the integral of the expected sum of the edge gains at rate one. Equivalently differentiate the convergent Poisson mixture of the bounded squared predictions after $j$ uniform independent edge selections, at total rate $3S$. From (6), (8) and (9),
$$
          V_\Phi(D_0)\le C\int_0^\lambda (1+S t/b^2)\,dt .
$$
This proves the second line of (2). The term proportional to $t$ uses the entropy of the entire history. Removing its volume growth would require additional control of adaptive directions in the posterior covariance.

## 5. Multiscale comparison for the full range $0<s\le b$

### Coarse links in one frame

We use the [Wilson rectangle estimate (6)–(7)](WILSON_SPREAD_RECTANGLES.md#3-two-estimates-on-thin-and-wide-strips) on the ordinary torus. Interchanging straight consecutive path segments of lengths $k,r$ in different directions costs at most $Ckr/b$ in expected squared quaternion chord, with the lengths smaller than the respective periods. If $k$ is odd split off a strip of width one and use the squared triangle inequality. The estimate holds inside longer products by invariance of the chord under multiplication by unit quaternions.

Let $m=\lceil\log_2 n\rceil$, $J=m-2$, $L_j=2^j$, $0\le j\le J$. On each spatial circle use the consecutive intervals with endpoints
$\lfloor i n/2^{m-j}\rfloor$, omitting empty ones. Use half-open intervals for assigning vertices. These nested partitions have nonempty lengths between $L_j/2$ and $L_j$ and level zero is the singleton partition. The three-dimensional cells are products of intervals. The root is the lower corner. At each level $j$ take the three positive spatial links from each root to the next root along each coordinate axis. Each such coarse link is a straight product of $X$ links with the natural periodic convention.

For a vertex $v$ form $T_v$ by descending from its level-$J$ root to $v$ through the nested roots. At each descent take the path to the child root in coordinate order, with the link product from $X$. This is the identity at the coarsest roots. If a vertex is already a root at any level then the remaining descent to that vertex is empty. Write $Q_{j,e}$ for a coarse link in the frames $T_v$, so a link from $v$ to $w$ is multiplied by $T_v$ on the left and $T_w^{-1}$ on the right. Write $Z^T,Y^T$ in these same frames on the fine edges.

For a gauge transformation $h$ fixed at the coarsest roots, $T_v$ becomes $T_v h_v^{-1}$. All the transformed readings and $\Phi$ stay fixed. Thus the removed $T_v$ at the other vertices are conditionally independent product Haar given those readings and $\Phi$. The original Gaussian observation is obtained in law jointly with $\Phi$ by observing $\sqrt s Z^T+G$ and undoing the vertex frames by independent Haar. The independent isotropic noise is preserved in law. In particular we may bound prediction by giving the receiver this transformed observation instead.

On level $j<J$ define $R_{j,e}$ as $Q_{j,e}$ minus the identity quaternion when both roots belong to one parent, and minus the corresponding $Q_{j+1}$ when the edge crosses a parent boundary. Then
$$
               \mathbb E|R_{j,e}|^2\le C L_j^2/b .                  \tag{10}
$$
Indeed compare the two positive paths from the parent root to the endpoint child root. One descends to the starting child root and follows its coarse edge. The other first passes to the next parent root if needed and then descends. Both paths have the same total displacements on the lifted grid even at the periodic seam. They each have a bounded number of straight segments of lengths at most $2L_j$. Sorting the segments compares both with the same coordinate path using a bounded number of rectangular interchanges. The incoming parent frames are common and cancel in the distance. This proves (10). Put $R_J=Q_J$. Since $L_J\asymp n$ and $b\asymp\log N$, (10) holds there as well, directly from $|Q_J|=1$.

For any level-$j$ edge array $B$ write $A_jB$ for its lift to the fine links. A fine edge crossing a level-$j$ boundary receives the value on the corresponding coarse link, and the others receive zero. For $j=0$ this is the identity operator. Each coarse entry has a disjoint set of copies of size at most $L_j^2$. Telescoping gives
$$
              Z^T = D + (Y^T-Q_0)+2\sum_{j=0}^J A_jR_j ,             \tag{11}
$$
with deterministic $D$ from the identity terms. A fine edge can pass up the hierarchy only while crossing the current boundary, which proves the stated lift rule. The additional level-zero array $Y^T-Q_0$ has second moment $O(1/b)$ per entry by the temporal face bound.

### Splitting the observation noise

Set $L_*=(b/s)^{1/4}\ge1$. Allocate noise fractions
$$
          a_j=c\min\{(L_j/L_*)^{1/2},(L_*/L_j)^{1/2}\}
$$
to the arrays in (11), using another $a_0$ for the extra array. Take for example $c=1/16$, so their sum is at most one by two geometric series. Give independent standard noise on all the fine copies of each array, multiplied by $\sqrt{a_j}$, with their respective means from $\sqrt s$ times (11). By summing, adding the deterministic shift and any remaining independent noise this simulates the transformed observation. For each entry the repeated equal means with independent noises reduce exactly to their normalized sum, since the orthogonal complement is pure independent noise. Thus each channel now has four real coordinates, unit noise and signal $v$ with
$$
              x=\mathbb E|v|^2
               \le C\,\frac{sL_j^4}{a_j b}
               \le\begin{cases}
                   C (L_j/L_*)^{7/2},&L_j\le L_*,\\
                   C (L_j/L_*)^{9/2},&L_j>L_* .
                  \end{cases}                                      \tag{12}
$$
All these output channels are independent given the field. Apply the countable comparison (5) to each one and take the joint record. This proves the prediction inequality in (1).

There are at most $C S/L_j^3$ entries at level $j$. By entropy subadditivity, (5) and (12), their total entropy is bounded by a constant times $S/L_*^3$ times the sum over $u=L_j/L_*$ of
$$
    \begin{cases}
       u^{1/2}(1+|\log u|),&u\le1,\\
       u^{-3}(1+\log u),&u>1 .
    \end{cases}
$$
These dyadic sums are uniformly bounded even if $L_*$ exceeds every available scale. This proves (1).

## 6. A one-scale comparison retaining exact values

For a real vector input $v$ of any finite dimension, $v+G$ is dominated for squared prediction by reporting $v$ with probability
$$
                 \min(1,4|v|^2)
$$
and giving an empty symbol otherwise. This mask is input-dependent. To prove it first grant the Gaussian observer the large-input flag $|v|\ge1/2$ and disclose $v$ there. The proposed channel already discloses this flag, including on empty output. For the remaining law, with the notation of §2 and $t=\bar v\cdot v$, Jensen and a Gaussian translation give
$$
 \int (L_v-1)^2\,d\gamma/p
   \le e^{1/4}\left[e^{-2t}(e^{|v|^2}-1)+(e^{-t}-1)^2\right]
   \le 4|v|^2.                                                      \tag{13}
$$
The last inequality uses $|t|\le |v|/2\le1/4$ and $e^{3/4}(e^{1/4}+1/4)<4$. For centered $F$, apply Cauchy–Schwarz to $\mathbb E[F(L_v-1)]$ with weight $4|v|^2$, omitting zero inputs. After integrating, (13) bounds prediction by $\mathbb E[4|v|^2\|F\|^2]$ when $F$ is a function of $v$. For general $F$ replace it by $\mathbb E[F\mid v]$. The nonempty contributions of the reporting channel already give this much. In particular on a ball of radius $r$ the squared maximal correlation of the Gaussian channel is at most $\min(1,4r^2)$.

For a spatial partition of side comparable to $L$, $1\le L\le n/4$, give the receiver all straight coarse links of $X$ and use the one descent from each root to its vertices in coordinate order. For an interior fine edge compare $Z^T_e$ to $2I$, and for a crossing edge compare it to twice the corresponding coarse link. Call the resulting residual $D_e$. As in (10), for interior edges only a unit segment must be moved across at most three straight segments. Thus
$$
       \mathbb E|D_e|^2\le
       \begin{cases}
          C L/b,&\text{interior edge},\\
          C L^2/b,&\text{crossing edge}.
       \end{cases}
$$
At most $C S/L$ edges cross. Apply (13) to each $\sqrt s D_e$ with the coarse links given. This gives another dominating record with at most $C S/L^3$ coarse quaternion values and at most $C S s L/b$ **expected** reported residuals, including their indices. With $L\asymp (b/s)^{1/4}$ when it fits, the expected number of values is $O(S(s/b)^{3/4})$. The straight coarse products use at most $C S/L^2$ original links, and a reported residual uses at most $CL$ original links including the transporters. Thus the expected number of original links in these values is at most $C S(L^{-2}+s L^2/b)$. The record also conveys the mask. Determining which sites are reported uses the original field, so this is not an algorithm that needs to inspect only that many links. The discrete record of §5 includes the mask entropy.

## 7. A product estimate with no multiplicity loss

Partition space into rectangular cells of sides between $L$ and $2L$ with shared coordinate walls and $2L<n/2$. Use full temporal cylinders. Condition on the list $E$ of links on the walls, including their temporal links. A remaining link belongs to a unique cell by its midpoint, and every plaquette meeting such a link lies in that closed cylinder. Thus the conditional interiors are independent by the Wilson density, even for the full periodic time direction. This avoids conditioning on a complete nearby time cut.

On the observed pair, gauge interior vertices of the first cut by the $X$ paths straight from the left face in direction one. Leave wall vertices fixed. This transformation of $Z$ is denoted by $Z^T$ again. As in §5 the removed frames at interior vertices are independent Haar even conditional on $E$, the transformed readings and $\Phi$. Wall observations have known signal given $E$. For each cell $j$ there is an $E$-measurable reference $B_j(E)$ for its nonwall observations such that
$$
                 \mathbb E|Z^T_j-B_j(E)|^2\le C L^4/b .              \tag{14}
$$
Here $|\cdot|^2$ is summed over all nonwall observed edges of the cell. For an edge transverse to direction one, compare the transformed $X$ link to its translate on the left face using a unit-width strip. If an endpoint is on a transverse wall, its path from the left face is known in $E$, so undo that known multiplier on the reference as well. An edge along direction one becomes identity up to the last edge reaching the right face. At that last edge compare the full straight line with the path between the same endpoints going via the lower face of direction two. This latter path uses only wall links, and the rectangle between them costs $O(L^2/b)$ in expected squared chord. There are $O(L^2)$ last edges and $O(L^3)$ other edges of cost $O(L/b)$. Use twice the indicated link comparisons for $B_j$, adding the temporal price estimate for $Y^T-X^T$. This proves (14) without assuming any independence of the walls.

Set $B_j^{\rm bad}={\bf1}_{\{|Z^T_j-B_j(E)|^2>K L^4/b\}}$ for $K\ge1$. Give the observer $E$, the full list of flags and all transformed Gaussian observations in flagged cells. Write $\mathcal D$ for this information. The expected fraction flagged is at most $C/K$ by (14), with no union bound. Let $\widehat O_s=\sqrt s Z^T+G$. For every gauge-invariant feature as above,
$$
 \boxed{\begin{aligned}
 V_\Phi(O_s)&\le V_\Phi(\mathcal D,\widehat O_s)\\
             &\le V_\Phi(\mathcal D)+
           \min(1,4sK L^4/b)\,
                        \mathbb E\|\Phi-\mathbb E[\Phi\mid\mathcal D]\|^2 .
 \end{aligned}}                                                     \tag{15}
$$
The first inequality is the random restoration of the omitted frames. Given $\mathcal D$, the nonflagged interiors still have a product law, since each restriction is in one cylinder at fixed $E$. The flagged observations add no dependence between these interiors. In each nonflagged cell, after subtracting the known reference, use the ball consequence of (13). It bounds the squared conditional maximal correlation by $\rho=\min(1,4sK L^4/b)$.

For detail on tensorization, first project the feature given $\mathcal D$ and the nonflagged inputs. On this product write the identity as the product of the sums of the coordinate mean projections and their complements. The resulting components are orthogonal and indexed by subsets of the nonflagged inputs. The channel acts on a component with active subset $A$ by the tensor product of the single-input conditional expectation maps there. Its squared norm is at most $\rho^{|A|}$ times the original squared norm, by applying the individual bounds successively. The images for distinct subsets are still orthogonal since mean zero in each active coordinate is preserved. This proof on simple tensors extends by density and coordinate projection for Hilbert features. Summing over nonempty subsets costs at most $\rho$ times the centered squared norm. Integrating proves (15).

For instance take $L\asymp (b/(1+s))^{1/6}$ and $K=L$ for $s=o(b)$. The wall fraction per time, expected flagged fraction and extra coefficient in (15) are each $O(((1+s)/b)^{1/6})$. The walls themselves extend through the entire time period. One may instead omit all flags and use the deterministic bound $|Z_j^T|^2\le C L^3$ about zero, giving coefficient $\min(1,CsL^3)$ for any exterior. In either case it is essential to bound the prediction from the retained information before inferring a small unconditional response.

## 8. Refining the weak intervals by conditioning on separated boxes

There are two further gains if one uses the interior [long Ward estimate (1)](WILSON_LONG_WARD.md#1-boundary-replacement-and-purity). Put $\ell=\log(2b)$. We obtain the following sufficient ranges for $V_\Phi(O_s)=o(1)$, uniformly in the feature.
$$
 \boxed{\begin{array}{ll}
 s=o\big(b^2 S^{-1/2}/\ell^2\big)&\text{without a signed source assumption},\\[1mm]
 s=o\big(b^{(2+\gamma)/4}S^{-1/4}\big)
      &\text{under (16), for }0\le\gamma\le1 .
 \end{array}}
$$
Here the assumption is only on the observed temporal layer,
$$
 \log\mathbb E\exp\sum_e d_e(W_e-w_e)
        \le C+C b^{-\gamma}\sum_e d_e^2,\qquad |d_e|\le c_0 .        \tag{16}
$$
A stronger exponent also gives (16) at $\gamma=1$. We give details because replacing the second line of (2) by this improvement requires controlling the signs on squares as well as the signs on individual edges.

### A local posterior estimate

Take any fixed finite set of shapes $P_i$ bounded by one and given by smooth gauge-invariant polynomials of links, supported in an ordinary spatial slice of some clock. Here $i$ enumerates their translates over the observed three-dimensional layer, and the clock may vary by shape. Use a dyadic $R\asymp b^{1/4}$ with $R\le b^{1/4}$. Write $M_i$ for the ordinary conditional mean of $P_i$ given the exterior of its four-dimensional box of radius $C_0 R$ with sufficiently large fixed $C_0$. Then
$$
                   \operatorname{Var}_\mu M_i\le C b^{-4}\ell^4 .    \tag{17}
$$
In a coordinate tree on this fixed support, Taylor expand in the shortest logs of the nontree links through degree three. The linear term vanishes by simultaneous conjugation invariance. Each such log is a bounded-support loop log. All fixed moments of its norm are $O_k(b^{-1/2})$ in $L^k$ by sorting paths, the face bound and the chord comparison for the shortest logarithm. The Taylor remainder has $L^2$ norm $O(b^{-2})$ by bounded derivatives on the compact log balls. The quadratic and cubic terms in scaled logs have coefficients of sizes $b^{-1}$ and $b^{-3/2}$. The interior Ward estimate there gives deterministic constants plus divergences supported inside the box and residuals of sizes $O(R^{-4}\log^2(2R))$ and $O(R^{-2}\log(2R))$, respectively, before these coefficients. The divergences have zero conditional expectation against exterior readings by integration by parts. This proves (17).

Color the boxes with $O(R^3)$ colors so that boxes in one color have disjoint interiors and no face joining two interiors. A greedy coloring suffices by counting nearby spatial roots. In one color the variables $P_i-M_i$ are independent centered given the common exterior, because the ordinary conditional mean at each box uses only its own boundary. Conditional bounded differences give
$\log\mathbb E_\mu\exp\sum d_i(P_i-M_i)\le C\sum d_i^2$ for all real coefficients in that color. Apply (9) to these residuals in each color. For any random posterior $Q$ with average law $\mu$ and mean entropy cost $I=\mathbb E D(Q\Vert\mu)$ this yields
$$
       \mathbb E\sum_i\|\operatorname{Cov}_Q(\Phi,P_i)\|^2
            \le C\big[b^{3/4}(1+I)+S b^{-4}\ell^4\big].             \tag{18}
$$
The second term follows by bounding the contribution of $M_i$ by its mean squared displacement from the deterministic ordinary mean. All constants can depend on the fixed shapes. Applying (18) to (6) in §4, using (8) and keeping (7), proves the first improved interval. The cost is bounded by
$C[s^2 b^{3/4}(1+S s^2/b^2)+s^2 S b^{-4}\ell^4+S s^4/b^2]$.

### A stronger posterior estimate for the edge signs

Under (16), for any posterior $Q$ we have
$$
  \sum_e\|\operatorname{Cov}_Q(\Phi,W_e)\|^2
               \le C b^{-\gamma}[1+D(Q\Vert\mu)] .                 \tag{19}
$$
First take a scalar feature $f$ with $|f|\le1$ and let $z_e=\operatorname{Cov}_Q(f,W_e)$. On the set $J$ where $\mathbb E_Q(1-W_e)>K/b$ with a sufficiently large fixed $K$, the simultaneous face bound at coefficient $b/4$ and the entropy inequality give
$$
    \tfrac b4\sum_{e\in J}\mathbb E_Q(1-W_e)
           \le D(Q\Vert\mu)+C|J|.
$$
Absorb the cardinality term. Since $|z_e|\le2\mathbb E_Q(1-W_e)\le4$, this bounds the sum of its squares there by $C D(Q\Vert\mu)/b$. On the complement use $t=c b^\gamma$ with fixed small $c>0$. Then $|t z_e|\le 2Kc$, so (16) applies with both signs. With $Z_0=\sum_{e\notin J} t z_e(W_e-w_e)$ one has
$$
  t\sum_{e\notin J} z_e^2
    =\mathbb E_Q[(f-\mathbb E_Q f)Z_0]
    \le 2\mathbb E_Q|Z_0|
    \le C+2D(Q\Vert\mu)+C b^{-\gamma}t^2\sum_{e\notin J} z_e^2.
$$
Choose $c$ small enough to absorb the last term.

For a Hilbert feature, extend $\Phi$ to unit norm by appending $\sqrt{1-\|\Phi\|^2}$. Projection to the original coordinates can only decrease the sum. The unit-vector kernel $K(x,y)$ is dominated in operator order by the kernel $\arcsin K(x,y)$ because the remaining Taylor terms are nonnegative multiples of tensor powers. The latter kernel is $\pi/2$ times the average of sign products from a common standard Gaussian linear observation of those unit vectors. Test the kernel inequality against each centered $W_e$ in $L^2(Q)$, sum, and use the scalar bound on every sign. Finite-dimensional projections or the $L^2$ Gaussian series give the same inequality in a separable Hilbert space. This proves (19).

### Reducing the remaining degree-four observations to a bounded list

For the second interval above, $S s^5=o(1)$. Except on a design event of probability $O(Ss^5)$ every connected active component has total multi-index degree at most four. Indeed if that degree reaches five, take connected edges in order until the degree first reaches five, using at most five edges. For any specified $k\le5$ edges the probability they are active and have total degree at least five is $O(s^5)$ by the factorial label probabilities. Count the bounded-size connected sets as in §3. A discarded design of this probability costs $O(Ss^5)$ in prediction by granting its indicator and bounding the squared signal there by one.

Apart from independent fair signs and (6), only a single degree-four tree label or the four degree-one labels of an elementary spatial square can now matter. A degree-four label is isolated on this event. All these channels can be dominated, up to the discarded design, by the following independent Poisson records given the original field.
* Run (6) at time $O(s^2)$ on every edge.
* Run the degree-four tree experiment on every edge and the four-sign square experiment on every square at times $O(s^4)$. At a trial give independent outputs for all label choices of the specified type. Each trial thus has a fixed finite alphabet.

Here are details of the design coupling. Generate the diagonal degree-two mask first as in §4. On the remaining edges the conditional design is still product. Select the degree-four mask next, using independent Bernoulli proposals at rate $C s^4$ and thinning on each available edge to its required probability. Conditional on these two masks the degree-one indicators on eligible edges are independent with probabilities at most $C s$. Enumerate the squares. Accept a square if all four indicators are one and it shares no edge with a previously accepted square. For any history of acceptances and rejections with positive probability, the conditional probability of accepting the next square is at most $(Cs)^4$. Indeed the accepted edges are fixed to one, and on the remaining independent indicators the previous rejections of then-eligible squares impose only decreasing events. The next eligible square uses four unfixed edges. Conditioning its four indicators to one can only decrease the probability of the intersection of those decreasing events, by directly coupling the independent bits. This proves the bound, including any intersections with edges of subsequently accepted squares.

Consequently the accepted list can be sampled by thinning an independent sequence of Bernoulli proposals of rate $C' s^4$ using these successive conditional probabilities. Fill in the remaining design by its exact conditional law. All auxiliary thinning and design randomness is independent of the field. On the retained designs every active square of the required type was accepted, because two active squares sharing an edge would exceed the total-degree budget. Poisson processes through time $-\log(1-p)$ simulate independent Bernoulli proposals of parameter $p$ by their nonemptiness. Keep just the chosen first trial at the sites used by the design. The discarded designs can be handled on a common coupling by additionally revealing the field on them. Since this additional event depends only on the design and the proposal history, it costs at most its probability in squared prediction for a norm-one feature.

All the added trial pattern probabilities are bounded below by a positive constant and are fixed polynomials in the original links on the corresponding temporal face or one spatial square and its translate one tick later, including the four temporal links. This follows by expanding the finite sign products and integrating the four vertex gauges. They are gauge invariant on the original field. A spatial square and its temporal extension use only three axes, so the fourth provides a clock for (17). For any such trial with pattern probabilities $P_{i,h}$ the gain given $Q$ is
$\sum_h\|\operatorname{Cov}_Q(\Phi,P_{i,h})\|^2/\mathbb E_Q P_{i,h}$ by conditioning on each outcome. The entropy cost through both Poisson stages is at most $C S(s^2/b^2+s^4)$ by (8) and bounded alphabet size. Integrating (19) through the first stage and (18) through the second bounds the final prediction by
$$
 C\left[
 b^{-\gamma}s^2(1+S s^2/b^2)+
 s^4\big\{ b^{3/4}(1+S s^2/b^2+S s^4)+S b^{-4}\ell^4\big\}
       +S s^5\right].                                               \tag{20}
$$
This tends to zero in the second claimed interval, since $S s^4=o(b^{2+\gamma})$ and $\gamma\le1$. In particular the large number of supplementary signs cannot simply be charged at their entire information cost in this range. The use of separated-box conditioning in (18) bounds their incremental predictive value.

## 9. Verification

~~~sh
python3 -B -W error scripts/check_wilson_interior_patch_product.py | diff -u data/wilson_interior_patch_product.json -
~~~

The script checks scalar budgets and exponents, finite Gaussian prediction comparisons, tensor products, posterior sign updates, the greedy square design, and the nested lattice lift on noncommuting link values. This is a check of the finite mechanisms. The Wilson estimates, uniformity, and limiting statements above are mathematical arguments for review.
