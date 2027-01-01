# Removing stochastic memory by controlling information across patch overlaps

[Typical patch](WILSON_TYPICAL_PATCH.md) · [Uniform patch](WILSON_PATCH_GAP.md) · [Conditional information on smaller boxes](WILSON_JOINT_CUT.md)

The averaged patch inequality leaves a possible atom at zero stochastic energy. For the physical gap test it suffices to control **how many signals** can pass between the separated ends of overlapping boxes at a fixed physical volume. The strongest signals may pass almost perfectly. A finite number of perfectly shared labels would suffice to defeat a strict contraction argument. They cannot carry the continuously varying phase of a nonzero time frequency.

This note gives a conditional implication for the isotropic periodic $SU(2)$ Wilson law. The averaged patch inequality and the new overlap bound both remain open on the physical sequence. The proof derives the needed loss of memory for time-smoothed tests and then removes the smoothing from the reflected pairing. Sections 7–9 give a separate obstruction specific to the proposed weights. In particular §8 disproves the averaged patch estimate on the actual Wilson law when $b/L^3\to\infty$ and $\log b=O(n)$, where $n$ is the minimum period.

## 1. A sufficient condition using bounded observations

Use the scales and order of limits of [the typical-patch argument](WILSON_TYPICAL_PATCH.md#1-the-two-inputs). Work first at one fixed physical volume. Each period is at least $2L+4$ and is $O(L)$, where $0<l_0\le L/D\le U$. Write $T$ for the even time period, $H=\sum_e(I-\mathbb E_e)$ for the single-link heat-bath generator, $B=L^2H$ and $R_a=(I+aB)^{-1}$. Assume the local input of that argument,
$$
 \mathbb E\operatorname{Var}(h\mid\text{outside patch }z)
       \le \tfrac12 L^2\langle h,H_z h\rangle+\delta_D
       \quad (h\text{ real},\ |h|\le1),\qquad \delta_D\to0 .      \tag{1}
$$
The averages include the exterior. The patch weights are at most $1+1/L$.

Use the binary cover in §2, with the entire four-torus at its root. A parent link set is the union of its two children. Write $E$ for the links outside the parent, $A,C$ for the links exclusive to the first and second children, and $M$ for their overlap. The same letters denote the associated raw Wilson variables. At each merge take the **actual conditional law** of $A,C$ given $E$, integrating out $M$. All the following conditions permit constants depending on the fixed physical volume.

For each $\epsilon>0$ suppose one can choose an integer $R$ independent of the cutoff and codes $J=J(A,E)$ with at most $R$ values such that, at every merge,
$$
 \limsup_{D\to\infty}\mathbb E\, e_J(E)\le\epsilon,\qquad
 e_J(E)=\sup_{|f|,|g|\le1}
 \left|\mathbb E[f(A)g(C)\mid E]-
 \mathbb E\big[\mathbb E(f\mid J,E)\mathbb E(g\mid J,E)\mid E\big]\right| .
                                                                    \tag{2}
$$
The tests are real. They can depend on $E$. Finite products of compact link spaces admit countable generating algebras, so bounded rational simple tests suffice in the supremum, by approximation in the marginal laws. All codes are measurable. The hypothesis requests an approximation by finitely many posterior laws on **one** side. It permits an unbounded number of channels visible only with unbounded readings. Sections 3–4 give alternatives involving singular values, likelihood ratios, or reverse relative entropy.

**Consequence.** For bounded real readings $|F|\le1$ supported on a time slab and satisfying $\sum_{j=0}^{T-1}\tau_jF=0$, with $\tau_j$ time translation, the full conclusion [typical patch (3)](WILSON_TYPICAL_PATCH.md#1-the-two-inputs) holds. In particular this applies to differences from a fixed time translate. If $G$ is the opposite reflection with free distance $t$ on either side and $t/D\to d>0$, then
$$
 \limsup_D |\langle F,G\rangle|
       \le 2e^{-d\sqrt{0.52}/(12U)}\limsup_D\|F\|_2^2.          \tag{3}
$$
No separate assumption about stochastic memory is required. Under the same field, approximation and ordered-limit hypotheses this gives the physical positive-spectrum floor $0.06/U$.

## 2. Geometry and the two records needed at a merge

Associate to a vertex rectangle every positive link with at least one endpoint in it. This operation commutes with unions. Start with all four periodic coordinates and split coordinates successively. Take $r=\lfloor L/16\rfloor$.

* For a periodic coordinate of length $m$ use the two half circles rounded at $\lfloor m/2\rfloor$, extending each by $r$ vertices at each end. They overlap in two collars.
* On a nonperiodic interval of $m>L-1$ vertices cut after $\lfloor m/2\rfloor$ vertices and extend each piece by $r$ vertices into the other piece. Continue until each side has at most $L-1$ vertices.

The first split leaves an unused complement of length at least $\lfloor m/2\rfloor-2r$ for each child, so later interval splits do not create shortcuts through the periodic seam. The exclusive vertex sets at each split have coordinate separation at least $2r+1$. Every exclusive link has an endpoint in the corresponding exclusive vertex set. Thus even their nearest endpoints have distance at least $2r-1$ in that coordinate. Each interval split has child length at most $\lceil m/2\rceil+r$ and there are boundedly many nodes at a fixed physical volume. Each leaf is contained in a translate of the patch of (1). Conditioning on the extra links outside a smaller set only decreases the **averaged** conditional variance.

One may check (2) using just the two link layers $A_0\subset A$ and $C_0\subset C$ consisting of links in plaquettes also meeting $M$. These layers are at the ends of the collars, allowing two components for a periodic split. Indeed no face meets both exclusive sets. Given $E$, the plaquette product makes $A\setminus A_0$ independent of $(M,C)$ conditional on $A_0$, and similarly for $C\setminus C_0$. Consequently the full conditional joint law is generated from the two layers by independent local kernels. Taking a code of $(A_0,E)$, replace the two bounded tests by their conditional averages over the added links. This also preserves the nonzero singular values and the joint-to-product likelihood ratio of §4. The condition includes the side walls in $E$, which can touch both records.

## 3. How a finite prediction alphabet passes through the cover

For any finite random label $Z$ write $p(z)$, $p_A(z)$, $p_C(z)$ for its conditional probabilities given $E$, $(A,E)$, $(C,E)$ respectively. In particular $Z$ may depend on every link. For $0<\alpha,\gamma<1$,
$$
 \mathbb P\big(p(Z)<\gamma,\ p_A(Z)\ge\alpha,\ p_C(Z)\ge\alpha\mid E\big)
             \le \frac{e_J(E)+R\gamma}{\alpha^2}.                \tag{4}
$$
Fix $E$ and put $S=\{z:p(z)<\gamma\}$. Multiplying the probability on the left by $\alpha^2$ gives at most
$\sum_{z\in S}\mathbb E[p_A(z)p_C(z)\mid E]$. Use independent auxiliary signs $\sigma_z$ and apply (2)'s definition to $\sum_{z\in S}\sigma_z p_A(z)$ and $\sum_{z\in S}\sigma_z p_C(z)$. Both have absolute value at most one. Averaging the signs keeps precisely the diagonal terms. The error is thus at most $e_J(E)$, independent of the number of labels. In the remaining term, for a code value $j$ with conditional probability $\pi_j>0$,
$$
 \mathbb E[p_A(z)\mid j,E]\le p(z)/\pi_j,\qquad
 \sum_{z\in S}\mathbb E[p_C(z)\mid j,E]\le1 .
$$
Its contribution after multiplication by $\pi_j$ is at most $\gamma$. Summation proves (4).

Call a sequence of posterior probabilities at the realized label **bounded away from zero in probability** if the upper limit of $\mathbb P(p(Z)<\gamma)$ tends to zero as $\gamma\downarrow0$. If both children have this property, first take $\alpha$ small in (4), then choose the accuracy in (2) small relative to $\alpha^2$, and finally take $\gamma$ small for that fixed $R$. This passes the property to the parent. The constants may be chosen uniformly at each depth since the number and depth of nodes are bounded. At a leaf, prediction of $Z$ from the exterior with error tending to zero is enough. Indeed if $\widehat Z$ is that prediction, then $\mathbb P(p(Z)<\gamma)\le\mathbb P(Z\ne\widehat Z)+\gamma$ by conditioning. At the root the posterior becomes the **unconditional** probability mass of the realized label.

### An alternative using only the singular spectrum

Let $K_E:L^2(C\mid E)\to L^2(A\mid E)$ be conditional expectation. It is a contraction and compact at every fixed cutoff by strict positive bounded densities on compact spaces. Denote its singular values by $s_1\ge s_2\ge\cdots$, including the constant channel. The same argument works with $s_{R+1}(K_E)$ replacing $e_J(E)$ in (4), without constructing any codes. For the proof let $X,Y$ have columns $p_A(z),p_C(z)$, $z\in S$, with values in the corresponding conditional $L^2$ spaces. Their squared Hilbert–Schmidt norms are at most one. Their squared operator norms are at most $\gamma$ since, for any vector $b$,
$$
 \mathbb E\left|\sum_{z\in S}b_z p_A(z)\right|^2
             \le \sum_{z\in S}|b_z|^2p(z)
$$
at fixed $E$, and likewise on the other side. Write the diagonal pairing as $\operatorname{Tr}(X^* K_E Y)$. Its first $R$ singular terms cost at most $R\gamma$ by the operator bounds on $X,Y$. The remainder costs at most $s_{R+1}$ by their Hilbert–Schmidt bounds. Thus one sufficient replacement for (2) at each merge is
$$
             \lim_{R\to\infty}\limsup_D \mathbb E s_{R+1}(K_E)=0 . \tag{5}
$$
Equivalently for every fixed $\epsilon>0$ the counts of singular values above $\epsilon$ must be tight in probability. For example a bounded expectation of a fixed positive power sum suffices. Neither a uniform bound away from one on $s_2$ nor a vanishing power sum is required.

## 4. An alternative allowing divergent mutual information

Write $\pi_E$ for the conditional joint law of the two exclusive sets and $\pi_E^0$ for the product of their two conditional marginals. At the actual sample put
$$
 i=\log\frac{d\pi_E}{d\pi_E^0}(A,C),\qquad
 m_D=\min(T,\delta_D^{-1}),
$$
using $1/0=+\infty$. As another alternative to (2), it suffices to have, at each merge,
$$
                       i_+=o_{\mathbb P}(\log m_D).               \tag{6}
$$
For example $\mathbb E i=I(A;C\mid E)=o(\log m_D)$ implies this since $\mathbb E i_-\le1/e$ by $-x\log x\le 1/e$ on $[0,1]$. A bounded forward conditional mutual information suffices. Rare configurations can have arbitrarily high information under (6).

Here is an inequality that avoids any uniform integrability assumption on $i$. Write $S=-\log p(Z)$, $S_A=-\log p_A(Z)$, $S_C=-\log p_C(Z)$. Then
$$
                \mathbb E[e^{S-S_A-S_C-i}\mid E]\le1.             \tag{7}
$$
Indeed change the integration law of $(A,C)$ to $\pi_E^0$ and sum over labels. Dropping the factor $\mathbb P(Z=z\mid A,C,E)\le1$ leaves at most
$$
 \sum_{z:p(z)>0}
 \frac{\mathbb E[p_A(z)\mid E]\mathbb E[p_C(z)\mid E]}{p(z)}=1 .
$$
All the selected posterior probabilities are positive almost surely. Thus the upper tail of $S-S_A-S_C-i$ at $t>0$ is at most $e^{-t}$. In particular (6) passes $S=o_{\mathbb P}(\log m_D)$ from both children to their parent. In expectation (7) gives the simpler entropy inequality
$$
 H(Z\mid E)\le H(Z\mid A,E)+H(Z\mid C,E)+I(A;C\mid E).
$$

The conditional likelihood in (6) is an ordinary ratio of Wilson integrals. At fixed $E$, write $Z_E(a,c)$ for the integral over $M$ with $A=a,C=c$ and the actual exterior, including all factors depending on the parent. Write $Z_E(a),Z_E(c),Z_E$ for further integrations over the missing variables using product Haar. Then $i=\log[Z_E(A,C)Z_E/(Z_E(A)Z_E(C))]$. Factors depending only on $E$ cancel. This formula needs joint conditioning on the same exterior throughout.

### An alternative in the reverse direction

There is also a sufficient condition which passes the original complex reading through the cover directly. Write $P(dE,da,dc)=\mu_E(dE)\pi_E(da,dc)$ and $Q(dE,da,dc)=\mu_E(dE)\pi_E^0(da,dc)$, where $\mu_E$ is the actual exterior marginal. Assume at each merge that **$Q$ is contiguous to $P$**, meaning $P(B_D)\to0$ implies $Q(B_D)\to0$ for every sequence of events. It suffices, for example, to have bounded
$$
   D_{\rm KL}(Q\|P)=\mathbb E_E D_{\rm KL}(\pi_E^0\|\pi_E)
$$
since $Q(B)\log(1/P(B))\le D_{\rm KL}(Q\|P)+\log 2$. Equivalently to contiguity one can ask that the positive part of $-i$ be tight **under $Q$**. Indeed $Q(B)\le e^uP(B)+Q(-i>u)$, and $P(-i>u)\le e^{-u}$ proves necessity by taking a subsequence.

Let $|Y|\le1$ be any complex reading. Put $f=\mathbb E[Y\mid A,E]$, $g=\mathbb E[Y\mid C,E]$ and $h=\mathbb E[Y\mid E]$ in the true law. If both child prediction errors tend to zero in $L^2$, then $\mathbb E_P|f-g|^2\to0$. Boundedness and contiguity give $\mathbb E_Q|f-g|^2\to0$. By conditional independence under $Q$ and preservation of the two marginals,
$$
   \mathbb E_Q|f-g|^2=\mathbb E_P|f-h|^2+\mathbb E_P|g-h|^2 .
$$
Hence $\mathbb E|Y-h|^2\to0$ by the orthogonal decomposition through $f$. At the root this gives $\operatorname{Var}Y\to0$. For the nonzero time frequency below, the mean of $Y$ is zero, so this replaces the grid argument after (8). This criterion uses no quantitative rate of prediction at the leaves and applies to arbitrary bounded readings with vanishing leaf errors.

## 5. Why the nonzero time frequencies lose memory

Set $a_D=\sqrt{m_D}$. Then $a_D\to\infty$ and $a_D\delta_D\to0$. Take any fixed nonzero integer $k$ and the time Fourier projection
$$
 X=\frac1T\sum_{j=0}^{T-1}e^{-2\pi i kj/T}\tau_jF,\qquad
 Y=R_{a_D}X .
$$
The argument in this section only needs $|F|\le1$. The resolvent is a Markov average so $|Y|\le1$. It commutes with time translation. Thus $Y$ has a law invariant under rotation by $2\pi k/T$. The spectral inequality $x/(1+ax)^2\le1/(4a)$ gives $\langle Y,BY\rangle\le1/(4a_D)$. For a leaf with exterior $\mathcal E$, (1) on real and imaginary parts yields
$$
 \mathbb E|Y-\mathbb E[Y\mid\mathcal E]|^2
 \le (1+1/L)/(8a_D)+2\delta_D=O(m_D^{-1/2}).                      \tag{8}
$$

Partition the complex plane into squares of side $s=m_D^{-1/8}$ with a common offset. Let $Z$ be the cell containing $Y$. The possible labels are finite. Predict it at each leaf using the cell of the conditional expectation in (8). For a uniform random offset in $[0,s)^2$ the mean prediction error is at most $\sqrt2\,\mathbb E|Y-\mathbb E[Y\mid\mathcal E]|/s=O(m_D^{-1/8})$ by the union bound on the two coordinates. There is a single deterministic choice for which the sum of these errors over all leaves tends to zero.

Under (2) or (5), §3 implies that $-\log\mathbb P(Z)$ evaluated at the sampled label is tight at the root. Under (6) the same quantity is $o_{\mathbb P}(\log m_D)$ by (7), since at each leaf a correct prediction with probability tending to one suffices as in §3.

On the other hand the orbit of every point of modulus at least $\rho>0$ under the rotation has $N=T/\gcd(|k|,T)$ equally spaced points. If one lies in a given cell, every other orbit point in the cell has chord distance at most $\sqrt2 s$ from it. For circular index distance $j\le N/2$ the chord distance is at least $4\rho j/N$. The fraction of the orbit in the cell is therefore at most $1/N+\sqrt2 s/(2\rho)$. Averaging rotations gives this same upper bound on the probability of each cell wholly outside radius $\rho$. Whenever $|Y|\ge2\rho$, its cell has this property eventually. Since $N\ge T/|k|$, on this event the negative log probability of the realized label is at least
$$
                   \tfrac18\log m_D-O_{\rho,k}(1).
$$
This contradicts the root estimate unless $\mathbb P(|Y|\ge2\rho)\to0$. By boundedness $\|R_{a_D}X\|_2\to0$.

## 6. Smoothing and its removal

No continuity of the original readings under a one-tick shift is needed. For $0<2\epsilon<d$ put $s_0=\lfloor\epsilon D\rfloor$ and
$$
              F_\epsilon=\frac1{2s_0+1}\sum_{j=-s_0}^{s_0}\tau_j F .
$$
Its frequency-zero component vanishes by the hypothesis of (3). For $0<|k|\le T/2$ this averaging has multiplier bounded in modulus by $T/[2(2s_0+1)|k|]$ by the geometric sum. Since $T/D$ is bounded at fixed physical volume, the $L^2$ norm of the part at $|k|>K$ is at most $C_\epsilon/K$ by orthogonality. The same bound holds after applying $R_{a_D}$. Apply §5 to the finitely many remaining modes, then send $K$ to infinity to obtain
$$
                 \langle F_\epsilon,R_{a_D}F_\epsilon\rangle\to0 .
$$
This diagonal choice of stochastic lag suffices in [typical patch (6)–(7)](WILSON_TYPICAL_PATCH.md#3-a-finite-upper-bound-on-the-surviving-signal). Indeed the additive error there is $O(a_D\delta_D)=o(1)$, and for fixed $r$ and $j=\lfloor rL^2\rfloor$ the sweep error is $O_r(a_D^{-1/2})$. The rest of its ordered limits are unchanged. Thus (3) holds for the smoothed reading with $d$ reduced to $d-2\epsilon$ and $\|F_\epsilon\|_2\le\|F\|_2$.

Finally let $C_F(t+h)$ denote the reflected pairing of the unsmoothed slabs when the two free distances are $t+h,t-h$. This is convex in $h$ for $|h|<t$ by the positive transfer expansion, a sum of nonnegative coefficients times real exponentials in $h$. In fact each term is proportional to $|A_{ij}|^2\lambda_i^{t+h}\lambda_j^{t-h}$ where $A$ is the slab insertion. Zero eigenvalues can be omitted. Translation covariance and reversal under reflection make the smoothed pairing the average of $C_F(t-i-j)$ over $-s_0\le i,j\le s_0$, with the sign immaterial. It is at least $C_F(t)\ge0$ by symmetry of the shifts and convexity. Letting $\epsilon\downarrow0$ proves (3).

The argument does not remove the frequency-zero obstruction for general observables. It also leaves open the two physical-scale estimates. The [smaller-box information bounds](WILSON_JOINT_CUT.md#1-result-and-scope) have a different range and do not establish (6) for these conditional records.

## 7. A necessary condition at the corners of the weighted patch

The product of four endpoint factors in (1) is extremely small near a corner, down to the floor $1/L$. This forces a condition on local Wilson correlations and leads to a direct counterexample to (1) for relatively small patches at large $b$. Neither result disproves (1) for $L$ comparable to an exponentially growing physical scale. These obstructions do not apply to unweighted conditional block variances.

For a set of links $I$ let $\mathcal F_m$ be generated by the links at distance at least $m$ from $I$, measuring minimum periodic $\ell^\infty$ distance between endpoints. Suppose $m\ge200$, all endpoints of $I$ lie in $[m+1,r]^4$ in patch coordinates and $r+m\le L/2$. Let $\mathcal E$ denote the exterior of this patch, so $\mathcal E\subset\mathcal F_m$. For every real $|F|\le1$ on $I$, (1) implies
$$
 \boxed{\quad
 \|\mathbb E[F\mid\mathcal F_m]-\mathbb E[F\mid\mathcal E]\|_1
 \le C\left(\frac{r^2}{mL}+\frac{\sqrt L}{m}+\delta_D^{1/4}\right).
 \quad}                                                         \tag{9}
$$
Thus if $r=O(m)$ and $\sqrt L\ll m\ll L$, learning the entire annulus in addition to the exterior asymptotically cannot improve prediction of any one bounded test in this norm.

Color the cofacial graph of links using at most 19 colors by its maximum degree 18. Sweep all links once color by color and write $S$ for the sweep and $P=S^*S$. This is a different order from the one used for (3). The [arbitrary-order sweep estimate](WILSON_PATCH_GAP.md#3-converting-a-four-dimensional-rate-to-a-transfer-gap) gives
$$
          \langle Sh,HSh\rangle\le324\langle h,(I-P)h\rangle .
$$
Take $k=\lfloor m/100\rfloor$ and $p(x)=(U_{k-1}(\sqrt{x})/k)^2$ with $U$ the second-kind Chebyshev polynomial. This is a polynomial of degree $k-1$. On $[0,1]$ it satisfies
$$
      p(1)=1,\qquad 0\le p\le1,\qquad (1-x)p(x)^2\le1/k^2
$$
by the sine formula. Hence $h=S p(P)F$ has $\|h\|_2\le1$ and $\langle h,Hh\rangle\le324/k^2$. Each color extends the set of endpoints by at most one lattice unit since no two links of that color share a plaquette. Every intermediate support in this polynomial stays within $38k<m/2$ of the starting endpoints. If $G$ is measurable in $\mathcal F_m$, then $\mathbb E hG=\mathbb E FG$ for bounded $G$. At each projection, either the current function or $G$ is fixed, and the sum of the polynomial coefficients is one.

Take $K=G-\mathbb E[G\mid\mathcal E]$ with $|G|\le1$. Then $|K|\le2$ and $\|K\|_2\le1$. Clip $h$ to $[-M,M]$, obtaining $h_M$. Its $L^1$ error is at most $1/M$ and clipping decreases each heat-bath energy by the two-copy formula for variance. On the support of $h$ the weights are at most $(8r/L)^4+1/L$, using $f(t)\le4t$. By (1) and Cauchy–Schwarz,
$$
 |\mathbb E FK|\le \frac2M+
 \left(\frac{162 L^2}{k^2}\big[(8r/L)^4+1/L\big]+M^2\delta_D\right)^{1/2}.
$$
Use $M=\delta_D^{-1/4}$ or let $M\to\infty$ for zero error. Duality over $G$ proves (9).

For $I$ contained in a cube of side $m$ one can move the corner and apply (9) at each dyadic distance $u=m,2m,\ldots\le R$, for $m\le R\le L/16$. Place the smallest endpoint coordinate along each axis at $2u+1$, so $r\le3u+1$ and $\mathcal E\subset\mathcal F_{2u}$. Conditioning the difference in (9) further and subtracting gives the comparison for $\mathcal F_u$ and $\mathcal F_{2u}$ at twice the cost. Use a shorter last step if necessary. Consequently
$$
 \|\mathbb E[F\mid\mathcal F_m]-\mathbb E[F\mid\mathcal F_R]\|_1
 \le C\left(\frac R L+\frac{\sqrt L}{m}+
                         (1+\log(R/m))\delta_D^{1/4}\right).       \tag{10}
$$

## 8. A Wilson counterexample when the patch is small compared with the coupling

Here $b$ multiplies the price $1-\operatorname{Re}U_f$ of each plaquette. On ordinary rectangular Wilson tori with minimum side $n\ge2L+4$ assume
$$
             L\to\infty,\qquad b/L^3\to\infty,\qquad
                           \log b=O(n).                           \tag{11}
$$
There are **gauge-invariant** readings $|F|\le1$ for which
$$
       \liminf\mathbb E\operatorname{Var}(F\mid\mathcal E)>0,
       \qquad L^2\langle F,H_z F\rangle\to0 .                      \tag{12}
$$
This disproves (1) on (11), even replacing $1/2$ by any fixed constant. It also disproves the [uniform all-boundary patch test](WILSON_PATCH_GAP.md#1-a-concrete-sufficient-inequality) for any growing $L$ with $b/L^3\to\infty$. For the uniform test one can always choose the surrounding torus large enough for the last condition of (11), then integrate the purported conditional inequality. The proof uses the original Wilson law, with no assumption about its continuum limit.

### Construction and geometry

We use
$$
                 \||U_f-1|\|_4\le C b^{-1/2}                      \tag{13}
$$
for every face, with quaternion chord norm. This follows from the [marked-cell estimate](WILSON_MARKED_RECTANGLES.md#2-moment-on-a-rectangular-torus) with second moment of the price, since $|U_f-1|^2=2(1-\operatorname{Re}U_f)$. Its rectangular argument works for unequal periods of minimum $n$. The disseminated weight is $1/V$ with $V$ the actual volume. The open chains retain $3V(1-1/l)$ crossing faces along an axis of length $l\ge n$ against $3V+1$ non-tree links in the lower bound. Thus the log moment is $O(1+(\log b)/n)$.

Choose
$$
 m=\left\lfloor\sqrt L\,\min\{L^{1/4},(b/L^3)^{1/8}\}\right\rfloor .
$$
Then $m/\sqrt L\to\infty$, $m\le L^{3/4}$ and $m^6/b\to0$. Use a closed $m$-step cube with its lower corner at $(1,1,1,1)$ of the patch, writing that corner as $0$ in cube coordinates. On the positive links use a real one-form $\psi$ supported well inside the cube, with $\phi=d\psi$ its signed plaquette sum. Take
$$
 \sum_f\phi_f^2=1,\quad
 \|\psi\|_\infty\le C/m,\quad \|\phi\|_\infty\le C/m^2,\quad
                         \|d^*\phi\|_\infty\le C/m^3 .             \tag{14}
$$
For example use only direction 1, with value $m^{-1}a(x/m)$ at the base $x$ for a smooth compactly supported $a$ in $(0,1)^4$ with $\partial_2 a$ nonzero somewhere. The first and second difference bounds follow by differentiation and the squared curl norm converges to a positive integral before normalization. Extend by zero outside the cube. Use the ordered coordinate tree from the lower corner, direction 1 first. All its direction-1 edges lie on the initial axis, so $\psi$ vanishes on this tree.

For each positively oriented face $f$ with base $x$, form a path from the corner to $x$ via the points $\lfloor jx/m\rfloor$, $0\le j\le m$, with coordinates rounded down and any simultaneous increments taken in increasing axis order. Write $T_f$ for its product, $P_f$ for the plaquette based at $x$ and
$$
        X=\sqrt b\sum_f\phi_f\,\operatorname{Im}(T_f P_f T_f^{-1})
           \ \in\mathbb R^3,\qquad F=\cos|X| .                    \tag{15}
$$
The sum uses faces in the cube. The paths are not required to follow the tree. The norm removes simultaneous root conjugation.

Let $N_e$ count paths using a given link, counting all faces in the cube. At stage $j\to j+1$, the count $N_{e,j}$ for a specified link is at most $C(m/(j+1))^4$, since the rounded stage point must be within one step of an endpoint. This includes $j=0$ by counting all faces. Also $\sum_e N_{e,j}\le C m^4$ by the maximum of four increments per stage. The triangle inequality gives
$$
          \|N\|_{\ell^2}\le\sum_{j=0}^{m-1}\|N_{\cdot,j}\|_{\ell^2}
                       \le C\sum_{j=0}^{m-1}m^4/(j+1)^2\le C m^4. \tag{16}
$$

Gauge the coordinate tree to identity with root frame unchanged. In this frame each cube link $u_e$ satisfies $\||u_e-1|\|_4\le C m/\sqrt b$. Indeed the coordinate paths to its two ends are related after appending the link by at most $4m$ elementary interchanges. Telescope, use bi-invariance of chord and apply (13). Each path product in this frame is therefore within $Cm^2/\sqrt b$ of identity in $L^4$.

### Energy in the original link heat bath

Resample a single raw link $e$ at stationarity. Use the **old** tree transformation on both configurations, so even when a tree edge changes, only $u_e$ changes in this common frame. Write $\Delta=u'_e-u_e$. Then $\||\Delta|\|_4\le C/\sqrt b$ by using any incident plaquette. Its change has exactly this chord length and both endpoint laws obey (13).

First keep the transports in (15) fixed and change the plaquette products. For a face containing $e$, the changed factor gives $\Delta$ or $\overline{\Delta}$, multiplied by the other three links and conjugated by the path. Thus its imaginary part differs from the incidence sign times $\operatorname{Im}\Delta$ by at most
$$
            C|\Delta|\left(|T_f-1|+\sum_{e'\in f,\ e'\ne e}|u_{e'}-1|\right)
$$
in the common frame. The leading term after summation uses $d^*\phi$, and the error uses at most six incidences. Next change the transports. Each affected path changes by at most $|\Delta|$ and the resulting rotation costs at most $2|\Delta||P'_f-1|$. By (13), (14) and Hölder the resulting increment satisfies
$$
        \||X'-X|\|_2
        \le C\left(m^{-3}+b^{-1/2}+\frac{N_e}{m^2\sqrt b}\right).
$$
Outside the cube it vanishes. Since $\cos|\cdot|$ is 1-Lipschitz, squaring and summing by (16) gives
$$
                 \langle F,H F\rangle\le C(m^{-2}+m^4/b).
$$
All cube weights are at most $C[(m/L)^4+1/L]\le C/L$. Hence $L^2\langle F,H_z F\rangle\le C L(m^{-2}+m^4/b)\to0$.

### A shift that keeps a positive conditional variance

For a fixed unit imaginary quaternion $u$, multiply each cube link in the coordinate-tree frame on the left by $\exp(\pm u\psi_e/\sqrt b)$ and undo the frame. These two transformations preserve product Haar and are inverses. Indeed they leave all tree links fixed and, conditional on those links, apply fixed translations to the others. They preserve the patch exterior. Denote images by superscripts $+$ and $-$.

In this frame every changed plaquette satisfies
$$
 \big\||P_f^\pm-P_f\mp u\phi_f/\sqrt b|\big\|_2\le C/b,\qquad
 |P_f^++P_f^--2P_f|\le C/(m^2 b).                                 \tag{17}
$$
For the first bound expand the four translated factors. Replacing the original link factors by identity in the first-order term costs at most $C/(m\sqrt b)$ times the sum of their distances from identity, hence $O(1/b)$ in $L^2$. The uniform second-order remainder proves the other bound. All affected faces are inside the cube. Also $|T_f^\pm-T_f|\le C/\sqrt b$ by path length. Conjugation of the leading increment in (17) costs at most $C|\phi_f||T_f-1|/\sqrt b$ and changing the path costs at most $C|P_f^\pm-1|/\sqrt b$. Both are $O(1/b)$ in $L^2$ by the old-frame estimates and (17). Thus
$$
               \big\||X^\pm-X\mp u|\big\|_2\le C m^2/\sqrt b=o(1) . \tag{18}
$$

Write $\mu$ for the Wilson law, $\mu^\pm$ for the image laws and $S$ for the sum of plaquette prices in this paragraph. Haar preservation gives
$$
 D_{\rm KL}(\mu^+\|\mu)+D_{\rm KL}(\mu^-\|\mu)
   = b\,\mathbb E[S^++S^--2S]
   \le C(1+m^4/b+m^2/\sqrt b).                                    \tag{19}
$$
Indeed expand each squared chord about $P_f-1$. The two squared increments use the first bound in (17) and $\sum_f\phi_f^2=1$. The cross term uses (13) and the second bound in (17). Each divergence separately is nonnegative. All bounds are uniform in $u$.

Suppose the averaged conditional variance tended to zero along a subsequence. Then $F$ differs from the exterior predictor $h=\mathbb E[F\mid\mathcal E]$ by $o(1)$ in probability. This is also true under the image law, uniformly in $u$, since any event of probability $0<p<1$ has image probability at most $(D_{\rm KL}+\log2)/\log(1/p)$ by binary relative entropy. As $h$ is unchanged by the shift, boundedness and (18) give
$$
             \mathbb E\big(\cos|X+u|-\cos|X|\big)^2\to0
$$
uniformly in $u$. This is impossible. Averaging the squared difference over the unit two-sphere at any fixed $|X|=a$ gives
$$
            \tfrac12\int_{-1}^1
             \big(\cos\sqrt{a^2+1+2at}-\cos a\big)^2\,dt .
$$
It is continuous and strictly positive including at zero. For large $a$ replace the square root by $a+t+O(1/a)$ uniformly. The resulting leading integral has a positive minimum over $a$ modulo $2\pi$, since cosine is constant on no interval. This proves (12).

## 9. A consequence at small physical distances under a separate information bound

Return to the physical scales of §1. Fix $0<\rho<1/200$. Use $U_\rho$ for all links in the centered cube of radius $\lfloor\rho L\rfloor$, and $W_\rho$ for all links with both endpoints outside the concentric cube of twice that radius. Suppose that for every such fixed $\rho$ the positive part of
$$
             i_\rho=\log\frac{d\mu_{U_\rho,W_\rho}}
                                 {d(\mu_{U_\rho}\otimes\mu_{W_\rho})}
$$
is tight in probability under the joint law as $D\to\infty$. This assumption concerns a different geometry from §1. For example a bounded mutual information at each fixed $\rho$ suffices. One can reveal the exterior in four successive steps by applying the coordinate restrictions of the outer cube one at a time and recording the links newly outside. The likelihood ratio factors by the probability chain rule, so tight positive parts for the four conditional log likelihoods with $U_\rho$ suffice as well.

Under this assumption and (1), take $m=\lfloor\epsilon L\rfloor$, $F=(X-\tau_h X)/2$, $|X|\le1$ real, $0<h\le m$. Suppose the union $I$ of the two supports fits in a cube of side $m$. Then
$$
       \lim_{\epsilon\downarrow0}\limsup_D
                 \sup_{F}\|\mathbb E[F\mid\mathcal F_m]\|_1=0 .    \tag{20}
$$
In particular no bounded receiver at distance $m$ can retain a fixed pairing with such differences. This is a necessary consequence under the extra information bound. It is not an unconditional statement about the physical Wilson theory.

To prove it, take $\epsilon$ small relative to $\rho$. Place $N$ translates $F_j$ of $F$ inside $U_\rho$ by time shifts spaced $4m$ apart, with $N\asymp\rho L/m$ and total span at most $\rho L$. Use a common initial translation into the center. Their Gram matrix has bounded operator norm. Indeed let $w\le m$ be the width of the slab of $X$, $K$ the positive transfer and $A$ its insertion for $X$. For $w<t<T-w$ the unreflected pairing is
$$
 \mathbb E[X\tau_t X]=
      \frac1{Z_T}\sum_{a,b} A_{ab}A_{ba}
                       \lambda_a^{t-w}\lambda_b^{T-w-t}
$$
up to interchanging $a,b$, in a real eigenbasis. The [touching trace](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) for the two possible reflections and $|X|\le1$ give
$$
 \sum_{a,b}|A_{ab}A_{ba}|
      (\lambda_a^{T-2w}+\lambda_b^{T-2w})\le2Z_T
$$
by Cauchy–Schwarz. With both gaps at least $r>0$ the second derivative of each exponential term is bounded by $C/r^2$ times the sum of the two endpoint powers. Indeed factor out the larger endpoint power and use $y^2 e^{-ry}\le C/r^2$ at $y=|\log(\lambda_a/\lambda_b)|$. Null entries disappear for positive gaps. For $t=4m|j-k|$, $j\ne k$, throughout $[t-h,t+h]$ both gaps are at least $2m|j-k|$. The second difference thus gives $|\mathbb E F_jF_k|\le C/|j-k|^2$. This proves the Gram bound by row summation.

Set $g_j=\mathbb E[F_j\mid W_\rho]$ and $Z=N^{-1}\sum_j F_j g_j$. Under the product of the marginals, $\mathbb E_0 Z^2\le C/N$ by the Gram bound, whereas under the joint law $\mathbb E Z=N^{-1}\sum_j\|g_j\|_2^2$. Since $|Z|\le1$, for any $a>0$,
$$
       \frac1N\sum_j\|g_j\|_2^2\le
             \mathbb P(i_\rho>a)+C\sqrt{e^a/N}.
$$
Apply (10) separately to each translate with $R=\lceil4\rho L\rceil$. Its $\mathcal F_R$ is contained in the information of $W_\rho$, hence its predictor has $L^1$ norm at most $\|g_j\|_2$. Average over $j$. By stationarity all the $\mathcal F_m$ predictor norms are identical. Take the cutoff limit superior, then $\epsilon\downarrow0$, then $a\to\infty$ at fixed $\rho$. The only remaining cost is $C\rho$. Sending $\rho$ to zero proves (20).

The proof of §§2–5 also applies to other translation-invariant reversible Markov generators when their resolvents satisfy the leaf estimate (8), or a bound of order $m_D^{-c}$ for some $c>0$ with grid side adjusted accordingly. It only uses the leaf estimate, translation covariance, and preservation of the unit ball by the resolvent. The propagation and sweep estimates in §6 are specific to the chosen dynamics and must be supplied separately for any replacement.
