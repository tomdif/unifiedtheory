# Testing three uncentered readings with ordinary partition functions

31 December 2026, New York · Analytic implication for review · [Three readings](WILSON_THREE_READINGS.md) · [Slab convention and extraction](WILSON_SHIFT_CELLS.md#2-audit-of-the-continuum-inputs) · [Prior thermal marks](WILSON_THERMAL_MARKS.md)

## 1. A sufficient test on the measurement box

Keep the spatial box of the ordinary four-dimensional Wilson law at physical side $P$ and $D$ ticks per physical unit. Write $\mathcal Z(s)$ for its ordinary partition function at time period $sD$ ticks. Keep the **same** bare coefficient, all sectors and normalization per site when changing the period. Let $Q$ denote the transfer for $D$ ticks divided by its Perron eigenvalue, $Q_{ii}=e^{-E_i}$ on its positive spectrum, and write
$$
 z(s)=\operatorname{Tr} Q^s,\qquad p_i=e^{-PE_i}/z(P).
$$
Suppose the exact reflected transfer representation and the fixed, separated, uncentered word bounds of §2 hold. Fix $m>0$. The following test implies the three-reading comparison with $q=e^{-m}$ for every such word and **every fixed** reading time $n\ge0$ in the limit.

On common cofinal boxes suppose there are positive integers $L=o(P)$ and positive real numbers $d$ such that
$$
 \boxed{\displaystyle
 \sum_{k=0}^{2L}(-1)^k {2L\choose k} d^k
            \frac{\mathcal Z(P+k)}{\mathcal Z(P)}
                    \le \exp(-mP+o(P)).}                              \tag{1}
$$
The ordered quantifier is arbitrarily large retained $P$ and then arbitrarily late retained meshes at each such $P$. The errors divided by $P$ must tend to zero on the witnessing boxes. The number $d$ can be fitted from the partition values. The test is invariant under any scalar transfer normalization when $d$ is adjusted. In particular the only values used are ordinary positive partitions between time lengths $P$ and $P+o(P)$.

For $L=1$ the minimum over $d$ equals
$$
  1-\frac{\mathcal Z(P+1)^2}{\mathcal Z(P)\mathcal Z(P+2)}.           \tag{2}
$$
When the cuts fit, the subtracted fraction is the squared Hellinger affinity of the laws of two opposite complete cuts in the $P$ and $P+2$ rings. Indeed their density square roots are the nonnegative kernels $Q^{P/2}/\sqrt{z(P)}$ and $Q^{(P+2)/2}/\sqrt{z(P+2)}$. The pressure identity needs no even-period condition.

Growing $L$ is important. It accommodates polynomially split states of unbounded multiplicity that fail the degree-one test. The argument uses neither a lower bound on $p_0$ nor an estimate of the mean of a marked insertion. Section 4 gives a version accepting several separated groups of levels.

Section 6 gives a second test using shorter rings with a polynomial accuracy target and a stronger word bound.

**Open input.** No estimate giving (1) on the actual refining Wilson family is proved here. It is an exponentially accurate finite difference. An error bound on each separate pressure that is merely small on a macroscopic scale cannot justify it. The calculation is on paper.

## 2. A finite bound for the positive sign region

For a fixed uncentered word let $F$ be its marked slab of integer physical width $W$ with strict free collars, normalized in the same units as $Q^W$. For the ordinary reflection pair at additional physical delay $n$, use
$$
 C_P(n)=\frac{\operatorname{Tr}(Q^{P-2W-n}F^*Q^n F)}{z(P)}
       =\sum_{ij}x_{ij}e^{-n\Delta_{ij}},\qquad
 x_{ij}=p_j e^{2WE_j}|F_{ij}|^2,\quad \Delta_{ij}=E_i-E_j .           \tag{3}
$$
The collars discard zero modes, including at $n=0$. Require $P>2W+n+2$. At fixed mesh this is the transfer gluing formula for the marked slab, its reflected conjugate and the two free arcs. It also holds for finite sums of words in the same slab. We take the identification with the desired physical words and convergence of these fixed readings as inputs.

For a fixed integer $r>1$, $P>2Wr$, put $\theta=1-1/r$ and
$$
 U_r^r=\frac{\operatorname{Tr}(Q^{P-2Wr}(F^*F)^r)}{z(P)},\qquad
 V_r^r=\frac{\operatorname{Tr}(Q^{P-2Wr}(FF^*)^r)}{z(P)} .
$$
These are ordinary repeated uncentered patterns, with the long free arc outside a compact pattern. We use $U_r,V_r=O_{F,r}(1)$ for each fixed $r$. This follows from the fixed separated pattern bounds whenever the marked trace representation is available for those patterns. Indeed the $2r$ copies occupy fixed width $2Wr$, their collars keep the letters separated across every join, and expanding a fixed linear combination creates only finitely many such patterns. There is no uniformity requirement as $r$ increases.

For any source set $S$ and target set $T$, the following finite inequalities hold.
$$
 \sum_{j\in S,i} x_{ij}\le U_r p(S)^\theta,\qquad
 \sum_{\substack{i\in T,j\\0\le\Delta_{ij}\le b}} x_{ij}
                \le e^{(P-2W)b} V_r p(T)^\theta .                   \tag{4}
$$
For the first, apply Hölder under $p$ to $e^{2WE_j}(F^*F)_{jj}$. Scalar spectral Jensen gives $(F^*F)_{jj}^r\le ((F^*F)^r)_{jj}$. For the second use
$$
 p_j e^{2WE_j}=p_i e^{2WE_i}e^{(P-2W)\Delta_{ij}}
$$
and repeat the first bound with $F^*$. In particular $C_P(0)\le U_r$. The same estimates apply to countably many states by nonnegative summation. Related deletion estimates with spatial labels appear in [the momentum cell proof](WILSON_SHIFT_CELLS.md).

Put $D_P(n)=C_P(n)-C_P(n+1)$. For any $0<a<b<m$ suppose every pair with $a\le\Delta_{ij}\le b$ has $j\in S$ or $i\in T$. Then
$$
 D_P(n+1)-qD_P(n)
 \le \max\{a,m-b\}\,C_P(0)
       +U_r p(S)^\theta+e^{(P-2W)b}V_r p(T)^\theta .                \tag{5}
$$
Indeed its summand is $x_{ij}e^{-n\Delta}(1-e^{-\Delta})(e^{-\Delta}-q)$. The terms outside $0<\Delta<m$ are nonpositive, including **all** reverse transitions. In the remaining band the factor after $x_{ij}$ is bounded by one. Below $a$ it is at most $a$ and above $b$ it is at most $m-b$. The finite traces at the three delays justify absolute summability. This argument needs no symmetry of the entries of $F$.

In particular one can take different exceptional sets with $p(S)=o(1)$ and $p(T)\le e^{-mP+o(P)}$. For fixed $a,b$ choose a **fixed** integer $r$ large enough that $b<m\theta$. After the ordered limits the last two terms vanish. Send $a$ down to zero and $b$ up to $m$. The endpoint term uses the same bounded $C_P(0)$ for every $r$. If only one moment order $r$ is available, the same proof gives mass parameter $m(1-1/r)$ in place of $m$.

## 3. Obtaining the exceptional sets from (1)

Let $\ell$ be the Perron eigenvalue of the unnormalized one-unit transfer and put $c=d\ell$. The left side of (1) is exactly
$$
 M_L=\sum_i p_i(1-c e^{-E_i})^{2L}
       =z(P)^{-1}\|Q^{P/2}(I-cQ)^L\|_{\rm HS}^2 .                  \tag{6}
$$
In particular it is nonnegative despite the signs. For any $0<\delta<a/2$ let
$$
 S=T=\{i:|E_i-\log c|\ge\delta\}.
$$
Two good energies differ by less than $a$. On $S$, $|1-ce^{-E_i}|\ge1-e^{-\delta}$. Thus
$$
 p(S)\le (1-e^{-\delta})^{-2L}M_L\le e^{-mP+o(P)}
$$
for each fixed $\delta$. This proves the test by (5). No condition is imposed on the energy difference of two good levels beyond the shrinking physical tolerance available by taking $\delta$ arbitrarily small. In particular their splitting times the period need not tend to zero.

If the retained limits of (3) are precisely the readings of a total family for the half-unit heat contraction, [the three-reading theorem](WILSON_THREE_READINGS.md) excludes energies in $(0,m)$. This step permits stationary multiplicity. Passing to a selected phase still uses the approximation or compression and simple-vacuum inputs there. Neither the choice of $L$ nor the change of time period in (1) shifts the fixed delay $n$ in the readings.

## 4. Several groups of energies

In (1) one can replace the polynomial $(1-dx)^L$ by
$$
 f(x)=\prod_{h=1}^K (1-d_hx)^{L_h},\qquad
 d_h>0,\quad \sum_h L_h=o(P),\quad
 |\log d_h-\log d_k|\ge m\quad(h\ne k).
$$
Use the coefficients of $f(x)^2$ in the partition sum. The logarithms of $c_h=d_h\ell$ inherit the same separations. Fix $\delta<\min(a,m-b)/2$. Outside the union of the open intervals of radius $\delta$ about these logarithms, the square is bounded below by $(1-e^{-\delta})^{2\sum_h L_h}$. Two inside energies either differ by less than $a$ or by more than $b$. The identical proof applies. This form tests the forbidden differences directly, allowing separated groups without requiring that only the first group carry thermal probability.

## 5. A control showing why the degree matters

Take $N=\lceil e^{\sqrt P}\rceil$, let $\Pi_j$ be averaging on $j$ points and take the positive symmetric stochastic transfer
$$
 Q_P=(\Pi_N+e^{-1/P}(I-\Pi_N))\otimes
       (\Pi_2+e^{-m}(I-\Pi_2)).
$$
This is an abstract test of the inequalities. Its two energy contributions are independent under the thermal state. The first is $0$ or $1/P$ with probabilities proportional to $1,(N-1)e^{-1}$. The second is $0$ or $m$ with probabilities proportional to $1,e^{-mP}$. Hence $z(P)\sim N/e$ and the probability of a fixed Perron vector tends to zero. For $c=1$,
$$
 M_L\le P^{-2L}+e^{-mP}.
$$
Choosing $L=\lceil mP/(2\log P)\rceil$ proves (1). Yet the optimal degree-one error (2) is at least a constant times $1/(NP^2)$. Indeed it is $\operatorname{Var}_p(e^{-E})/\mathbf E_p e^{-2E}$, and conditioning on the second energy being zero gives that lower bound by the first Bernoulli variance.

For an instantaneous insertion $F=I\otimes\operatorname{diag}(1,-1)+uI$, $u$ real, the reflected pair is
$$
 C_P(n)=u^2+\frac{e^{-mn}+e^{-m(P-n)}}{1+e^{-mP}}.
$$
In the limit the comparison holds at equality for $q=e^{-m}$. Thus even arbitrary stationary means are compatible with the sharp rate. This example does not have the Wilson spatial action and supplies no evidence about the magnitude of the Wilson finite difference.

## 6. A shorter-ring test requiring only polynomial accuracy

There is a different way to use (4) when the stronger [short slab Schatten estimate (4)](WILSON_RAY_STAGGER.md#2-two-norm-estimates) holds for the uncentered words. Specifically assume, with fixed $W>0$ chosen large enough for padding,
$$
       \|F\|_{P/W}\le B_F z(P)^{W/P} .                               \tag{7}
$$
Here and below the subscript is the Schatten exponent and $B_F$ is bounded on the ordered witnesses. This is a separate input from boundedness of each fixed repeated pattern. One route uses the ordinary repeated-letter bound and padding from the cited estimate. We need no parity projector or staggered products.

Choose integral physical times $t\to\infty$ with $P-t\to\infty$, and a **fixed** positive integer $d_0$. All values in the following test are ordinary uncentered partitions on the same spatial cube at the same coefficient. Remove a fitted linear term by setting
$$
 A=\left(\frac{\mathcal Z(2P)}{\mathcal Z(P)}\right)^{1/P},
 \qquad Y(s)=A^{-s}\mathcal Z(s).
$$
In particular $Y(P)=\mathcal Z(P)^2/\mathcal Z(2P)=1/\sum_i p_i^2$ is the effective number of thermal states. A sufficient estimate for the same conclusion at $q=e^{-m}$ is
$$
 \boxed{\displaystyle
 J=\frac{\sum_{k=0}^{2d_0}(-1)^k{2d_0\choose k}Y(t+k)}
          {Y(P)}
     \ \le\ e^{-mt+o(t)} .}                                          \tag{8}
$$
In particular at $t\sim\alpha\log P$, a bound $J\le P^{-\gamma+o(1)}$ gives $m=\gamma/\alpha$. At $d_0=1$ this uses five partitions, including the two normalizing clocks. The polynomial accuracy is for the **normalized difference** $J$. Obtaining it from separate estimates can still require high relative precision.

To prove this put $\widehat E_i=E_i+\log(A/\ell)$, so $Y(s)=\sum_i e^{-s\widehat E_i}$. The fitted energies may be negative, a point essential to the normalization. We have
$$
 p_j=e^{-P\widehat E_j}/Y(P),\qquad
 \sum_j p_j e^{-P\widehat E_j}=1,\qquad
 J=Y(P)^{-1}\sum_i e^{-t\widehat E_i}(1-e^{-\widehat E_i})^{2d_0}.
$$
Fix $0<a<b<m$ and $0<\eta<m-b$. For any $\delta>0$ with $b+\delta<m-\eta$, discard the source labels outside
$$
              -\eta t/P\le\widehat E_j\le\delta .
$$
The discarded probability is at most
$$
       e^{-\eta t}
       +\frac{J e^{-(P-t)\delta}}{(1-e^{-\delta})^{2d_0}}=o(1) .
$$
The negative tail uses the exact normalization at $2P$, the positive tail uses (8). By (4) this costs $o(1)$ in total mark weight. For retained sources, any transition with $a\le\Delta_{ij}\le b$ lands in the target space
$$
       I=\{i:a/2\le\widehat E_i\le b+\delta\},
$$
provided we also choose $\eta<a/2$. Its rank obeys
$$
 \frac{|I|}{Y(P)}\le
         \frac{e^{(b+\delta)t}J}{(1-e^{-a/2})^{2d_0}} .                \tag{9}
$$
Only this **relative** rank matters.

Indeed let $F'=z(P)^{-W/P}F$ and $\sigma=1-2W/P$. Then $x_{ij}=p_j^\sigma |F'_{ij}|^2$ exactly. For retained sources $p_j\le e^{\eta t}/Y(P)$. With $P_I$ the spectral projection onto $I$, Schatten Hölder and (7) give
$$
 \sum_{i\in I,\,j\ {\rm retained}}x_{ij}
 \le\left(\frac{e^{\eta t}}{Y(P)}\right)^\sigma \|P_I F'\|_2^2
 \le B_F^2\left(\frac{e^{\eta t}|I|}{Y(P)}\right)^\sigma=o(1).
$$
Here $1/2=\sigma/2+W/P$. The last step is (9) with $\eta+b+\delta<m$. The source deletion also follows from (7) alone, since
$\|F'\operatorname{diag}(\mathbf1_S p^{\sigma/2})\|_2^2\le B_F^2 p(S)^\sigma$.
Consequently the entire interior band in (5) costs $o(1)$. Again the endpoints cost at most $\max(a,m-b)C_P(0)$, with $C_P(0)\le B_F^2$ by the same inequality. This proves (8) as a sufficient test.

For the example of §5, $\log(A/\ell)=O(1/P)$ and $Y(P)$ is of order $N$. At $t\sim\alpha\log P$ the first pair of levels contributes $O(P^{-2d_0})$ to $J$, the second contributes $O(e^{-mt})$. Thus for $2d_0\ge\alpha m$ the new test succeeds although even the shorter Perron-normalized heat trace grows faster than every polynomial. The marked matrices in that example can be padded to any fixed $W$ by free powers. They satisfy (7) by Hölder and their bounded insertion norm.

This reduction still lacks the upper estimate (8) for the Wilson action. Positivity supplies the lower bound zero. An estimate of the unmodified short trace that grows polynomially with unspecified power does not by itself give the required polynomial *decay* of $J$.
