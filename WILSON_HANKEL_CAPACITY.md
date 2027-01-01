# A rank test for the positive energy edge

27 December 2026 (New York) · Proof for review · [Local moments](WILSON_LOCAL_EVENT_SPECTRUM.md) · [One raw box](WILSON_DIAGONAL_FREQUENCY.md) · [Recurrence criterion](WILSON_JACOBI_LIMIT.md)

## 1. A test using absolute error

Let $s_j$ be moments of a finite positive measure $\mu$ on $[0,1]$, in $x=e^{-\ell E}$ for physical time $\ell>0$. Write $g$ for the unselected positive spectral edge and $r=e^{-\ell g}$, so $r=0$ for an empty positive spectrum. Use one of the following sequences under the reconstruction hypotheses of its source.

* The [strict continuum moments](WILSON_LOCAL_EVENT_SPECTRUM.md#2-a-pure-continuum-moment-sequence-from-ordered-smearings). Here $\mu$ is supported on $[0,r]\cup\{1\}$.
* One common ordered limit of the [bounded event average](WILSON_LOCAL_EVENT_SPECTRUM.md#3-an-average-of-ordinary-local-event-probabilities), or of the [box diagonal](WILSON_DIAGONAL_FREQUENCY.md) with its specified spacing. Extra spectral weight anywhere on $[0,1]$ is allowed.

For each of these sequences $\mu$ dominates a positive multiple of $dx$ on every compact subinterval of $(0,r)$, with a constant depending on the subinterval. This and the indicated support are the only inputs to the moment calculation.

For $0<z\le1$ define positive semidefinite matrices of size $N$
$$
      H_N(z)_{ij}=z^{i+j}\big(s_{i+j}-s_{i+j+1}\big),
                   \qquad 0\le i,j<N.                               \tag{1}
$$
Use the $n$th **largest** eigenvalue $\lambda_n$ starting at one. This is the least error in operator norm of approximation by rank $<n$, by orthogonal truncation and the kernel of any such approximation on the span of the first $n$ eigenvectors. Symmetry of the approximation is immaterial.

Take **any** schedule $N=N(n)$ with $N/n\to\infty$. For $z=1$ any bound
$$
                \lambda_n(H_N(1))\le \exp(-\alpha n+o(n)),
                    \qquad \alpha>0                                  \tag{2}
$$
even on an unbounded subsequence, gives selected gap at least
$$
                    \boxed{\displaystyle
                    \ell^{-1}\log\coth\frac{\pi^2}{2\alpha} .}        \tag{3}
$$
In the strict continuum case existence of such a bound is equivalent to $g>0$. The entries use only first differences. A simultaneous absolute error $\epsilon$ in each moment changes the eigenvalues by at most $2N\epsilon$ for $z=1$, and by at most $2\epsilon/(1-z^2)$ for $z<1$, by Cauchy–Schwarz. An estimate for $N=\lceil n\log(2+n)\rceil$ could use absolute precision exponentially small in $n$, even though the largest time index grows faster than $n$. A direct bound that small on the last correlation alone would give no positive exponential rate in the time index.

## 2. Exact rate

For $0<R<1$ put
$$
 d(x,y)=\frac{|x-y|}{1-xy},\qquad
 V(R)=\inf_\sigma\iint-\log d(x,y)\,d\sigma(x)d\sigma(y),             \tag{4}
$$
over probability laws on $[0,R]$. Use $V(0)=+\infty$, $V(1)=0$. This is the Green energy convention of [Li, Queffélec and Rodríguez-Piazza, §2.3](https://arxiv.org/pdf/1407.2171). The proof below uses the elementary integral in (4), without a composition operator theorem.

For (1) and every fixed $0<z\le1$,
$$
 \boxed{\displaystyle
 e^{-2V(zr)}\ \le\ \liminf_n\lambda_n(H_N(z))^{1/n}
 \ \le\ \limsup_n\lambda_n(H_N(z))^{1/n}\ \le\ e^{-2V(z)} .}          \tag{5}
$$
For the strict continuum sequence the limit is $e^{-2V(zr)}$. In particular, for **any fixed damping** $0<z<1$ a strict asymptotic improvement over the last bound even on a subsequence forces a positive gap. For $g=0$ the upper rate in (5) is exact for all the sequences. We use the transfer from $g$ to the selected gap proved under the hypotheses of [the open-interval argument](WILSON_SELECTED_HOLE.md).

Here are facts about (4) needed below. The energy is finite for the uniform law, and positive since $d(x,y)\le R$ on $[0,R]$. For $0<a<1$,
one has
$$
        a(1-R^2)/(1-a^2 R^2)
               \le d(ax,ay)/d(x,y)\le a
$$
off the diagonal. Consequently $V$ is continuous and strictly decreasing in the interior, and goes to infinity at zero. To see the behavior at one use $x=\tanh(t/2)$ and uniform $t$ in $[0,L]$, $L=\log[(1+R)/(1-R)]$. Then
$$
 \begin{split}
 V(R)&\le\frac{2}{L^2}\int_0^L(L-u)\log\coth(u/2)\,du
                       \le\frac{\pi^2}{2L},\\
 \int_0^\infty\log\coth(u/2)\,du
      &= 2\sum_{k\ge1,\ k\ {\rm odd}} k^{-2}=\pi^2/4 .
 \end{split}                                                       \tag{6}
$$
Thus (5) at $z=1$ implies (3), since $L\le\pi^2/\alpha$ at $R=r$ when (2) holds.

In (4) one may restrict to bounded densities compactly supported in $(0,R)$. First contract the interval slightly toward its center. The energy change for any finite-energy law tends to zero by the uniform change in $\log(1-xy)$ and the constant log change of all pair distances. Next convolve with uniform noise of radius $\epsilon$ much smaller than the resulting margins. For an old distance $s>4\epsilon$ the averaged negative log distance changes by at most $\log2$ and converges pointwise to its original value. At $s\le4\epsilon$ the averaged negative logarithm is at most $-\log\epsilon+C\le-\log s+C+\log4$, by scaling the noise and integrating the log singularity against its bounded difference density. Dominated convergence proves the assertion. A finite-energy law has no atoms.

## 3. A compact support calculation

Let $\nu$ be a finite measure on $[0,R]$, $0<R<1$, and let $A$ be the infinite moment matrix $\int v(x)v(x)^*\,d\nu(x)$ with $v(x)=(1,x,x^2,\ldots)$. It has trace $\tau([0,R])$ for $d\tau=d\nu/(1-x^2)$. Its decreasing eigenvalues $\eta_j$ satisfy
$$
              \sum_{j>m}\eta_j\le R^{2m}\tau([0,R]) .                \tag{7}
$$
Indeed the trace outside the first $m$ coordinate vectors is at most this much and the first $m$ eigenvectors maximize retained trace. In particular the operator is trace class.

Let $c_n$ be the sum of products of $n$ distinct eigenvalue slots. We have
$$
 \begin{split}
 c_n&=\frac1{n!}\int\det[(1-x_i x_j)^{-1}]_{i,j=1}^n\prod_i d\nu(x_i)\\
    &=\frac1{n!}\int\prod_{i<j}d(x_i,x_j)^2\prod_i d\tau(x_i).       \tag{8}
 \end{split}
$$
For a finite truncation of $v$, sum the principal minors, expand each as the integral of a squared determinant divided by $n!$, and use Cauchy–Binet. The Gram determinants converge with integrable majorant $\prod_i(1-x_i^2)^{-1}$. The compressed eigenvalues increase individually to the original ones by the variational principle and norm approximation. The second equality is the Cauchy determinant, obtained by clearing the denominator and factoring both Vandermondes.

We claim
$$
        \limsup_n n^{-2}\log c_n\le -V(R) ,                         \tag{9}
$$
with equality as a limit if $\nu$ dominates a positive multiple of Lebesgue measure on every compact interior subinterval. For the upper bound maximize the product in (8) on the compact cube. Take a weakly converging subsequence of empirical distributions along a subsequence giving the upper rate. Replace $-\log d$ by its continuous truncation from above at $B>0$ and restore the diagonal, at cost $B/n$ in the normalized sum. Weak convergence of product measures and then $B\uparrow\infty$ give (9). The factors $\|\tau\|^n/n!$ cost $o(n^2)$ on the log scale. For the lower bound choose any bounded compactly interior density $\sigma$ from §2. Then $d\tau\ge c_\sigma\,d\sigma$. Jensen's inequality for $n$ independent points of this law gives
$$
            c_n\ge\frac{c_\sigma^n}{n!}
                    \exp\left(-n(n-1)\iint-\log d\,d\sigma d\sigma\right).
$$
Approximate the infimum.

To pass to individual eigenvalues put $p_n=\prod_{j=1}^n\eta_j$. For $m=\lceil C_0 n^2\rceil$,
$$
    p_n\le c_n\le {m\choose n}p_n+
           R^{2m}\|\tau\|^n/(n-1)! .                               \tag{10}
$$
The last term counts sets with some index beyond $m$, by (7). For the interior lower bound choose $2C_0\log(1/R)>V(R)+1$. The tail is $o(c_n)$ and $\log{m\choose n}=o(n^2)$, so $n^{-2}\log p_n\to -V(R)$. The increments $\log\eta_n$ decrease. Comparing with the two secant slopes at orders $\lfloor(1\pm\epsilon)n\rfloor$ and sending $\epsilon\downarrow0$ gives
$$
                        \eta_n^{1/n}\to e^{-2V(R)}.                 \tag{11}
$$
For an arbitrary finite $\nu$ on the same interval, add Lebesgue measure there. The larger operator has (11), giving the corresponding upper bound for the original one. For (11) the size-$N$ compression with $N/n\to\infty$ has the same rate, since the difference of corresponding eigenvalues is nonnegative and no larger than the trace loss $R^{2N}\|\tau\|$. This follows by summing the nonnegative eigenvalue differences, appending zeros.

## 4. Endpoints and clocks

Use the image of $(1-x)d\mu(x)$ by $x\mapsto zx$ in the moment calculation. It gives exactly (1), annihilating any stationary atom at one. Even for $z=1$ the full trace is bounded by $\int (1+x)^{-1}d\mu(x)$ since $\sum_{j\ge0}(1-x)x^{2j}=1/(1+x)$ for $x<1$, with a zero contribution at one. This proves the upper bound for $z=1$. For $z<1$ use the comparison with Lebesgue measure in §3. For $zr>0$ restrict the image to $[0,R]$ with $0<R<zr$. It satisfies the lower-density hypothesis and gives the lower bound by (11) and then continuity up to $zr$, including $zr=1$. When $r=0$ the general lower bound is vacuous. For the strict continuum moments, use the smaller support for the upper bound as well. For $r=0$ these differences vanish. This proves (5).

The length can even be linear in $n$ for a test at a prescribed threshold. Fix $0<R<1$, take $z=1$, and suppose
$$
                 \liminf N/n> V(R)/\log(1/R).
$$
If $r\ge R$, the restricted image on $[0,R]$ has (11) and the trace loss is exponentially smaller. Thus
$$
      \liminf\lambda_n(H_N(1))^{1/n}<e^{-2V(R)}
                  \quad\Longrightarrow\quad g>-\ell^{-1}\log R .   \tag{12}
$$
At fixed damping $z<1$ the same argument applies with $R\le z$ to the threshold $-\ell^{-1}\log(R/z)$. These implications concern sequences of increasing orders. One finite matrix, even with exact entries, cannot justify a strict rate.

The analysis shows which loss is necessary in a rank argument. Analyticity of the scalar kernel already gives geometric decay at fixed damping for **every** finite measure. Only a strict improvement over (5) or an undamped exponential rank estimate such as (2) forces the positive gap. Such an improvement for Wilson remains open.

