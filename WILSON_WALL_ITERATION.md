# Iterating short Wilson wall measurements to physical clocks

[Wall strip](WILSON_WALL_STRIP.md) · [Stationary wall pairs](WILSON_PRESSURE_WALL.md) · [Finite labels and short trace](WILSON_WALL_SAMPLING.md) · [Purity test](WILSON_PURITY_ANGLE.md)

For the ordinary isotropic Wilson action there is a multiplicative comparison with a cycle of **time-directed** stationary wall pairs. It needs no earlier-clock pressure hypothesis. At spatial side $4s$, even the ordinary chi-squared divergence for two **time-unoriented** records at separation $s-h$ gives an upper bound on $H_{2s}$ with a multiplicative overhead of $1+n^{-3+o(1)}$. The two grids can be different. The shift by the strip length $h$ matters.

There is also a way to use only two consecutive microscopic separations. Sections 3–4 give an iteration of nonnegative matrices with bounded entries and subextensive log dimension. Its purity approximates the physical purity with relative error $n^{-2+o(1)}$, with high probability over the choice of quadrature. The required numerical lower bound on this matrix purity remains open. In particular the error estimate does not bound the physical trace by a constant.

## 1. Retaining the direction of time

Take a spatial cube of side $n$, $b\asymp\log n$, all sectors, stationary infinite time and the positive Perron-normalized Wilson transfer $P$ on the gauge-invariant cut space $L^2(\pi)$. Write $H_j=\operatorname{Tr}P^j$. Use exactly the wall orbit $R$ of the [wall-strip argument](WILSON_WALL_STRIP.md#1-the-statement) on $[0,h]$, with $h\sim 6\lfloor b^{1/100}\rfloor^2\log n$. Write $\nu$ for its stationary law, $\theta R$ for the reversal including inversion of temporal links, $Jg(r)=g(\theta r)$ and
$$
 Uf(r)=\mathbb E[f(X_0)\mid R=r],\qquad
 JUf(r)=\mathbb E[f(X_h)\mid R=r].
$$
Here $X$ is the spatial cut. Reversal preserves $\nu$. The indicator $D$ of a good record in [§2 of the wall estimate](WILSON_WALL_STRIP.md#2-a-test-on-the-observed-walls) commutes with $J$. Define
$$
  B=U^*D J U,\qquad
  \langle f,C g\rangle=\mathbb E[\overline{f(X_0)}D(R)g(X_h)] .
$$
Thus $C$ is the original $h$-step operator restricted to good records. Both operators preserve nonnegativity and are self-adjoint contractions. We do not require positive semidefiniteness.

Use two estimates from that proof.

* On a good record the conditional kernel between the free endpoints has log cross ratio at most $\omega=n^{-3+o(1)}$ by [§5](WILSON_WALL_STRIP.md#5-from-the-chart-back-to-the-original-operator).
* On an ordinary Wilson ring of period at least $h+1$, the chance a specified strip fails is at most $\eta=n^{-\omega(1)}$, where this exponent denotes faster than any inverse power. Indeed apply the [marked-face estimate and witness count](WILSON_WALL_STRIP.md#an-elementary-bound-on-sets-of-marked-faces) directly to that strip. The witnesses use only interior faces. This bound is uniform in the remaining duration of the ring.

In **kernel** order,
$$
                e^{-\omega} C \le B \le e^\omega C,
                \qquad 0\le C\le P^h .                             \tag{1}
$$
For details, first fix the raw wall links. Let $F(x,y)$ be the joint density of the two free endpoints under this conditioning, with marginal densities $f_0,f_h$. The stationary Perron factors are separate endpoint factors, so the log cross ratio bound holds for $F$. Integrate the two directions of
$F(x,y)F(x',y')\le e^\omega F(x,y')F(x',y)$ over $x',y'$. This gives
$e^{-\omega}F\le f_0 f_h\le e^\omega F$. Push to the two cut orbits including their fixed wall coordinates. The law of these invariant endpoints given the raw links depends only on the wall orbit, because a gauge change on those links extends to the entire strip and leaves the stationary weights invariant. Consequently the product of the raw conditional marginals on cut orbits is the product of the two orbit-conditioned marginals. Integrating over good records gives (1) as a comparison of measures on pairs of cuts. They have densities relative to $\pi\otimes\pi$ by domination by $P^h$. This argument does not assume absolute continuity of each conditional marginal on the whole cut.

For integer $u\ge1$ put $M_u=U P^u U^*$. It has the [pair likelihood](WILSON_PRESSURE_WALL.md#1-recovering-traces-from-one-pair-of-records) as kernel, with the first of the two strips reversed and $u$ ticks between their inner ends. For $p\ge2$, gaps $u_i\ge1$ and $T=ph+\sum_i u_i$, define
$$
       Y=\operatorname{Tr}\prod_{i=1}^p(D J M_{u_i}).
$$
The products are in chronological order. In integral form the factors are $D(r_i) M_{u_i}(\theta r_i,r_{i+1})$ around the cycle, integrated against independent $\nu$ records. In particular $Y\ge0$. Then
$$
 \boxed{\quad e^{-p\omega}(1-p\eta)H_T\le Y\le e^{p\omega} H_T.\quad}  \tag{2}
$$
Indeed by cyclicity $Y=\operatorname{Tr}\prod_i (B P^{u_i})$. Replacing $B$ by $C$ costs at most $e^{p\omega}$ in either direction by (1) and nonnegative kernels. The resulting trace is exactly $H_T$ times the probability on the Wilson ring of all $p$ strips passing. The stationary half-weights at successive joins recover the periodic Wilson action and the Perron conjugation cancels. A union bound finishes. The trace manipulations use Hilbert–Schmidt factors at positive integer gaps and bounded intervening operators.

The same estimate works with a different grid of walls in each strip, using the corresponding $D_i,J_i,U_i$ and rectangular operators $U_iP^{u_i}U_{i+1}^*$. Only the individual strip bounds and the union bound were used.

## 2. One pair with no orientation bit

Let $s>h$, $a=s-h$, $\Pi_+=(I+J)/2$. Observing the reversal class $\{R,\theta R\}$ has conditional expectation $U_+=\Pi_+ U$, represented on reversal-invariant functions. Let $\chi_+^2(a)$ be the chi-squared divergence of the joint law of two such observations at inner separation $a$ from the product of their marginals. Then
$$
 \boxed{\displaystyle H_{2s}\le
        \frac{e^{2\omega}}{(1-\eta)^2}\,[1+\chi_+^2(s-h)] .}      \tag{3}
$$
The point is to use one good strip in a trace pairing, before using a quadratic-form comparison. By (1) and the one-strip ring estimate,
$$
 e^{-\omega}(1-\eta) H_{2s}
 \le \operatorname{Tr}(P^{2s-h}B)
 \le \operatorname{Tr}(P^{2s-h} U_+^*U_+).
$$
The second inequality uses $D J\preceq\Pi_+$ in operator order, by splitting into the even and odd subspaces of $J$ and using $0\le D\le I$. Pair $P^s$ with $P^{a/2}U_+^*U_+P^{a/2}$ in Hilbert–Schmidt norm. Their squared norms are respectively $H_{2s}$ and $\operatorname{Tr}[(U_+ P^a U_+^*)^2]=1+\chi_+^2(a)$, giving (3).

For $n=4s$, the exact purity is $H_{4s}/H_{2s}^2$. Thus
$$
 \limsup \chi_+^2(s-h)<0.936900^{-1/2}-1
$$
suffices for the [one-size purity test](WILSON_PURITY_ANGLE.md#1-what-this-changes), using only $H_{4s}\ge1$ for the numerator. The estimate in (3) avoids any factor involving $H_s/H_{2s}$. One cannot increase the lag from $s-h$ to $s$ by monotonicity in this upper bound.

### Different spatial masks on the two strips

Choose any two grids obeying the same wall estimates with the same $h$. For example, translate a uniform grid so that no parallel walls coincide. Forget the direction of time independently in each observed strip. With $a=s-h$, denote the chi-squared divergence of this mixed pair by $\chi^2_{12,+}(a)$. For $\xi=e^\omega-1+\sqrt\eta<1/4$ one has
$$
       (1-4\xi)H_{2s}\le 1+\chi^2_{12,+}(a).                    \tag{3a}
$$
Thus the same limiting test works for every such choice, or an average over grids. An average of divergences corresponds to observing the selected grid indices as well. Dropping those indices could decrease the divergence. The shifted masks need not be disjoint because perpendicular walls still intersect.

Write
$$
  W=P^s,\quad G_i=P^{a/2}B_i P^{a/2},\quad
  A_i=P^{a/2}U_{i,+}^*U_{i,+}P^{a/2}\succeq G_i,\qquad A_i\succeq0.
$$
Here $\operatorname{Tr}(A_1A_2)=1+\chi^2_{12,+}(a)$ by the squared Hilbert–Schmidt norm of the mixed pair operator $U_{1,+}P^a U_{2,+}^*$. We first have
$$
            \|G_i-W\|_{\rm HS}\le\xi\|W\|_{\rm HS}.
$$
Indeed $|B_i-C_i|\le(e^\omega-1)P^h$ pointwise by (1). For any self-adjoint $T$ in this comparison the square of the sandwiched norm is $\operatorname{Tr}(T P^a T P^a)$. Use the pointwise estimate on $T=B_i-C_i$ in that trace to get at most $(e^\omega-1)^2H_{2s}$. For $T=P^h-C_i$ the trace is at most $\eta H_{2s}$ by requiring two bad strips on the ring and bounding by the chance of one. Use the triangle inequality. These arguments need positivity of the kernel only for the integer power $P^a$, including when $a$ is odd.

Here is the operator step, since directly multiplying the inequalities $A_i\succeq G_i$ could fail for indefinite $G_i$. Take the common self-adjoint lower bound
$$
              G=W-|G_1-W|-|G_2-W|=G_+-G_- ,
$$
using operator absolute values and the positive and negative spectral parts. Then $\|G-W\|_{\rm HS}\le2\xi\|W\|_{\rm HS}$. Pairing $G$ with $W\succeq0$ gives $\|G_+\|_{\rm HS}\ge(1-2\xi)\|W\|_{\rm HS}$. Pairing $W-G$ with $G_-$ gives $\|G_-\|_{\rm HS}\le2\xi\|W\|_{\rm HS}$.

Since $A_i+G_-\succeq G_+$, there is a row contraction $S_i=[S_{i1},S_{i2}]$ such that
$$
          S_{i1} A_i^{1/2}+S_{i2} G_-^{1/2}=G_+^{1/2}.
$$
Define it first by sending $(A_i^{1/2}x,G_-^{1/2}x)$ to $G_+^{1/2}x$, then extend by continuity and zero on the orthogonal complement. Using $G_+^{1/2}G_-^{1/2}=0$ gives
$$
         G_+=S_1\,\operatorname{diag}
                  (A_1^{1/2} A_2^{1/2},-G_-)\,S_2^* .
$$
Consequently $\|G_+\|_{\rm HS}^2\le\operatorname{Tr}(A_1A_2)+\|G_-\|_{\rm HS}^2$. Substituting the preceding estimates proves (3a).

### An absolute estimate on individual modes

Let $\lambda_j$ be the ordered transfer eigenvalues, starting at $\lambda_0=1$, and $\sigma_j$ the ordered singular values of $U_{1,+}P^a U_{2,+}^*$. Then $\sigma_0=1$. Put $\gamma=e^\omega-1+\eta$. Uniformly over all indices,
$$
       \lambda_j^s>2\gamma
       \quad\Longrightarrow\quad
       \lambda_j^s-\gamma\le\sigma_j\le\lambda_j^{s-h}.            \tag{3b}
$$
In particular, an upper bound $\rho$ on the maximal correlation of this mixed pair implies $q^s\le\max(2\gamma,\rho+\gamma)$ for the largest excited ratio $q$. This consequence needs no trace upper bound.

Indeed $\|B_i-C_i\|\le e^\omega-1$ by kernel domination, testing on absolute values. Also $\|P^h-C_i\|\le\eta$ by the [bad-strip operator bound](WILSON_WALL_STRIP.md#an-elementary-bound-on-sets-of-marked-faces). Hence $A_i\succeq W-\gamma I$. Repeat the row-contraction construction with common lower bound $G=W-\gamma I$. It applies to bounded operators, including the possibly noncompact $G_-$ of norm at most $\gamma$. If $\lambda_j^s>2\gamma$, the $j$th singular value of $G_+$ is $\lambda_j^s-\gamma>\gamma$. The diagonal block in that construction must then have at least $j+1$ singular directions above every level in $(\gamma,\lambda_j^s-\gamma)$. To see this, if its first summand had at most $j$ singular values above such a level, truncate them to get a rank at most $j$ approximation of the entire diagonal block with error at most that level. The same approximation after the two contractions would contradict the singular values of $G_+$. The first summand has exactly the nonzero singular values of the mixed pair operator by the polar decompositions of $U_{i,+}P^{a/2}$. This proves the lower bound. The upper bound holds for every $j$ by contractivity on both sides of $P^a$.

## 3. A finite quadrature using two short gaps

Keep $n=4s$. Take $m=2t=2\lceil b^{1/16}/2\rceil$, $d=h+m$, $k=\lfloor s/d\rfloor$, and choose $e_i\in\{0,1\}$, $1\le i\le k$, such that
$$
                     s=kd+\sum_i e_i .
$$
For all sufficiently large $n$ this is possible since $k\ge d$. Consider
$$
     X=P^t B P^t,\qquad Q=\prod_{i=1}^k (X P^{e_i}).
$$
Both are contractions. For $j=1,2$ the kernel domination (1) and the cycle comparison (2) give
$$
 \begin{split}
   \|Q^j\|_{\rm HS}&\le e^{jk\omega}\sqrt{H_{2js}},\\
   e^{-2jk\omega}(1-2jk\eta)H_{2js}
      &\le \operatorname{Tr}(Q^{2j})\le e^{2jk\omega}H_{2js}.      \tag{4}
 \end{split}
$$
Indeed $0\le X\le e^\omega P^d$ in kernel order, and cyclically the gaps in the trace are $m+e_i$ repeated $2j$ times. The Hilbert–Schmidt bound holds even when $Q$ is not symmetric.

Let $K_r$ be the density of $X_{-t}$ given the wall record $r$ with respect to $\pi$, so $K_r$ is the row of $U P^t$. Use the version given by conditionally averaging the continuous $t$-step transition density, and set
$$
  M_{m+e}(r,r')=\langle K_r,P^e K_{r'}\rangle,\quad e=0,1,
  \qquad a(r)=\tfrac12[M_m(r,r)+M_m(\theta r,\theta r)],
  \qquad A=\int a\,d\nu.
$$
For diagonal evaluations define the kernel by this inner product to fix its values on null sets. Equivalently take its continuous version. At fixed cutoff the raw record consists of a subset of links, and the density and conditional expectations are ratios of integrals of strictly positive continuous finite-volume weights including the Perron factors. These are continuous on the compact raw space and descend to the orbit space for invariant inputs. In particular
$$
             1\le a(r),\qquad 1\le A=\|UP^t\|_{\rm HS}^2\le H_m .
$$

Draw $N=\lceil n^{14} A^2\rceil$ independent records $r_i$ from $a\,d\nu/A$. With $x\otimes y$ denoting $f\mapsto x\langle y,f\rangle$ in real spaces, put
$$
 Y_r=\frac{A D(r)}{2a(r)}
            (K_r\otimes K_{\theta r}+K_{\theta r}\otimes K_r),
 \qquad X_N=N^{-1}\sum_i Y_{r_i}.
$$
Reversal invariance gives $\mathbb E X_N=X$, and $\|Y_r\|_{\rm HS}\le A$ by the arithmetic-geometric mean. Therefore
$$
 \Pr\{\|X_N-X\|_{\rm HS}>n^{-5}\}\le n^{10}A^2/N\le n^{-4}.      \tag{5}
$$
The estimate $\log H_m\le C n^3 b^{-3/16}\log^2 b$ from [the short thermal calculation](WILSON_WALL_SAMPLING.md#4-a-short-thermal-trace-from-finite-integrals) gives
$$
           \log(2N)\le 2\log H_m+14\log n+O(1)=o(n^3).
$$
A larger $N$ can be used, including one obtained from an upper bound on $A$. This is an importance quadrature of record densities. It is distinct from a partition of the record into observed labels.

## 4. Iteration and the physical purity

Use $2N$ indices $\alpha$ with records $r_i,\theta r_i$ for each draw. Denote the corresponding records by $v_\alpha$. Define two entrywise nonnegative matrices
$$
 F_e(\alpha,\beta)=
   \frac{\sqrt{D(v_\alpha) D(v_\beta)}}{2N\sqrt{a(v_\alpha)a(v_\beta)}}
       M_{m+e}(\theta v_\alpha,v_\beta),\quad e=0,1,
 \qquad F=\prod_{i=1}^k F_{e_i}.
$$
The entries of either single-step matrix are at most $1/N$ by Cauchy–Schwarz and contractivity. Neither stochasticity nor symmetry of these matrices is required. The factor $A$ has been dropped since the purity is invariant under rescaling.

With probability at least $1-n^{-4}$,
$$
 \boxed{\displaystyle
  \frac{\operatorname{Tr} F^4}{(\operatorname{Tr} F^2)^2}
    =\frac{H_{4s}}{H_{2s}^2}\,[1+O(n^{-2+o(1)})] .}             \tag{6}
$$
In fact let $Q_N$ be $Q$ with $X_N$ in place of each $X$. Expanding the rank-one factors around a cycle gives
$\operatorname{Tr} Q_N^{2j}=A^{2jk}\operatorname{Tr} F^{2j}$. The orientation in $M_{m+e}(\theta v_\alpha,v_\beta)$ pairs the outgoing vector of the current rank-one factor with the incoming vector of the next.

On the event in (5) where the error is at most $\delta=n^{-5}$, telescoping, with one Hilbert–Schmidt error and the remaining factors bounded in operator norm, gives
$$
       \|Q_N^j-Q^j\|_{\rm HS}\le jk\delta(1+\delta)^{jk-1}=:c_j.
$$
Hence by (4)
$$
 \left|\operatorname{Tr} Q_N^{2j}-\operatorname{Tr} Q^{2j}\right|
   \le c_j\left(2e^{jk\omega}\sqrt{H_{2js}}+c_j\right).
$$
Since $H_{2js}\ge1$, this gives relative error against the exact trace at most $O(n^{-4})$. The remaining relative error in (4) is $O(k(\omega+\eta))=n^{-2+o(1)}$. Taking the ratio proves (6). The proof incurs no exponentially large trace at a shorter clock in this final comparison.

In particular a fixed strict margin above $0.936900$ for the left side of (6) with probability bounded away from zero would suffice at all large cutoffs. One could alternatively keep only $F_0$ for an upper test on the denominator. With $k=\lfloor s/d\rfloor$, monotonicity and the same proof at the shorter length $kd$ give
$$
   H_{2s}\le H_{2kd}\le (1+n^{-2+o(1)}) A^{2k}
                              \operatorname{Tr} F_0^{2k}
$$
on the same event. This last test does require the normalization $A$.

The construction needs the stationary wall law and its pair likelihoods, including diagonal evaluations. It assumes exact integrations for those inputs. Bounded single-step entries give no useful bound yet on the ratio of long cycle traces, and the dimension can still be enormous. The new estimates remove the earlier-pressure hypothesis and the clock loss in the iterated comparison. They leave the Wilson mixing estimate and the continuum mass gap unresolved.
