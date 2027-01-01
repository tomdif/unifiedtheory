# Transmission of a pair of SU(2) link sums along a path

29 December 2026 · Proof for review · [Network consequence](WILSON_FRAME_DISCLOSURE.md) · [Exact checks](scripts/wilson_sum_chain_checks.py) · [Selected deductions](UnifiedTheory/Audit/WilsonSumChainBounds.lean)

## 1. A bound uniform in both products

Use probability Haar on $G=SU(2)$ and unit quaternions. A Haar bridge of length $m$ with product $x$ takes the first $m-1$ links independently from Haar and forces the last. Take two independent such bridges, with prescribed products $x,y$. Record
$$
                  S_i=(X_i+Y_i)/2
$$
along the path. Reversing a link uses quaternion conjugation on its record. Let $P$ be the law of these records for two **unconstrained** Haar paths. Write $B=\prod_i S_i$ in path order, a quaternion of norm at most one, and use $\chi(q)=2\operatorname{Re}q$ even off the unit sphere.

For $m\ge44$ the bridge record law at every $x,y$ has a jointly measurable density
$$
      p_{x,y}(S)=1+2\chi(x^{-1}B)+2\chi(y^{-1}B)+R_{x,y}(S)
                                                                    \tag{1}
$$
relative to $P$. The following bounds take the supremum **inside** the norm,
$$
 \begin{aligned}
 \|\sup_{x,y}|p_{x,y}-1|\|_{L^2(P)}
        &\le 12\cdot 2^{-m/2},\\
 \|\sup_{x,y}|R_{x,y}|\|_{L^2(P)}
        &\le 4\cdot 2^{-m/2}(17/18)^{(m-44)/2}.
 \end{aligned}                                                      \tag{2}
$$
The first coefficient can be replaced by 10 at $m\ge64$. The first two nonconstant terms are the two fundamental representations. They will account for the threshold in a growing graph. The lower cutoff 44 is for the displayed constants.

## 2. Diagonal decomposition on one link

Under $P$ write $S=sA$ where $s=\cos\theta$, $0<\theta<\pi/2$, $A$ is uniform on $G$ independent of $\theta$ and
$$
            dP(\theta)=\frac2\pi(1-\cos4\theta)\,d\theta .
$$
Indeed $\cos 2\theta=X\cdot Y$ is a coordinate of a uniform three-sphere point. Given $S$, the pair is $(Aa,Aa^{-1})$ with $a=\cos\theta+\sin\theta\,u$ and $u$ uniform on the imaginary unit two-sphere. In particular $a^2$ has law Haar.

Use the complex symmetric powers $U_j$ of the two-dimensional defining representation, $d_j=j+1$. In $U_j\otimes U_k$ the simultaneous subgroup has distinct summands of degrees $l=j+k-2r$, $0\le r\le\min(j,k)$. For example, the polynomial
$$
              (x_+y_--x_-y_+)^r x_+^{j-r} y_+^{k-r}
$$
is a highest vector for each. Lowering gives dimension $l+1$ in each, and their dimensions add to $d_jd_k$. With $P_l$ the corresponding orthogonal projections and $U=U_j\boxtimes U_k$ on $G^2$, conjugation averaging gives
$$
      \mathbb E[U(X,Y)\mid S]
                =U(A,A)\sum_l c_{jkl}(\theta)P_l,\qquad
      c_{jkl}=d_l^{-1}\operatorname{Tr}\big[P_l U(a,a^{-1})\big].
$$
Take $a$ diagonal inside the trace. The weights of the trace give a probability mass function $w_h$ for
$$
              h=j-k+2(v-u),\qquad 0\le u\le j,\quad 0\le v\le k ,
$$
using the diagonal of $P_l/d_l$ in the orthonormal monomial basis. It is symmetric by simultaneous reversal of the two weights. Thus $c=\sum_h w_h e^{ih\theta}$ is real. Since all frequencies have one parity, cosine integration on the indicated interval yields
$$
            \alpha_{jkl}=\mathbb E c^2
                    =\sum_h w_h(w_h-w_{h+4}).                      \tag{3}
$$

## 3. Two complementary dimension bounds

A fixed $h$ has multiplicity at most $\min(d_j,d_k)$ and every projection has diagonal at most one. Thus (3) gives
$$
                \alpha_{jkl}\le \max_h w_h\le\min(d_j,d_k)/d_l .
$$
On the other hand for $R=U(a,a^{-1})$, Cauchy–Schwarz on the range of $P_l$ gives $|c|^2\le d_l^{-1}\|P_l R P_l\|_{\rm HS}^2$. Factor $R=U(a,a)U(1,a^{-2})$ and remove the first factor by commutation and unitarity. The average of $U(1,a^2) P_l U(1,a^{-2})$ is $d_l I/(d_jd_k)$. Indeed averaging kills the second factor except for the partial trace, which is scalar on the first factor by simultaneous invariance. Consequently
$$
      \alpha_{jkl}\le d_l/(d_jd_k),\qquad
      \boxed{\alpha_{jkl}\le 1/\sqrt{\max(d_j,d_k)}} .             \tag{4}
$$

For $n=\max(d_j,d_k)=2$ the nontrivial entries, up to interchange, are
$$
\begin{array}{c|ccc}
(j,k,l)&(1,0,1)&(1,1,2)&(1,1,0)\\ \hline
 c &\cos\theta &(2+\cos 2\theta)/3 &\cos2\theta\\
 \alpha&1/2 &17/36 &1/4 .
\end{array}
$$
For $3\le n\le 11$ formula (3) gives $\alpha\le7/24$, attained at $(2,1,3)$. For $n\ge12$ the same upper bound follows from (4). These finite comparisons and the larger sum below use only rationals. The [checker](scripts/wilson_sum_chain_checks.py) forms the coefficients of each highest vector in §2, then repeatedly applies $x_-\partial_{x_+}+y_-\partial_{y_+}$. To obtain the diagonal probabilities at each lowering level, weight a squared monomial coefficient by $1/(\binom ju\binom kv)$ and divide by the total at that level. The average over the $l+1$ levels gives the diagonal of the normalized projection.

## 4. Inversion, including exceptional endpoints

Conditioned on the record of an unconstrained pair of paths, the Fourier matrix of its endpoint products equals
$$
             U\left(\prod_i A_i,\prod_i A_i\right)
                 \sum_l P_l\prod_i c_{jkl}(\theta_i).
$$
All projections commute with the simultaneous matrices. In the inverse density the trace paired against $U(x,y)^*$ on one summand is therefore bounded by $d_l\prod_i|c_{jkl}(\theta_i)|$, with outer multiplicity $d_jd_k$. The norm in the first line of (2) is bounded by the sum of these norms,
$$
           K_m=\sum_{(j,k)\ne(0,0)} d_j d_k\sum_l d_l\,\alpha_{jkl}^{m/2}.
                                                                    \tag{5}
$$
At fixed $n$ the sum of the multiplicities $d_jd_kd_l$ is at most $2n^5$. By (4), for $m>24$ the contribution of $n\ge24$ to $2^{m/2}K_m$ is bounded by
$$
           2\cdot24^5\left(1+\frac{24}{m/4-6}\right)6^{-m/4}.
$$
Use the first term and the integral of the decreasing power $x^{5-m/4}$. At $m=44,64$ adding the $n\le23$ terms gives upper bounds $11.669$ and $9.927$ respectively. The normalized sum is nonincreasing by §3. The two fundamental terms contribute exactly 8 to that sum and all others have $2\alpha\le17/18$. This proves (2) and the leading expression in (1).

The integrable absolute majorant proves uniform convergence in $x,y$ for $P$-almost every record. The inverse series gives a density of the conditional endpoint law by equality of all Fourier coefficients. One may use density of products of matrix entries and their conjugates on this compact group. By disintegration the same function gives the record density for almost every prescribed product pair. For a continuous test on the compact record space both sides of the resulting integral identity are continuous in $x,y$, by dominated convergence on the series side and the forced last link on the bridge side. Full support of Haar extends the result to every product pair. Choose the constant density on the common null set. Positivity on a common set follows by continuity and a countable dense family of product pairs.

## 5. The exponential rate for one path

In $L^1(P)$ the sharp rate of $\sup_{x,y}|p_{x,y}-1|$ is $q=32/(15\pi)$. Indeed $s^2$ has the beta law with parameters $3/2,3/2$, so that $\mathbb E s=q$. The three entries of §3 have respective mean absolute values $q,2/3,4/(3\pi)$. For $n\ge3$ the mean absolute value of $c$ is at most $\sqrt{7/24}$. Using (5) at $m=44$ for the initial 44 factors bounds the remaining terms. In particular the upper bound is
$$
        8 q^m + 12(2/3)^m +4(4/(3\pi))^m
                         +K_{44}(7/24)^{(m-44)/2}.
$$
For a lower bound prescribe $x=1$ and average $y$ over Haar. Given the entire first path, each $A_i$ now has conditional mean $q X_i$ by symmetry about $X_i$ and $A_i\cdot X_i=s_i$. The test $\operatorname{Re}(\prod_i A_i)$ has mean $q^m$, compared with zero under $P$. Its absolute value is bounded by one. This proves the matching exponential rate. Equations (1)–(5) concern records under gauge averaging. They impose no dynamical lower bound on the original link law.
