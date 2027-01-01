# Uniform covariance bound for both halves of the rank-one ring

28 December 2026 · Finite proof for review · [Construction and counts](WILSON_RANK_STEP_RING.md) · [What refinement rules out](WILSON_RANK_STEP_REFINEMENT.md)

Use the notation of [the construction](WILSON_RANK_STEP_RING.md#3-counting-typical-paths). By the conditional bridge property it is enough to bound the covariance of $F(x,U)$ and $H(x+A,V)$ for real functions bounded by one. Use experiment (4) there, with **independent unrestricted** generating matrices, and expand in the independent uniform translation $x$. Use normalized Fourier coefficients $F_T(u),H_T(v)$ in the first argument. By Parseval,
$$
             \sum_T |F_T(u)|^2\le1,\qquad
             \sum_T |H_T(v)|^2\le1 .
$$
Since $x+A$ is uniform also conditional on the matrices and $\Pi$, the zero-frequency term in the covariance is $\operatorname{Cov}(F_0(U),H_0(V))$. The other contributions, in absolute value before summing, are bounded by
$$
      \sum_{T\ne0}\mathbb E
                 \big[|F_T(U)|\,|H_T(V)|\,|r_T|\big],\qquad
      r_T=\mathbb E_{\Pi}\chi_T(A).                                \tag{1}
$$
The expectation inside $r_T$ is over the idempotent only. We bound the two terms without any factor growing with the number of characters.

## 1. Zero frequency

Let $J,K$ be two independent uniform $d$ by $l$ matrices, $l=m-1$. Put $h(J,K)=a(JK^\top)$ for any mean-zero function of this product. Let $\mathcal S$ consist of the first $l-1$ columns of each matrix. We have
$$
           \|\mathbb E[h\mid\mathcal S]\|_2^2
                   \le\frac{q^{l-1}-1}{q^l-1}\|h\|_2^2.           \tag{2}
$$
Expand $h$ in the additive characters of the pair of rectangular matrices. Conditioning keeps just the frequencies with final column zero in both. But $h$ is invariant under $(J,K)\mapsto (J B,K B^{-\top})$ for every invertible $B$. Hence its squared Fourier coefficients are invariant under the corresponding dual actions, which act by $B^\top$ and $B^{-1}$ on the right of the two frequency matrices when composing the characters with this transformation. For any nonzero frequency choose a nonzero row of either matrix. Under a uniform change of basis that row is uniform on nonzero rows. Its last coordinate is zero with probability $(q^{l-1}-1)/(q^l-1)$. This is necessary for the frequency to be kept. Average over the changes of basis and use the zero constant coefficient to prove (2).

Given the first $m-2$ columns $L,R$ in (4), $U$ and $V$ are independent. Apply (2) on each side after centering and then Cauchy–Schwarz. The absolute zero-frequency covariance is at most $1/q$, also for $l=1$.

## 2. Nonzero frequencies

Fix $T\ne0$ and set $M=Y^\top T^\top X$. Put $\ell=\operatorname{im}\Pi$, a uniform line in $\mathbb F_q^2$. Given $\ell$ and a spanning column $v$, write $\Pi=v\varphi$, with $\varphi$ a uniform row satisfying $\varphi v=1$. Then the character argument in $r_T$ is $-\varphi Mv$. Averaging over this affine line is zero unless $Mv$ lies on $\ell$. In particular
$$
                    |r_T|\le\Pr_\ell(M\ell\subseteq\ell).
$$
Two coordinate lines cost at most $2/(q+1)$. For each remaining line write $v=(1,t)^\top$, $t\ne0$. Invariance is exactly
$$
                 (tb+f)^\top T^\top(c+t e)=0 .                    \tag{3}
$$
Here $c,b$ are the last columns giving $D$ and $e,f$ those giving $E$ in (4). With $L,R,c,b$ fixed, the two vectors in (3) are independent uniform $d$-vectors. With $L,R,e,f$ fixed, the same is true, since $t\ne0$. For two independent uniform vectors the probability in (3) is
$$
      q^{-\operatorname{rank} T}
                   +(1-q^{-\operatorname{rank}T})/q\le2/q
$$
by conditioning on the second. Consequently both
$\mathbb E[|r_T|\mid L,R,c,b]$ and
$\mathbb E[|r_T|\mid L,R,e,f]$ are at most $4/q$.

In (1) majorize the product of absolute Fourier coefficients by half the sum of their squared moduli. On the first square condition on $L,R,c,b$ and on the second condition on $L,R,e,f$. Now sum by Parseval. The entire nonzero contribution is bounded by $4/q$. An estimate just on the mean of $|r_T|$ for each $T$ would not justify this step, since the coefficients depend on the observed increments.

## 3. Conclusion

The covariance in the auxiliary experiment is at most $5/q$ in absolute value. Transferring to the true four endpoints at TV cost at most $8/(q-1)$ changes the covariance by at most $48/(q-1)$. The bridge reduction proves [bound (1)](WILSON_RANK_STEP_RING.md) for arbitrary bounded readings on the two disjoint halves. In particular the covariance supremum can tend to zero much faster than inverse powers of the log trace.

For contrast, the opposite **single** cuts already have affinity with their product of marginals equal to $1/\sqrt{z(2m)}$. Indeed both marginals are uniform, and the square root of the joint density against counting measure is $Q^m(x,y)/\sqrt{z(2m)}$ since the transfer entries are nonnegative. Summing against the square root of the product density gives the claim by the row sums. Thus their TV distance from independence tends to one, and the mutual information is at least $\log z(2m)$ by Jensen. The conclusion holds also after the strictly positive perturbation. This is exactly the distinction between controlling arbitrary scalar covariances and controlling the predictors with earlier observations retained.
