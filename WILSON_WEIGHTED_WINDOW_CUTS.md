# Weighted inversion for a time window and the sharp two-cut constant

27 December 2026 (New York) · Proof for review · [Time window](WILSON_TEMPORAL_HEAT_SWEEP.md) · [Cut comparison](WILSON_MUTUAL_CUT_LAWS.md)

## 1. Improved rates under the same assumptions

Use exactly [the time-window setting and inequality (2)](WILSON_TEMPORAL_HEAT_SWEEP.md#1-the-test), with $1-c<\lambda<1$, $c=\cos(\pi/(k+1))$. The following improvements hold:
$$
 \boxed{\displaystyle
  m\ \ge\ \frac1\ell\operatorname{arcosh}\sqrt{\frac{c}{1-\lambda}},
 \qquad
  m\ \ge\ \frac1\ell\operatorname{arcosh}\frac{1}{2(1-\lambda)}
                 \quad\text{if }k=2 .}                             \tag{1}
$$
Here $m$ denotes the spectral threshold, with the same qualification on the selected theory as there. The second expression gives the exact exponent for the Ising chain example in §5. The argument works in the actual periodic law. In particular it does not invert a generator on a pinned half-space. The fixed-$P$ mesh limit remains essential.

We suppress the mesh indices. All sites below are **full spatial cuts**. Let $H=\sum_i Q_i$ be as in the time-window proof, and $J$ a string of $k$ consecutive cuts. The following errors tend to zero with the mesh at fixed $P$ on any uniformly bounded sequence of real tests. Constants in such errors may depend on $P$.

## 2. Weighted sums of shifted sine windows

Fix $\gamma>0$ with $(1-\lambda)\cosh^2\gamma<c$. Let $S$ be a fixed bounded string supporting a test $f$, and $T$ a remote string with circular distance $L$ from $S$. We will construct positive weights $W_i$ with
$$
   \max_{i\in S} W_i\le C,\qquad
   \min_{i\in T} W_i\ge C^{-1}e^{2\gamma L}
$$
and prove
$$
    \sum_i W_i\langle Q_i v,Hv\rangle
      \ \ge\ \left(1-\frac{(1-\lambda)\cosh^2\gamma}{c}\right)
             \sum_i W_i\|Q_i v\|^2-o_{D;P}(1).                     \tag{2}
$$
Here $v$ is any uniformly bounded test and the constants on the weights are independent of $L,P$. It suffices to work on cycles sufficiently long for the construction below, which holds for every fixed separation in the passage to the limit.

Take a positive periodic sequence $a_i$ with neighboring log increments of absolute value at most $2\gamma$. Require also
$$
             \log a_{i-1}-2\log a_i+\log a_{i+1}\ge-\eta            \tag{3}
$$
for small fixed $\eta>0$ depending on $k$. We also require
$$
              a_{i-1}+a_{i+1}\le2\cosh(2\gamma)a_i .
$$
Here is an explicit choice on the even ring of $n$ cuts. Put the origin at a site of $S$ and write $r_i$ for circular distance from zero. For a fixed integer $M$ with $4M+4<n$, take $b_i=r_i$ for $r_i\le M$ and $b_i=(2M+1)^{-1}\sum_{j=-M}^{M} r_{i+j}$ otherwise. This is just $r_i$ except near the antipode, where the downward corner is spread over $2M+1$ sites. Thus $|b_{i+1}-b_i|\le1$, $|b_i-r_i|\le M$ and the second difference is in $[-2/(2M+1),0]$ away from the origin. At zero it is two. Take $a_i=\cosh(2\gamma b_i)$. The log has second difference at least $-4\gamma/(2M+1)$ by convexity and the derivative bound for $\log\cosh(2\gamma b)$. Take $M$ large enough. For $i\ne0$, the mean of the two neighboring $b$'s is at most $b_i$ and their half difference is at most one in modulus. The addition formula proves the required upper bound for the sum of the neighboring $a$'s. At zero it is an equality.

Extend $w_j=\sin(\pi j/(k+1))$ on $j=1,\ldots,k$ by zero on the rest of the cycle. Write
$$
  B_{i h}=\sum_x (a_x+a_{x+1})w_{i-x}w_{h-x},
       \qquad W_i=2\sum_x a_x w_{i-x}w_{i+1-x}.
$$
Then $W$ has the claimed size bounds since it is a fixed positive combination of bounded shifts. Its neighboring log increments and (3) obey the same bounds as for $a$. For (3) use $a_i\le e^{\eta/2}\sqrt{a_{i-1}a_{i+1}}$ and Cauchy–Schwarz after summation. The numerical identities needed are
$$
 \begin{aligned}
 B_{i,i+1}&=(W_i+W_{i+1})/2,\\
 B_{ii}&=(W_{i-1}+2W_i+W_{i+1})/(4c)
                      \le c^{-1}\cosh^2\gamma\,W_i
                      .
 \end{aligned}                                                       \tag{4}
$$
The first identity follows by reindexing. For the second use the sine recursion at every nonzero weight. The bound for the sum of neighboring values passes to the positive combination defining $W$.

For $2\le r\le k-1$ and $1\le j\le k-r$ strict log concavity of the positive sine list gives a common $\rho<1$ such that
$$
  w_j w_{j+r}\le\rho\sqrt{w_j w_{j+1} w_{j+r-1} w_{j+r}}
      \le \tfrac\rho2(w_jw_{j+1}+w_{j+r-1}w_{j+r}) .
$$
Indeed $\sin^2(j\theta)-\sin((j-1)\theta)\sin((j+1)\theta)=\sin^2\theta>0$ for $\theta=\pi/(k+1)$, and there are finitely many pairs. The case $k=2$ has no such offsets. The inequality extends to zero products in an unwrapped window. Thus
$$
 B_{i,i+r}\le \tfrac\rho4(W_i+W_{i+1}+W_{i+r-1}+W_{i+r})
                  \le (W_i+W_{i+r})/2 .                            \tag{5}
$$
For the last inequality, (3) for $W$ implies
$$
 W_{i+j}\le e^{\eta j(r-j)/2}W_i^{1-j/r}W_{i+r}^{j/r}
                  \qquad(0\le j\le r)
$$
by adding a quadratic to the log to make it convex. Use the weighted arithmetic mean and choose $\eta$ so small that $\rho(1+e^{\eta k^2/8})\le2$. At larger circular distances $B$ vanishes.

Now sum (2) of the time-window proof over shifts $x$, with factors $a_x+a_{x+1}$. Expand the squares and write $V_{ih}=\langle Q_i v,Q_h v\rangle$. One obtains
$$
    (1-\lambda)\sum_i B_{ii} V_{ii}
         +\sum_{i\ne h} B_{ih} V_{ih}\ge-o_{D;P}(1).
$$
Replace the off-diagonal coefficients by $(W_i+W_h)/2$ using (4) at the two signed nearest offsets and (5) with $V_{ih}\ge0$ elsewhere. Use (4) on the diagonal and the identity $\sum_h V_{ih}=\langle Q_i v,Hv\rangle$ to get (2). Although the weights can be large at a fixed $P$, they are bounded independently of the mesh there.

## 3. Inversion

Write $\Delta>0$ for the coefficient on the right of (2). For a centered bounded test $f$ on $S$ take $v=(H+\alpha)^{-1}f$ at fixed $\alpha>0$. The sup norm is bounded by $\|f\|_\infty/\alpha$ by integrating the Markov semigroup. In (2) write $Hv=f-\alpha v$, drop the resulting nonpositive term from the left, and use $Q_i f=0$ outside $S$. This gives
$$
    \Delta\sum_i W_i\|Q_i v\|^2
       \le \left(\sum_i W_i\|Q_i v\|^2\right)^{1/2}
                  \left(\sum_{i\in S}W_i\|Q_i f\|^2\right)^{1/2}
                         +o_{D;P,\alpha}(1).
$$
Thus the mesh upper limit of the weighted sum of squares is at most $C|S|\|f\|^2_\infty/\Delta^2$. For a bounded test $g$ on $T$ use
$$
       \langle g,f\rangle=\sum_{i\in T}\langle Q_i g,Q_i v\rangle
                                 +\alpha\langle g,v\rangle.
$$
The mesh upper limit of the last term tends to zero with $\alpha$ by the zero-atom argument in [§3 of the time-window proof](WILSON_TEMPORAL_HEAT_SWEEP.md#3-removing-the-zero-atom-at-fixed-volume). In fact the limiting spectral supports of $H$ in centered tests are in $[\Gamma,n]$. The weighted estimate applied to the first term therefore gives
$$
  \limsup_{D\to\infty}|\langle g,f\rangle|
      \le C \sqrt{|T||S|}\,\|f\|_\infty\|g\|_\infty
                              \Delta^{-1} e^{-\gamma L}.            \tag{6}
$$
Use uniform sup bounds for varying tests. Take bounded functions on the original Wilson strips, project onto the cut list and use the support enlargement in §5 of the same proof. This gives exponent $\gamma/\ell$ in physical units. Let $\gamma$ increase to the stated threshold. No uniform inverse of $H$ on the finite-mesh mean-zero space was used.

## 4. Two internal cuts

For $k=2$ put $r=1-\lambda<1/2$. The two weights are equal. We claim that on any bounded sequence $v$ and any neighbors $i,j$,
$$
       \langle Q_i v,Q_j v\rangle
          \ge-r\|Q_i v\|\|Q_j v\|-o_{D;P}(1).                     \tag{7}
$$
The point is that (2) of the time-window proof initially gives only the arithmetic mean of squared norms here.

Indeed, from any purported failure extract the limiting Gram matrices of all words in $Q_i,Q_j$ applied to $v$, using a diagonal sequence at fixed $P$. Take the Hilbert completion modulo null vectors. These two projections act as orthogonal projections $A,B$ there since the norm inequalities, adjoints and idempotent identities pass to the limit on words. Every finite linear combination involves functions of uniformly bounded sup norm. Hence by the lifted hypothesis on the entire list,
$$
                 \|(A+B)z\|^2\ge\lambda\langle z,(A+B)z\rangle .
$$
Let $J:\operatorname{ran} A\oplus\operatorname{ran} B\to\mathcal H$ add the two entries. As $JJ^*=A+B$, the inequality says $\|Jh\|^2\ge\lambda\|h\|^2$ on $\operatorname{ran}J^*$ and thus on $(\ker J)^\perp$. The kernel consists of $(x,-x)$ from the common range. For $u,w$ in the respective ranges orthogonal to that common space, insert $(u/\|u\|,\pm w/\|w\|)$ for nonzero entries. This gives $|\langle u,w\rangle|\le r\|u\|\|w\|$. In $Az,Bz$ the components on the common range agree, contributing a nonnegative term. This proves (7).

Take simply $W_i=e^{2\gamma d(i,S)}$ with circular distance in cut positions. By (7) and positivity at the other offsets,
$$
 \begin{aligned}
 \sum_i W_i\langle Q_i v,Hv\rangle
  &\ge \sum_i W_i\|Q_i v\|^2
       -r\sum_i(W_i+W_{i+1})\|Q_i v\|\|Q_{i+1}v\|-o_{D;P}(1)\\
  &\ge (1-2r\cosh\gamma)\sum_i W_i\|Q_i v\|^2-o_{D;P}(1).
 \end{aligned}
$$
Here $W_i+W_{i+1}\le2\cosh\gamma\sqrt{W_iW_{i+1}}$. Use the inversion above with $\Delta=1-2r\cosh\gamma>0$ to obtain the second bound in (1).

## 5. Sharpness check

Take a spin chain with states $\pm1$ and one-step transition kernel $(1+p x y)/2$, $0<p<1$, with respect to counting measure. Given the two endpoints $a,b$ of a path of three steps, the internal spins $X,Y$ obey
$$
     \mathbb E(X\mid Y,a,b)=r(a+Y),\qquad
     \mathbb E(Y\mid X,a,b)=r(X+b),
             \qquad r=p/(1+p^2).
$$
This follows by multiplying the two incident factors. The centered single-spin spaces are one dimensional, and the two slopes are equal. Thus their correlation is $r$ for every endpoint pair. The two-cut bound holds with $\lambda=1-r$ by the projection argument in §5 of the time-window proof. It cannot hold with larger $\lambda$ since the sum of the centered standardized internal spins has residual-sum eigenvalue $1-r$. Now
$$
           \operatorname{arcosh}(1/(2r))
                    =\operatorname{arcosh}((p+p^{-1})/2)=-\log p
$$
is exactly the thermal exponent per step. Independent products of arbitrary numbers of these chains have the same largest nonconstant correlation, by the tensor product basis, and the same gap. In particular this criterion can be dimension independent and the constant in the two-cut implication is best possible for general cut chains. The Wilson conditional angle itself is still unknown on the required physical scales.


The [exact replay](scripts/wilson_slab_filter_proof.py) and [record](data/wilson_slab_filter_proof.json) include 1,984 Ising conditional means, 8,255 sine autocorrelation positions at 160 and 256 bits, and four finite rings for the one-sided return test. The [24 Lean deductions](UnifiedTheory/Audit/WilsonSlabFilterProof.lean) check scalar and finite algebra. These checks do not certify the analytic inputs or (2) of the time-window proof for Wilson cuts.
