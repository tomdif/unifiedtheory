# The information added by a single time cut

27 December 2026 (New York) · Finite inequality and conditional continuum proof for review · [Second reading of the middle cut](WILSON_SECOND_READING.md) · [Threshold examples](WILSON_PREDICTION_THRESHOLD.md) · [Passage to selected fields](WILSON_LOCAL_TO_SELECTED.md)

## 1. Four cuts on the original periodic Wilson cube

Consider the exact Wilson cubes used for the local field limits. Write $s=PD$ for the side in ticks with $s$ even, $D$ ticks per physical unit. Fix a positive integer $\ell$ and put $d=\ell D$. Use the complete fine spatial cuts $X_t$ at tick $t$ modulo $s$. No choice of auxiliary bare coefficients, rectangular pressure bounds, extra temporal periods or convergence of a finite-volume transfer spectrum enters the following test.

For each **fixed** integer $j\ge0$ in turn use the following four variables, with $P$ sufficiently large for the displayed order:
$$
       W=X_{s/2},\qquad U=X_{(j-1)d},\qquad
                    X=X_{jd},\qquad Y=X_{(j+1)d}.
$$
For any real $A=A(X,W)$ with $|A|\le1$ put
$$
 \begin{aligned}
       D_j(A)&=\mathbb E\operatorname{Var}(A\mid U,W),\\
       R_j(A)&=\mathbb E\operatorname{Var}(A\mid U,Y,W),\\
       e_j(c)&=\sup_{|A|\le1}\{cD_j(A)-R_j(A)\}.                    \tag{1}
 \end{aligned}
$$
The measures and these functionals depend on both $P,D$. The suprema are taken on the finite lattices. Tests can be restricted to independent spatial gauge invariance on the two records, by using the transfer kernel with Gauss projection for the conditional means below. One may always use all tests. In particular **$A$ does not read the two adjacent cuts**. Both variances are ordinary integrated prediction errors in one law. The second conditions on one additional cut. The first conditioning already reveals the opposite anchor, allowing a persistent phase to be predictable.

Our new sufficient **open Wilson estimate** for a positive physical gap is that for one constant $1/2<c<1$ and this one $\ell$,
$$
           \boxed{\quad
             \limsup_{P\to\infty}\limsup_{D\to\infty} e_j(c)=0
                                \qquad(j=0,1,2,\ldots).\quad}       \tag{2}
$$
Use the actual ordered subsequences of the reconstruction. No uniformity in $j$ is required. All the geometries have two consecutive short spacings $\ell$ and a remote pin. After translating the central cut to time zero, the pin is at $P/2-j\ell$ in physical units. No assertion is made that checking just $j=0$ gives (2).

Under the reconstruction, approximation and sampling hypotheses of [the local passage](WILSON_LOCAL_TO_SELECTED.md#1-statement), (2) implies the selected mass bound
$$
       \boxed{\qquad m\ \ge\ \frac{1}{2\ell}\log\frac c{1-c} .\qquad}       \tag{3}
$$
Only positive energy is estimated. No small-covariance hypothesis on the observed cuts themselves is imposed. In particular the limiting connected correlation of an unselected reading need not tend to zero.

## 2. A finite bound for a difference of reflected correlations

Let $F$ be any bounded positive-time reading of a finite Wilson cylinder, $|F|\le1$. Write
$$
    C(a)=\mathbb E[(\Theta F)\tau_a F],
$$
where $\Theta$ includes complex conjugation, reflection is about time zero, and $\tau_a$ shifts by $a$ ticks. For integer $n\ge1$ require that $F_n=\tau_{nd}F$ lies strictly between $nd$ and $s/2-d$, including its links. The result also holds with the natural closed-end convention for spatial cuts. Set $q=(1-c)/c$. Then
$$
 \boxed{\displaystyle
   C(2nd)-C(2(n+1)d)
        \le q^n+\frac{2}{c(1-c)}\sum_{j=0}^{n-1} q^j e_j(c) .}          \tag{4}
$$
For real readings omit the 2 in front of the error sum.

To prove this, reveal the anchor $W$ and then the cuts $X_{-d},X_0,\ldots,X_{nd}$ in succession. By the circular transfer factorization the conditional mean after revealing the $j$-th cut is
$$
                M_j=\mathbb E[F_n\mid W,X_{jd}]\qquad(-1\le j\le n).
$$
Indeed these endpoints separate the arc containing the reading from the earlier revealed cuts. This includes cylinder readings with time links in the arc by conditioning on the spatial cuts alone. The $M_j$ form a martingale in the growing list and all have modulus at most one. Put $a_j=\|M_j-M_{j-1}\|_2^2$. In particular $a_n\le1$.

At $0\le j<n$ use $A=M_j$. Write $P_-$ for conditioning on $(U,W)$ and $P_+$ on $(U,Y,W)$. We have
$$
 \begin{aligned}
   D_j(A)&=a_j,\qquad
     \|P_+ A-P_- A\|_2^2=a_j-R_j(A),\\
   \|M_{j+1}-M_{j-1}\|_2^2&=a_j+a_{j+1},\\
   a_j&=\langle M_j-M_{j-1},M_{j+1}-M_{j-1}\rangle\\
      &=\langle P_+ M_j-M_{j-1},M_{j+1}-M_{j-1}\rangle .
 \end{aligned}
$$
For complex $A$ use conditional squared norm about the mean, the sum of the two real variances. Cauchy–Schwarz gives
$$
       R_j(A)\le\frac{a_j a_{j+1}}{a_j+a_{j+1}},
$$
with zero for a zero denominator. By (1) applied separately to the real and imaginary parts, $c a_j\le R_j(A)+2e_j(c)$. For $x,y\ge0$,
$$
    \frac{xy}{x+y}\le c^2 x+(1-c)^2 y,
 \qquad (x+y)(c^2x+(1-c)^2y)-xy=(cx-(1-c)y)^2.
$$
It follows that
$$
                a_j\le q a_{j+1}+\frac{2e_j(c)}{c(1-c)} .          \tag{5}
$$
Iteration gives the desired bound on $a_0$.

## 3. Why this controls energy differences

The two halves of the ring are conditionally independent given $(X_0,W)$, and the conditional laws are reflections of each other. Thus
$$
                 \|M_0\|_2^2=C(2nd).
$$
For $M_{-1}$ keep the same $W$. Use reflection positivity about the site plane $-d$ with opposite plane $s/2-d$. Both records $X_{-d},W$ are in the **closed negative half**. The reading $F_n$ is in the positive half by the padding condition. Therefore for every function $B$ of those two records,
$$
      |\mathbb E[\overline B F_n]|^2
              \le \mathbb E[(\Theta_{-d} F_n) F_n]\,
                           \|B\|_2^2
              = C(2(n+1)d)\,\|B\|_2^2.
$$
Indeed reflection Cauchy–Schwarz bounds the second factor by the reflected pairing of $B$ and ordinary Cauchy–Schwarz bounds that by its squared norm. Take $B=M_{-1}$ to get $\|M_{-1}\|_2^2\le C(2(n+1)d)$. Now $C(2nd)-C(2(n+1)d)\le a_0$ by martingale orthogonality, proving (4). This step uses the location of the remote cut on the correct side of the shifted reflection plane. It would be incorrect to equate $\|M_{-1}\|^2$ with the shifted diagonal while keeping the same $W$.

For every bounded local family on the refining cubes, the difference bound survives the ordered limits for **each fixed** $n$. As in [the reflected measure argument](WILSON_LOCAL_TO_SELECTED.md#2-a-difference-test-that-tolerates-stationary-weight), extract all fixed-delay pairings on a common subextraction. The resulting $C(2nd)$ have representation $\int x^n\,d\mu(x)$ with $\mu\ge0$ on $[0,1]$, $x=e^{-2\ell E}$. The spectral variable before this limit is the signed transfer energy difference. Positivity and uniform bounds on the next moment for each $n$ justify moment passage and boundedness of all the limiting moments excludes $x>1$. Thus
$$
                 \int x^n(1-x)\,d\mu(x)\le q^n .
$$
A positive mass in any closed subinterval of $(q,1)$ contradicts this as $n\to\infty$. This proves the open positive-energy exclusion required in (1) of [the local passage](WILSON_LOCAL_TO_SELECTED.md#1-statement). If that exclusion failed along some mesh and period sequence, impose the vanishing errors for successively many fixed $j$ along it before extracting the moments. The stationary atom at 1 is unrestricted. The bounded approximation and reconstruction inputs of that passage now give (3).

There is a generalization with $c_j\in(0,1)$ fixed separately at each position and the same vanishing errors there. Replace $q^n$ by $\prod_{j<n}(1-c_j)/c_j$ after taking the ordered limits. A sufficient condition for a gap of at least $m>0$ is then
$$
            \limsup_{n\to\infty}\frac1{2n\ell}
                      \sum_{j<n}\log\frac{c_j}{1-c_j}\ge m.
$$
It suffices to take the moment test along a subsequence achieving this upper limit. The generalization with specified $c_j$ uses only (5).
