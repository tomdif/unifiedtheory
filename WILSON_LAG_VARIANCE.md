# A variance bound from two opposite pairs at one fixed lag

27 December 2026 (New York) · Proof for review · [Companion diagonal calculation S87](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/scales/vacuum.md) · [Many periods S126](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/scales/interval.md) · [Exact controls and Lean](WILSON_CUT_ENTROPY_TESTS.md) · [Application to cubes](WILSON_ENTROPY_OF_CUBES.md)

## 1. A single thermal law

Let $Q$ be a real, positive semidefinite, self-adjoint transfer in Perron units with strictly positive integral kernels for its positive integer powers. Write $K^v$ for the kernel of $Q^v$, $z(v)=\operatorname{Tr}Q^v$. Use the actual periodic law at an integer clock $s$ divisible by 16. All cut variables $X_i$ are complete spatial records. Set
$$
 m=s/2,\qquad h=s/4,\qquad
 D=\sup_{|f|\le1,\ f=f^{\rm op}}
       \operatorname{Cov}\big(f(X_0,X_h), f(X_m,X_{m+h})\big) .
$$
Here $f$ is real measurable and $f^{\rm op}(x,y)=f(y,x)$. One may impose independent gauge invariance on the two cuts and simultaneous spatial symmetries for the variance bound. The vacuum alternative below uses all gauge-invariant tests without imposing further symmetries.

Use the positive eigenvalues $1=\lambda_0\ge\lambda_1\ge\cdots$ with multiplicity. On their indices define
$$
             p_i=\lambda_i^s/z(s),\qquad X(i)=-s\log\lambda_i.
$$
Assume $\log z(s/4)\le M$ with $M\ge1$, $n=\lceil 8M\rceil$ and $s\ge20000 n^2$. Then
$$
 \boxed{\begin{aligned}
    \operatorname{sd}_p(e^{-X})&\le 10^6 M\sqrt D,\\
    \operatorname{sd}_p(X)&\le 2\cdot10^6 M\sqrt D+2e^{-5M/2},\\
                p_0(1-p_0)&\le 4\cdot10^{12}M^2 D .
 \end{aligned}}                                                     \tag{1}
$$
The last inequality can be vacuous even for very small $D$ when the vacuum has tiny thermal probability. The [entropy argument](WILSON_ENTROPY_OF_CUBES.md) addresses this issue across different **cubes**, always testing the symmetric time period. No additional small-covariance hypothesis at another time on the same spatial box occurs in (1).

All statements apply to the ordinary Wilson kernels. For the abstract statements assume the indicated traces are finite, with the usual cyclic integral and bridge composition laws. All measures and kernels use a common cut reference. No probability kernel at noninteger times is required.

## 2. The two pair laws overlap

For $0<l<s$ integral the joint cut law $\mu_l$ has density
$$
           z(s)^{-1}K^l(x,y)K^{s-l}(x,y).
$$
Choose any even integer $u$ with $s/(5000 n)\le u\le s/(2500 n)$. Then
$$
                \|\mu_h-\mu_{h-u}\|_{\rm TV}\le1/4 .              \tag{2}
$$
Here TV is the supremum over measurable events. We give an elementary finite interpolation proof. Take any real test $|v|\le1$ on a pair and let
$$
 F(w)= z(s)^{-1}\int v(x,y)K^w(x,y)K^{s-w}(x,y)\,dx\,dy .
$$
In the disc about $h$ of radius $s/8$ the kernels are defined in Hilbert–Schmidt norm by spectral powers, omitting zero eigenvalues. The function is holomorphic in the open disc, with $|F|\le e^M$ by Cauchy–Schwarz using $2\Re w,2\Re(s-w)\ge s/4$. On integer points there, $|F|\le1$ by positivity. Truncate the Taylor series after degree $n$. On the interval $[h-R,h+R]$, $R=s/16$, the resulting real polynomial $B$ has uniform error at most $e^M 2^{-n}<1/64$.

Here are details for bounding the polynomial between grid points. Put $U=\sup|B|$ on the interval. For $T(v)=B(h+R\cos v)$ we have $|T(v+iy)|\le U e^{n|y|}$ for real $v,y$ by the maximum modulus principle on multiplying the Laurent polynomial by the appropriate power of $e^{iv}$ in each half-plane. Hence $|T'|\le e n U$ on the real line by Cauchy. Every point in $[-1,1]$ is within $1/(2R)$ of a grid value in the cosine coordinate. The change in angle in $[0,\pi]$ is at most $\pi/(2\sqrt R)$, since $|\cos v-\cos w|\ge2|v-w|^2/\pi^2$ there. Thus
$$
          U\le 1+1/64+\frac{e\pi n}{2\sqrt R}U,\qquad U\le 2.
$$
On $[h-R/2,h+R/2]$ this gives $|B'|\le 8n/R$. Consequently
$$
           |F(h)-F(h-u)|\le 2/64+128/2500<1/4 .
$$
This proves (2), including for tests that can depend on the system.

## 3. A product of three likelihood comparisons

Write $D_l$ for the analogous covariance at lag $l$. For $l=h-u$ one has $D_l\le D_h=D$. Place the shorter arcs concentrically within the longer ones. Conditional on all four outer endpoints the two interiors are independent bridges. Replacing each inner test by its conditional mean given its own two outer endpoints preserves the covariance and the listed symmetries. This is why $u$ is even.

For $k=s-l$ use
$$
           R_{k,a}(x,y)=K^{k+a}(x,y)/K^k(x,y),
               \qquad c_a=\mathbb E_p\lambda^a=z(s+a)/z(s).
$$
For every integer $a\ge1$,
$$
         \mathbb E_{\mu_l}|R_{k,a}-c_a|
                      \le\sqrt{D_l\,\operatorname{Var}_p(\lambda^a)} .
                                                                    \tag{3}
$$
Indeed center any admissible test by $\mu_l f$ and form the symmetric operator $A$ with kernel $(f-\mu_l f)K^l$. Its opposite covariance is $z(s)^{-1}\operatorname{Tr}(A Q^{m-l} A Q^{m-l})$. In a real eigenbasis keep only the nonnegative diagonal contributions $z(s)^{-1}\sum_i |A_{ii}|^2\lambda_i^{2(m-l)}$. The difference of integrals against $f$ is $z(s)^{-1}\sum_i A_{ii}\lambda_i^{k}(\lambda_i^a-c_a)$. Cauchy–Schwarz proves (3) by taking the sign of the ratio difference. This sign has the required symmetries. This is the centered form of the argument in S87.

Now fix $k=s-h$, $V=\operatorname{Var}_p(\lambda^u)$ and $a=c_u$. Pointwise,
$$
     R_{k,2u}=R_{k,u}R_{k+u,u},\qquad c_{2u}=a^2+V .
$$
The first and second factors have expectations $a$ under $\mu_h$ and $\mu_{h-u}$ respectively. Under $\mu_h$ the product has expectation $a^2+V$. Its bound in (3) uses $\operatorname{sd}_p(\lambda^{2u})\le2\sqrt V$ by the Lipschitz bound on squaring in $[0,1]$. On the common part of the two measures, of mass at least $3/4$, the integral of
$$
   |R_{k,u}-a|+|R_{k+u,u}-a|+|R_{k,2u}-(a^2+V)|
$$
is at most $4\sqrt{D V}$. At some point all three errors therefore have sum at most $10\sqrt{D V}$, with the zero case understood almost everywhere on the common part. By the product identity, using $a\le1$ and bounding the product of the first two errors by a quarter of the squared sum,
$$
                 V\le10\sqrt{D V}+25D V,\qquad V\le400D.           \tag{4}
$$
For the last step use $D\le1/50$ or the trivial bound $V\le1$. In particular no reciprocal likelihood is estimated on a rare set. Only *positive* extensions of the long arc enter.

## 4. Returning to the energies and the vacuum

Put $r=u/s$. The map $w\mapsto w^{1/r}$ on $[0,1]$ has Lipschitz constant $1/r\le45000 M$. Use (4) and the independent-copy formula for variance to get the first line of (1). The map $w\mapsto\min(-\log(w)/r,8M)$ with its continuous endpoint convention has Lipschitz constant $e^{8Mr}/r\le90000M$. Also
$$
     \Pr_p(X>x)\le e^{M-3x/4},\qquad
     \mathbb E_p[(X-8M)_+^2]\le(32/9)e^{-5M}.
$$
This follows by exponential Markov at $3/4$ and tail integration. Adding the resulting error in standard deviation proves the second line.

For the last line suppose a second level exists. For any real single-cut test $|b|\le1$, its opposite covariance is at most $2D$, by taking $(b(x)+b(y))/2$ in the lag test. The cross terms are nonnegative by the trace expansion. Let $\psi_0,\psi_1$ be real orthonormal eigenvectors for the two leading levels and set
$$
       A_0=\int|\psi_0^2-\psi_1^2|,\qquad B_0=\int|\psi_0\psi_1|.
$$
The signs of the integrands before taking absolute values are allowed in the unrestricted test. The first sign gives opposite covariance at least $p_0p_1 A_0^2/(p_0+p_1)$ by retaining two diagonal terms about the mean. The second gives at least $2\sqrt{p_0p_1}B_0^2$ from the off-diagonal terms. Since $2\le A_0+2 B_0$, we get $p_1\le4D$, as in the [sign argument S48](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/scales/mixing.md).

If $p_0<8D$ we are done. Otherwise $\lambda_1^s=p_1/p_0\le1/2$, so $\operatorname{Var}_p(e^{-X})\ge p_0(1-p_0)/4$ by retaining pairs including the vacuum. This proves the last line of (1). A point mass needs no estimate. The constants have not been optimized.
