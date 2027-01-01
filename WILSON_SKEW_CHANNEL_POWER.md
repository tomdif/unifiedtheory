# Linear dependence on the number of transmitted modes

28 December 2026 · Theorem for review · [Small balls](WILSON_SKEW_SMALL_BALLS.md) · [Matching](WILSON_HALF_RANK_INFORMATION.md) · [Wilson application](WILSON_REFLECTION_ORBIT_GAP.md)

Let $(A,C),(B,D)$ be independent copies of a pair, with input and output marginals $\mu,\nu$. Use $K h(a)=\mathbb E[h(C)\mid A=a]$. Suppose $u(A,B),v(C,D)$ are vectors in a common separable real Hilbert space with norms bounded by one, and $v$ is skew in its arguments. Write
$$
                 \epsilon=1-|\mathbb E\langle u(A,B),v(C,D)\rangle|.
$$
For complex vectors one may put the modulus around the complex expectation by a constant change of phase followed by realification. Only the function at the output needs to be skew.

## 1. Singular values

Suppose $K$ is compact, $0<\rho<1$, and $d_\rho$ counts its singular values strictly above $\rho$, including the constant mode. Then
$$
          \boxed{\displaystyle\epsilon\ge\frac{1-\rho^2}{32 d_\rho}.} \tag{1}
$$
Use the row $F(c)=v(c,\cdot)$ of [the first link](WILSON_SKEW_SMALL_BALLS.md). Given $A,D$, the conditional means of $u$ and $v$ factor in their pairing, since $B,C$ are conditionally independent. Put $w(a,d)=\mathbb E[u(a,B)\mid D=d]$. Then
$$
 1-\epsilon
    =\left|\mathbb E\langle w(A,D),(K F)(A)(D)\rangle\right|
    \le\|K F\|,\qquad 1-\|K F\|^2\le 2\epsilon .
$$
The conditional law of $B$ here uses $D$ from its own pair. Now let $P$ project onto the selected right singular space on $L^2(\nu)$. Since $K^*K\le\rho^2 I+(1-\rho^2)P$, equations (3) and (4) of that link give, at every $t>0$,
$$
    1-\frac{2\epsilon}{t}\le\operatorname{Tr}(G_t K^*K)
               \le\rho^2+(1-\rho^2)4t d_\rho .
$$
Use $t=1/(8d_\rho)$ to obtain (1). The positive feature kernel is essential to this proof. Merely applying the [low-rank approximation](WILSON_SKEW_RANK.md) leaves a square of the rank in the denominator.

More generally let $\sigma_i$ be the decreasing singular values. Taking $t=1/(4m)$ for an integer $m\ge1$ gives
$$
     \epsilon\ge\frac{1}{8m^2}\sum_{i=1}^m(1-\sigma_i^2).           \tag{2}
$$
In a right singular basis the diagonal entries of $G_t$ lie between 0 and $1/m$, with sum at most one. Filling the first $m$ places maximizes the upper estimate for the trace. Extend by zero singular values as needed. At $m=2d_\rho$ this gives (1).

## 2. Ordinary mutual information

With natural logarithms write $I=I(A;C)$. Then
$$
      \boxed{\displaystyle
         \epsilon\ \ge\ c_0 e^{-I},\qquad
                c_0=\frac{2}{e}(1-1/\sqrt2).}                      \tag{3}
$$
The infinite-information case is immediate. Otherwise write $p(a,c)$ for the density ratio relative to the marginals. Change the overall sign so the correlation is nonnegative. With $\nu$ on each output variable,
$$
 \epsilon=\int p(a,c)\,[1-\langle w(a,d),v(c,d)\rangle]\,
                              d\mu(a)d\nu(c)d\nu(d).
$$
The bracket is nonnegative. Lower the multiplier to $\min(p(a,c),p(a,d))$ and decompose the minimum into layers of sets $J=\{c:p(a,c)>z\}$ at fixed $a,z$. On each positive-mass layer take $C,D$ independent conditional on $J$. Then
$$
 \mathbb E\langle w(a,D),v(C,D)\rangle
   =\tfrac12\mathbb E\langle w(a,D)-w(a,C),v(C,D)\rangle
   \le 1/\sqrt2 .
$$
Indeed the expected squared difference is twice the variance, at most two. The resulting bound is
$$
   \epsilon\ge(1-1/\sqrt2)
     \int\min(p(a,c),p(a,d))\,d\mu(a)d\nu(c)d\nu(d).
$$
The one-row estimate of [the matching argument](WILSON_HALF_RANK_INFORMATION.md#1-how-well-can-two-matches-be-assigned) gives the integral at least $(2/e)e^{-I}$, proving (3). This estimate uses only one common row. The exponent two in the general assignment problem can be sharp because an arbitrary decision rule need not be a pairing of bounded skew observables.

## 3. Sharp powers

For a uniform letter on $N$ symbols copied noiselessly let $u=v$ be the sign of the ordering of two letters, zero if equal. Then $\epsilon=1/N$, $d_\rho=N$, $I=\log N$. Thus neither power of $d_\rho$ nor the coefficient of $I$ in the exponent can be reduced with a universal positive prefactor. One can instead mix in independent refreshment with probability $N^{-2}$ on each letter to get strictly positive joint densities, changing the loss by at most $2N^{-2}$ and only lowering $I$. These examples concern the abstract channel. No numerical coefficient in (1) or (3) is claimed optimal.
