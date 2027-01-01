# One Jacobi coefficient sequence and the physical gap

27 December 2026 (New York) · Conditional proof for review · [Local moments and assumptions](WILSON_LOCAL_EVENT_SPECTRUM.md) · [Finite checks](WILSON_LOCAL_HANKEL.md)

## 1. Result

Use the strict unselected OS word space and reconstruction assumptions of the local moment proof. Let $g$ be the infimum of the positive spectrum there, $+\infty$ for none. Fix a positive physical time $\ell$, and for a moment sequence $(s_k)_{k\ge0}$ put
$$
 D_0=1,\qquad D_n=\det(s_{i+j})_{i,j=0}^{n-1},\qquad
                  a_n=\frac{\sqrt{D_{n-1}D_{n+1}}}{D_n}
           \quad(n\ge1).                                           \tag{1}
$$
Use $a_n=0$ once the denominator vanishes. Take continuum moments or common ordered limits **at fixed order before sending $n$ to infinity**. For the pure continuum sequence (2) of [the local moment proof](WILSON_LOCAL_EVENT_SPECTRUM.md#2-a-pure-continuum-moment-sequence-from-ordered-smearings) one has
$$
             \boxed{\quad \lim_{n\to\infty}4a_n=e^{-\ell g} .\quad} \tag{2}
$$
For the bounded event sequence (3) there with integer $\ell$, or for almost every single event (4) there after fixing the limit, one has
$$
             \boxed{\quad e^{-\ell g}\le4\liminf_{n\to\infty}a_n
                                                    \le 1 .\quad} \tag{3}
$$
In particular **any subsequence** on which $4a_n\le q<1$ gives the full selected Wightman gap
$$
                          m\ge \ell^{-1}\log(1/q)                   \tag{4}
$$
for $0<q<1$. In the case of (3) it suffices to prove the bound for just **one common ordered limiting sequence of moments** for the average of events. The single-event version needs the qualifying parameter at the chosen limit. Changing the limiting sequence with $n$ is not justified in (3).

The assertions use two spectral results as outside theorems, the Denisov–Rakhmanov theorem for a full interval and Remling's lower bound when the absolutely continuous part covers a subinterval. Both are stated with the conventions used here in [C. Remling, *Uniqueness of reflectionless Jacobi matrices and the Denisov–Rakhmanov theorem*, Theorems 1.1 and 1.4](https://arxiv.org/pdf/1006.2780). No assertion of new orthogonal polynomial theory is intended.

## 2. The operator and the interval

The limiting measure $\eta$ on $[0,1]$ has the stated moments. If it has finite support, its monomials become linearly dependent, and (1) eventually gives zero. By the positive-density assertion of the local moment proof this is possible for the sequences in (2)–(3) only if $g=\infty$. This includes the zero measure. In the pure continuum case $g=\infty$ gives at most an atom at one.

For infinite support the monic orthogonal polynomial of degree $n$ has squared norm $h_n=D_{n+1}/D_n$ by orthogonalization or a Schur complement. The normalized polynomials $p_n$ with positive leading coefficient are an orthonormal basis, since polynomials approximate continuous functions uniformly on the interval. Multiplication by $x$ in this basis is a half-line Jacobi matrix $J$ with
$$
       xp_n=a_{n+1}p_{n+1}+b_n p_n+a_n p_{n-1},\qquad
       b_n=\int x p_n^2\,d\eta ,
$$
where the last term is omitted at $n=0$. Comparing leading coefficients gives $a_n=\sqrt{h_n/h_{n-1}}$, exactly (1). We have $0\le J\le I$. The spectral measure of the first basis vector is $\eta/s_0$.

Set $r=e^{-\ell g}$. When $r>0$ the pure continuum measure has positive density almost everywhere in $(0,r)$, no spectrum outside $[0,r]\cup\{1\}$, and at most an isolated simple point at one if $r<1$. Its essential spectrum is $[0,r]$. The operator $(4/r)J-2I$ therefore has essential spectrum $[-2,2]$ and absolutely continuous density positive almost everywhere there. Theorem 1.1 of the cited paper gives $4a_n/r\to1$ and $4b_n/r-2\to0$. In particular
$$
                        b_n\longrightarrow r/2 .                  \tag{5}
$$
These conclusions also apply to the pure continuum one-parameter combination for almost every parameter.

For the event measures, their absolutely continuous part is positive almost everywhere in $(0,r)$, with no assertion on the extra part in $[r,1]$. Apply Theorem 1.4 to $[0,r]$ with midpoint $r/2$ and half-width $2(r/4)$. Equivalently apply it first on compact interior intervals and take their lengths up to $r$. This gives the first inequality of (3). For the second, the monic Chebyshev polynomial $2^{1-2n}T_n(2x-1)$ has sup norm $2^{1-2n}$ on $[0,1]$. Hence
$$
       \prod_{k=1}^n a_k=\sqrt{h_n/h_0}\le 2\cdot4^{-n} ,
$$
so $\liminf a_n\le1/4$. The latter argument also covers $r=0$ for an infinite event spectrum. In particular if the selected gap vanishes then $g=0$ and the full-interval theorem gives $a_n\to1/4,\ b_n\to1/2$ also for the event measures. Any failure of either required limit implies a positive gap, even if no particular rate of convergence had been predicted.

## 3. A quantitative consequence of overshooting the limit

There is also a bound using **large**, rather than small, off-diagonal coefficients. In either setting of (2)–(3),
$$
      \boxed{\qquad 4\limsup_n a_n\ \le\
                1+\sqrt{1-e^{-2\ell g}} .\qquad}                  \tag{6}
$$
For infinite support, compare the quadratic forms of $J$ on a real nonnegative vector $u$ and on $((-1)^j u_j)_j$. Since $0\le J\le I$, subtraction gives
$$
                      4\sum_k a_k u_{k-1}u_k\le\|u\|^2 .
$$
Take a subsequence with $a_n\to A=\limsup a_n$. On either side of that bond put entries $1,t,t^2,\ldots,t^L$ going outwards, zero elsewhere, with $0<t<1$. For each fixed $L$ all other involved coefficients have lower limit at least $r/4$ by §2. Take the subsequence limit and then $L\to\infty$ to get
$$
             4A+\frac{2rt}{1-t^2}\le\frac{2}{1-t^2}.
$$
For $0<r<1$ put $t=r/(1+\sqrt{1-r^2})$. This proves (6), with the limiting choices $t\uparrow1$ at $r=1$ and $t\downarrow0$ at $r=0$. Finite support is immediate. Hence infinitely many $4a_n\ge1+\delta$, $0<\delta<1$, imply the quantitative lower bound $-\log(1-\delta^2)/(2\ell)$.

## 4. A polynomial map for a prescribed threshold

For either moment sequence, form another by the polynomial substitution
$$
          y=4x(1-x),\qquad
          s'_n=4^n\sum_{j=0}^n(-1)^j{n\choose j}s_{n+j}.           \tag{7}
$$
If $g\le (\log2)/\ell$ then $r\ge1/2$ and the interval $(0,1/2)$ on which the density is positive almost everywhere maps monotonically onto $(0,1)$. The image measure is supported in $[0,1]$ with positive density almost everywhere. Consequently the Jacobi coefficients for $s'_n$ must satisfy
$$
                          a'_n\to1/4,\qquad b'_n\to1/2.             \tag{8}
$$
Any failure of these limits gives a selected gap of at least $(\log2)/\ell$, independent of the size of a persistent deviation. When $g>(\log2)/\ell$ the pure continuum case has limits $r(1-r)$ and $2r(1-r)$ by the same full interval theorem on $[0,4r(1-r)]$, if $r>0$. For $r=0$ use the finite support convention for $a'_n$.

More generally put $p_k(x)=(1-T_k(1-2x))/2$ with integer $k\ge2$. This maps $[0,1]$ into $[0,1]$ and maps $(0,\sin^2(\pi/(2k)))$ increasingly onto $(0,1)$. The same test with $s'_n$ the moments of $p_k(x)$ has threshold $-\ell^{-1}\log\sin^2(\pi/(2k))$. Each fixed order uses only finitely many ordinary correlation moments. The integers in these transforms can grow very rapidly and cancellations in the determinants can be severe.

## 5. Interpretation and a version without determinants

For the event average with $\ell=t$ one can use $Q_t$ on the antipodal cut pair under the [pair translation hypotheses](WILSON_PAIR_TRANSLATION.md). Take the direct sum over recipes of this operator and the vector with components $2^{-j/2}v_{\mathcal A_j}$. Its fixed moments converge to the event moments in the same ordered limit. This follows first on a finite prefix of recipes and then by the uniform geometric tail since $Q_t$ is contractive. At each fixed order with positive limiting determinants one can therefore compute $a_n$ by ordinary orthogonalization of the successive predictions. If $w_0$ is the normalized initial vector, then
$$
 b_j=\langle w_j,Q_t w_j\rangle,\qquad
       a_{j+1}=\|(I-\Pi_{0:j})Q_t w_j\|,\quad
       w_{j+1}=(I-\Pi_{0:j})Q_t w_j/a_{j+1},
$$
where $\Pi_{0:j}$ projects on the span already obtained. These formulas apply before any breakdown. The fixed-order quantities converge by continuity of the Gram operations. A finite-cutoff breakdown alone says nothing about the limit as the order grows.

Thus even a sparse improvement on a normalized residual can suffice. In particular a ratio approaching $1/4$ at any rate in a gapless control is consistent with this criterion. No uniform strict improvement for the actual Wilson residuals has been proved here. Earlier-order coefficients by themselves cannot give such an inference.

