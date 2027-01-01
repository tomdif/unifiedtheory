# An equally spaced Euclidean test for the mass edge

24 December 2026 AST · New criterion for review · [Rest channels](WILSON_REST_CHANNELS.md) · [Progress and limitations](WILSON_MASS_GAP_PROGRESS.md)

## 1. What to test

Suppose that at each cutoff $k$ we have a normalized positive sequence
$$
    m_{k,j}=\int_{[0,1]}s^j\,d\nu_k(s),\qquad m_{k,0}=1,\qquad
                      m_{k,j}\longrightarrow m_j
                       \quad\text{for every fixed }j.                \tag{1}
$$
Here $\nu_k$ is a probability measure. Equivalently for our purposes the sequence can come from a positive contraction $T_k$ on a Hilbert space with a unit vector $\psi_k$, by $m_{k,j}=\langle\psi_k,T_k^j\psi_k\rangle$. Take a constant sequence of cutoffs for an infinite-volume or continuum calculation. By compactness and polynomial density there is a unique weak limit $\nu$ on $[0,1]$. Put $q=\sup\operatorname{supp}\nu$.

The intended example is
$$
        m_j=\frac{B(t_0+j\delta)}{B(t_0)},\qquad
        B(t)=\int e^{-tE}\,d\rho(E),\qquad
        q=e^{-\delta m_B},\qquad m_B=\inf\operatorname{supp}\rho       \tag{2}
$$
with $0<B(t_0)<\infty$, $\delta>0$ fixed in **physical units**. Thus $\nu$ is the law of $e^{-\delta E}$ under the tilted probability $e^{-t_0 E}d\rho(E)/B(t_0)$. A connected vacuum correlation uses the vacuum-subtracted vector. The spacing on lattice $k$ can be a whole number of transfer steps with physical duration tending to $\delta$. A shift by $t_0/2$ on each vector produces the tilt. One must actually establish (1) and identify its limit. In a finite-temperature trace, backward propagation cannot simply be treated as powers of a positive contraction.

Form two $n$ by $n$ real symmetric matrices, $0\le i,j<n$,
$$
 H_{ij}=h_{i+j},\quad A_{k,ij}=h_{i+j}m_{k,i+j},
             \qquad h_l=4^{-l}\binom{2l}{l}.                         \tag{3}
$$
Let $\lambda_1\le\cdots\le\lambda_n$ be the generalized eigenvalues of $A_k$ relative to $H$. Use
$$
     D(q)=\frac2\pi\arccos\sqrt q,\qquad
     L_{k,n}(\alpha)=\frac1n\sum_{i=1}^{\lfloor\alpha n\rfloor}\lambda_i,
                                  \qquad 0<\alpha<1.
$$

**Theorem.** Along **every** diagonal $n=n_k\to\infty$,
$$
 \begin{array}{ll}
   L_{k,n}(\alpha)\longrightarrow 0            &\text{if }\alpha\le D(q),\\
   \liminf_k L_{k,n}(\alpha)>0                &\text{if }\alpha>D(q).
 \end{array}                                                        \tag{4}
$$
Thus even a subsequence with $L_{k,n}(\alpha)\to0$ gives
$$
           q\le\cos^2(\pi\alpha/2),\qquad
           m_B\ge-\frac{2}{\delta}\log\cos(\pi\alpha/2) .             \tag{5}
$$
The second inequality uses (2). There is no rate assumption in (1), no requirement on the size of the residue at the threshold and no regularity assumption on the spectral measure. The test tolerates some spurious spectral weight extending all the way to $s=1$ at **every finite cutoff**. For fixed $\nu$ one may count eigenvalues tending to zero at a prescribed subexponential tolerance instead, see §4.

For a total family of connected vacuum vectors with positive summable weights, $m_B$ is the full physical gap $m$. For the generic local even scalar, the complete scalar family or the rest detector of [the companion argument](WILSON_REST_CHANNELS.md#8-ordinary-local-euclidean-measurements), $m\le m_B\le 2m$ under its assumptions. In that case (5) gives $m\ge-\delta^{-1}\log\cos(\pi\alpha/2)$. An arbitrary one-loop measurement lacks the upper comparison $m_B\le2m$.

The theorem converts the unknown into a subspace estimate. **We do not have that estimate for the four-dimensional Wilson scaling limit.** Construction and identification of that limit are also open here.

## 2. A fixed reference space

Let $\omega$ denote the arcsine probability $dx/(\pi\sqrt{x(1-x)})$ on $[0,1]$. With $x=(1+\cos\theta)/2$ and $\theta$ uniform on $[0,\pi]$, $\int x^l\,d\omega=h_l$ by expanding $\cos^{2l}(\theta/2)$. Thus $H$ is strictly positive. For polynomials $P$ of degree $<n$ the two forms are
$$
 \|P\|^2=\int|P(x)|^2\,d\omega(x),\qquad
 G_k[P]=\int\!\int |P(sx)|^2\,d\omega(x)d\nu_k(s).                   \tag{6}
$$
In the transfer model the latter is $\int\|P(xT_k)\psi_k\|^2d\omega(x)$. One can replace the integral in $x$ by the equal-weight average on $n$ nodes
$$
         x_{n,j}=\cos^2\left(\frac{(2j-1)\pi}{4n}\right),
                         \qquad 1\le j\le n.                        \tag{7}
$$
This quadrature is exact through degree $2n-1$. Expand in cosines of the angle and sum the finite progression, whose real part vanishes at each frequency $1,\ldots,2n-1$.

Write $C_0=1$, $C_j(x)=\sqrt2\cos(j\arccos(2x-1))$ for $j>0$. These form an orthonormal polynomial basis, with $\sum_{j<n}|C_j(x)|^2\le2n-1$. Hence the normalized matrix in this basis has trace at most $2n-1$ and
$$
             \max_{[0,1]}|P|^2\le(2n-1)\|P\|^2.                     \tag{8}
$$
The generalized eigenvalues in (3) are exactly the ordinary eigenvalues in this basis. The sum of the bottom $l$ eigenvalues equals the minimum of $\sum_{i=1}^l G_k[P_i]$ over orthonormal lists for the reference form. In an eigenbasis the list assigns weights between zero and one to the eigenvalues with sum $l$, and the smallest possible sum is attained by the bottom eigenvectors. **A trial list is sufficient** for the implication (5). There is no need to invert a monomial matrix on the physical system.

## 3. Finite bounds and the diagonal limit

For $0<r<1$ put $b_n(r)=\#\{j:x_{n,j}>r\}$. Then $|b_n(r)-nD(r)|\le1$. In the following bounds the probability measure can be different at every $n$.

**Lower bound.** Fix $0<r'<r<1$. The subspace of polynomials vanishing on the nodes above $r'$ has dimension $n-b_n(r')$. Quadrature applied to $x|P|^2$ gives on this subspace
$$
       \int x|P|^2\,d\omega\le r'\|P\|^2,\qquad
       \int_{[0,r]}|P|^2\,d\omega\ge (1-r'/r)\|P\|^2 .
$$
For $s>0$ the law of $sx$ under $\omega$ has density $1/(\pi\sqrt{y(s-y)})$ on $(0,s)$. If $s\ge r$, this dominates the reference density on $(0,r)$. Consequently all but at most $b_n(r')$ eigenvalues are at least $(1-r'/r)\nu_k([r,1])$. In particular
$$
 L_{k,n}(\alpha)\ \ge\
     \left(\frac{\lfloor\alpha n\rfloor-b_n(r')}{n}\right)_+
                       (1-r'/r)\nu_k([r,1]).                        \tag{9}
$$
If $\alpha>D(q)$, choose $r'<r<q$ with $D(r')<\alpha$. This includes $q=1$. The open relative set $(r,1]$ has strictly positive limiting mass, giving the lower assertion in (4).

**Upper bound.** Fix $0<u<v<1$ and an integer $1\le d<n$. Put $l=n-d$. Use $P$ of degree $<l$ vanishing on all $l$-point nodes at or below $v$. The possible $P$ form a space of dimension $b_l(v)$, by interpolation. In the $n$-dimensional space take $Q(x)=(x/v)^dP(x)$. The first moment of $x$ under $|P|^2d\omega/\|P\|^2$ exceeds $v$ by quadrature for nonzero $P$. Jensen's inequality for $x^{2d}$ gives $\|Q\|^2\ge\|P\|^2$. Uniformly in $s\le u$, (8) now gives
$$
       \int |Q(sx)|^2\,d\omega(x)
                   \le 2l(u/v)^{2d}\|Q\|^2 .
$$
For $s>u$ control the **sum** over an orthonormal trial list by extending it to an orthonormal basis. The sum of squares at each point is at most $2n-1$, by basis invariance and (8). Hence for $\lfloor\alpha n\rfloor\le b_l(v)$,
$$
            L_{k,n}(\alpha)\le 2l(u/v)^{2d}+2\nu_k((u,1]).          \tag{10}
$$
If $\alpha<D(q)$ choose $q<u<v<1$ with $D(v)>\alpha$ and $d=\lfloor\sqrt n\rfloor$. The first term tends to zero, and $\nu_k([u,1])\to0$ by weak convergence. For $\alpha=D(q)\in(0,1)$ approach from below. The eigenvalues through index $\lfloor\alpha n\rfloor$ are at most $2/(1-\alpha)$ by the trace bound, so the missing fraction costs arbitrarily little. This proves (4), including the extreme cases $q=0,1$ for $0<\alpha<1$.

This proof uses only fixed-order convergence to pass the inequalities on the spectral probabilities. It does require true positive forms at each cutoff for the trial estimates. If the normalized matrices in the $C_j$ basis are perturbed by Hermitian errors of trace norm $o(n)$, (4) still holds by the trial-list characterization. Small entrywise errors in the original samples need not give this control.

## 4. Fixed-measure limits

Here hold $\nu_k=\nu$ fixed. If $0<\varepsilon_n\to0$ with $\log(1/\varepsilon_n)=o(n)$, then
$$
        \frac1n\#\{i:\lambda_i\le\varepsilon_n\}\longrightarrow D(q).
                                                                        \tag{11}
$$
The lower bound on eigenvalues preceding (9) gives the upper bound on the count for every $r'<r<q$. For $q<u<v<1$, take $d=o(n)$ large enough that $2n(u/v)^{2d}\le\varepsilon_n$. The construction before (10) is a uniform bound on the quotient for the whole subspace of dimension $b_{n-d}(v)$ since there is no tail. Take $v\downarrow q$. At the endpoints use the trivial bound on the missing side. The count can include **exact** zeros. Formula (11) can fail for arbitrary moving measures at a prescribed vanishing tolerance, even though (4) holds. For example adding weight $1/n$ at $s=1$ forces all eigenvalues to be at least $1/n$.

There is also an exact limit using the determinant, for $n\ge2$,
$$
 \left(\int s^{n-1}\,d\nu(s)\right)^n
       \ \le\ \frac{\det A}{\det H}\
       \le\ 2^{n-1}q^{n(n-1)},\qquad
       \lim_{n\to\infty}\left(\frac{\det A}{\det H}\right)^{1/(n(n-1))}
       =q .                                                           \tag{12}
$$
Indeed a single $s$ acts on the monomials by the diagonal $(1,s,\ldots,s^{n-1})$, so the determinant ratio is $s^{n(n-1)}$. For $q>0$ the averaged matrix $A$ is positive definite. Conjugate the single-$s$ matrices by $A^{-1/2}$, take trace divided by $n$ and use arithmetic mean at least geometric mean on their eigenvalues. The averaged normalized trace is one. Rearranging gives the first inequality. For the upper bound, extract $q$ by the same diagonal change. For the law of $s/q$, the normalized matrix in the $C_j$ basis has diagonal at most $(1,2,\ldots,2)$. Use the Gram determinant inequality. The case $q=0$ is immediate. For the limit use $\lim_{j\to\infty}(\int s^j\,d\nu)^{1/j}=q$, from positive mass above each $r<q$. The determinant is sensitive to small tails at moving cutoffs. Formula (4) avoids this problem.

## 5. A fixed trial independent of the unknown spectrum

One can even avoid the search for trial subspaces. Use the normalized $G_k$ matrix in the $C_j$ basis. For a proposed upper edge $0<r<1$ form the fixed matrix
$$
   W_{n,r}=\left[\int_{(r,1]} C_i(x)C_j(x)\,d\omega(x)\right]_{i,j<n},
               \qquad Z_{k,n}(r)=n^{-1}\operatorname{tr}(W_{n,r}G_k).
$$
It is an ordinary clipped cosine integral, with $0\le W_{n,r}\le I$ and $\operatorname{tr}W_{n,r}/n\to D(r)$. Then on every diagonal as in (4),
$$
     \boxed{\qquad Z_{k,n}(r)\ \longrightarrow\
                   \int_{s>r}D(r/s)\,d\nu(s).\qquad}                  \tag{13}
$$
In particular **$Z_{k,n}(r)\to0$ if and only if $q\le r$**. This is a positive averaged quadratic form over specified time translates, with no adjustment to the measured signal.

Here are details covering singular laws and simultaneous limits. Put $K_n(y,x)=\sum_{i<n} C_i(y)C_i(x)$ and
$$
   f_{n,r}(y)=n^{-1}\int_{x>r}|K_n(y,x)|^2\,d\omega(x).
$$
Then $Z_{k,n}(r)=\int\!\int f_{n,r}(sx)d\omega(x)d\nu_k(s)$. Everywhere $0\le f_{n,r}(y)\le K_n(y,y)/n\le2$. For $|y-x|\ge\eta>0$ we have $|K_n(y,x)|\le C/\eta$ by telescoping the three-term recurrence for multiplication by $x$ in the cosine basis. In detail, the diagonal terms cancel and $(y-x)K_n(y,x)$ equals the last off-diagonal coefficient times
$C_n(y)C_{n-1}(x)-C_{n-1}(y)C_n(x)$. That coefficient has magnitude at most one. Thus $f_{n,r}\to0$ uniformly on $[0,r-\eta]$, and $f_{n,r}-K_n(y,y)/n\to0$ uniformly on $[r+\eta,1]$. The cosine sum on the diagonal gives $K_n(y,y)/n\to1$ uniformly on compact subsets of $(0,1)$, and also proves the trace assertion.

The laws of $sx$ put mass at most $C_r\sqrt\eta$ in the union of $[r-\eta,r+\eta]$ and $[1-\eta,1]$, uniformly over $0\le s\le1$, for small $\eta$. This follows by integrating the scaled arcsine density there, since $y$ is bounded away from zero. Hence $\int f_{n,r}(sx)d\omega(x)$ converges **uniformly** in $s$ to $\Pr(sx>r)$, equal to the integrand in (13) extended continuously by zero for $s\le r$. Weak convergence proves (13).

For a direct transfer expression put $\xi=T_k$ and interpret polynomials of $\xi$ by functional calculus. With $\theta_r=2\arccos\sqrt r$,
$$
    Z_{k,n}(r)=\frac1{\pi n^2}\sum_{j=1}^n
      \int_0^{\theta_r}
       \left\|\sum_{h=0}^{n-1} C_h((1+\cos\theta)/2)
                          C_h(x_{n,j}\xi)\psi_k\right\|^2\,d\theta .
                                                                        \tag{14}
$$
This follows directly by (7). The normalized polynomial factors in $\xi$ each have norm at most $\sqrt2$. The coefficients after expansion in monomials of $\xi$ can still be exponentially large. Equations (4) and (13) are exact spectral reductions, not a stability result for noisy Monte Carlo input.

## 6. Periodic data and checks

For data measured on a periodic near-vacuum system, [the periodic test](WILSON_PERIODIC_FILTERS.md) gives a forward and backward decomposition that preserves positivity. The [script](scripts/wilson_periodic_filters.py) and [record](data/wilson_periodic_filters.json) include exact rational determinant tests and floating-point tests of (9), (10), (11) and (13) with tiny edge residues, continuous-law quadrature and vanishing tails. See [the finite Lean checks](WILSON_PERIODIC_FILTERS.md#8-replay-and-limits-of-verification) for their exact scope.
