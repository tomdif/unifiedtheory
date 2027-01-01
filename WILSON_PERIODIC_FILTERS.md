# Positive energy windows from ordinary periodic Wilson measurements

24 December 2026 AST · New finite-clock argument for review · [Sampled edge](WILSON_SAMPLED_EDGE.md) · [Real-time cut observables](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_locality.md)

## 1. The finite problem

Take a positive time transfer with powers trace class on a time torus of period $P=N\delta$. Here $\delta$ may be a single tick or a fixed number of ticks. On its positive space write the step as $e^{-\delta H}$ in Perron units, $H\ge0$. Let $F$ be a self-adjoint contraction on a cut. The ordinary time-separated two-point data are
$$
 C_j=\frac{\operatorname{Tr}\big(e^{-(P-j\delta)H} F e^{-j\delta H}F\big)}
                              {\operatorname{Tr}e^{-PH}},
                        \qquad 0<j<N.                               \tag{1}
$$
For the isotropic periodic Wilson model a real gauge-invariant bounded slice function acts by multiplication, compressed to the positive transfer space. This compression does not change the measurements at strict interior times because the neighboring positive powers kill the kernel. We use only $j\ge1$ and $j<N$. The results hold for the uncompressed transfer when injective.

Use its energy basis and write $Z=\operatorname{Tr}e^{-PH}$. Define a positive measure $\mu$ of mass at most one by putting weight $Z^{-1}e^{-P E_i}|F_{ij}|^2$ at $E=E_j-E_i$. It satisfies
$$
 C_l=\int s^l\,d\mu(E),\qquad s=e^{-\delta E},\qquad
 d\mu(-E)=e^{-PE}d\mu(E)\quad(E>0).                                    \tag{2}
$$
So $s>1$ genuinely occurs, with weight $s^{-N}$ relative to its forward partner. The normalizing partition function, Perron value and individual energies need not be measured to form the tests. Always use the *same* clock and coupling within a test.

There are two versions below.

* At fixed physical spacing, a matrix average tests for an open mass interval from zero. It has a positive backward term whose total error is $O(N^{-2})$ in normalized trace.
* With shrinking $\delta$, a single real linear combination of correlations is nonnegative and approximates a prescribed smooth energy window, uniformly in the entire Hamiltonian. It needs no limiting regularity of the spectral measure, even near zero or at arbitrarily high energies. The degree permits measurement strictly inside the thermal circle.

They are reductions. Neither establishes the required smallness of the combinations for weak-coupling Wilson fields.

## 2. Folding the backward spectrum

Set
$$
                        y(s)=1-(1-s)^2=s(2-s).
$$
Both $0\le s\le1$ and $1\le s\le2$ give $y\in[0,1]$. For $0<s\le1$ it increases strictly from zero to one. Define
$$
 u_j=\int s(1-s)^2 y(s)^j\,d\mu(E)
     =\sum_{a=0}^j (-1)^a\binom ja 2^{j-a}
       \big(C_{1+j+a}-2C_{2+j+a}+C_{3+j+a}\big).                     \tag{3}
$$
For $n\ge2$, $6n\le N$, compute these through $j=2n-2$. The largest time index is $4n-1<N$. Use the form in [the sampled test](WILSON_SAMPLED_EDGE.md#2-a-fixed-reference-space) with $m_j$ replaced by $u_j$, **without** division by $u_0$. In the orthonormal cosine basis its matrix $G$ is the form
$$
       \int s(1-s)^2\int |Q(y(s)x)|^2\,d\omega(x)d\mu(E).             \tag{4}
$$
It is positive semidefinite, including the part $y<0$. It kills all diagonal and degenerate transitions exactly. Denote the restrictions to $E>0$ and $E<0$ by $G^+$ and $G^-$. We claim
$$
       0\le n^{-1}\operatorname{tr}G^-
                    \le C N^{-2}+2^{1-N/9}.                         \tag{5}
$$

On $1<s\le2$ use $\sum_{h<n}|C_h(yx)|^2\le2n$ in the notation of the sampled test, where $C_h(z)$ with an argument denotes the normalized cosine polynomial. With $t=\log s$ the weighted integrand divided by $n$ is at most $16t^2e^{-Nt}$ since $s-1\le2t$. On $s>2$ and $0\le x\le1$,
$$
 |2y(s)x-1|\le2(s-1)^2-1,\qquad
 |C_h(y(s)x)|\le\sqrt2\,\exp(2h\operatorname{arcosh}(s-1))
                             \le\sqrt2\,s^{8h/3}.
$$
Indeed $\exp(\operatorname{arcosh}(s-1))\le2(s-1)\le s^{4/3}$ by maximizing $(s-1)/s^{4/3}$ at four. Thus the normalized trace integrand including detailed balance is bounded by
$$
  2s^{3-N+16(n-1)/3}\le2s^{-N/9}.
$$
Integration over the forward measure proves (5).

For $0<r<1$ use the fixed trial $Z_n(r)=\operatorname{tr}(W_{n,r}G)/n$ of [equation (13)](WILSON_SAMPLED_EDGE.md#5-a-fixed-trial-independent-of-the-unknown-spectrum). Hold $\delta$ fixed and take $n\to\infty$, $N\ge6n$. Uniformly in the full system,
$$
    Z_n(r)=\int_{E>0}s(1-s)^2
           \mathbf1_{\{y(s)>r\}} D(r/y(s))\,d\mu(E)+o(1).           \tag{6}
$$
The factor with $D$ is defined as zero when the indicator vanishes. The uniform estimate for the forward part is precisely the uniform kernel convergence in that proof. For the backward part use $0\le W_{n,r}\le I$ and (5).

In particular $Z_n(r)\to0$ is equivalent to vanishing weight on **every** compact interval inside
$$
                      0<E<-\delta^{-1}\log(1-\sqrt{1-r}).            \tag{7}
$$
The multiplier in (6) is continuous, strictly positive there and zero at both ends. This proves the two directions by compact exhaustion and $\mu(\mathbb R)\le1$. The assertion is uniform over any allowed families by taking suprema. No convergence of the spectral measures is required.

One can instead use the bottom eigenvalue sum of (4). Vanishing of $n^{-1}\sum_{i\le\lfloor\alpha n\rfloor}\lambda_i$ for fixed $0<\alpha<1$ is equivalent to vanishing weight on every compact subinterval of (7) with $r=\cos^2(\pi\alpha/2)$. Apply (4) of the sampled test to any weakly convergent subsequence of the forward measure in $y$, weighted by $s(1-s)^2$. If its limiting mass is positive normalize it first. A zero limiting mass gives zero normalized trace immediately. The backward matrix changes the sum divided by $n$ by at most (5). Compactness gives the assertion for the full sequence. This conclusion also follows directly from the finite bounds (9)–(10) there.

## 3. A single positive measurement of any smooth window

Let $f\in C_c^\infty(\mathbb R)$ be real, supported in $[0,b]$ with $0<b<\infty$. In particular all derivatives vanish at zero. The function may be strictly positive on the *whole* of $(0,b)$. Let $0<\delta\le\delta_0$ and let $P=N\delta$ grow, with no relation between the rates of increase of $P$ and $1/\delta$. For every such clock we construct real coefficients using only $f,\delta,N$ with
$$
 \boxed{\quad 0\ \le\ \sum_{j=1}^{1+4\lfloor N/6\rfloor} a_j C_j
             =\int_{E>0} f(E)^2\,d\mu(E)+O_{f,\delta_0,K}(P^{-K})
                                     \quad\text{for every }K>0 .\quad} \tag{8}
$$
Use $N\ge12$, $P\ge1$. The implicit constants are independent of the volume, gauge group, coupling, cut, field dimension and spectral type. A constant added to the data $C_j$ makes **zero** contribution exactly. The same coefficients work for all $K$.

### Choice of polynomial

For $|\omega|<\pi/(2\delta)$ set
$$
  g_\delta(\omega)=-\delta^{-1}\log(1-\sin(\delta|\omega|)),\qquad
  F_\delta(\omega)=e^{\delta g_\delta(\omega)/2} f(g_\delta(\omega)).
$$
Extend $F_\delta$ by zero everywhere else. This is real, even, smooth and supported in $|\omega|\le b$, since $g_\delta(\omega)\ge|\omega|$ by differentiation. All its smooth seminorms are uniformly bounded for $0<\delta\le\delta_0$. In fact on the support $1-\sin(\delta|\omega|)\ge e^{-\delta_0 b}$, and each derivative of positive order on the positive half-line is bounded there by the differentiated formula for $g_\delta$. Flatness of $f$ joins the two halves at zero. The support is strictly inside the displayed open interval before extension, even when $b>\pi/(2\delta)$.

Use $\widehat F(t)=\int e^{-it\omega}F(\omega)d\omega$, $m=\lfloor N/6\rfloor$ and the ordinary first-kind Chebyshev polynomials $T_l(\cos\theta)=\cos(l\theta)$. Define
$$
    R(s)=\frac{\delta}{\pi}\sum_{h=-m}^{m}
              \widehat F_\delta(2h\delta)\,(-1)^h\,T_{2|h|}(1-s),
   \qquad B(s)=R(s)-R(1),\qquad
             \sum a_j s^j=s B(s)^2 .                                 \tag{9}
$$
All coefficients are real. The degree is at most $1+4m<N$ and the constant coefficient vanishes. Positivity in (8) holds for every finite system by (2) since $sB(s)^2\ge0$. Also $\sum a_j=0$. The coefficients need no spectral input.

For $0\le s\le2$ put $\theta=\arcsin(1-s)\in[-\pi/2,\pi/2]$. Then $(-1)^h T_{2|h|}(1-s)=\cos(2h\theta)$. The series in (9) extended to all integers is precisely the Fourier series of the $\pi/\delta$-periodic extension of $F_\delta$ at $\theta/\delta$. Uniform integration by parts gives $|\widehat F_\delta(t)|\le C_L(1+|t|)^{-L}$. Thus the omitted tail is bounded by
$$
           C_L\delta\sum_{h>m}(1+2h\delta)^{-L}
                   \le C'_L(1+2m\delta)^{1-L}.
$$
Since $2m\delta\ge P/6$ and $F_\delta(0)=0$, uniformly on $[0,2]$ we get
$$
                        B(s)=F_\delta(\theta/\delta)+O_K(P^{-K}).
$$

### Forward and backward estimates

For $E\ge0$, $s=e^{-\delta E}$ gives $g_\delta(\theta/\delta)=E$ exactly. Therefore $s B(s)^2=f(E)^2+O_K(P^{-K})$. This choice of the Fourier profile accounts for the dispersion and for the first power of $s$ in (9).

For $E>0$ in the forward measure let $s=e^{\delta E}$ now denote the **backward** argument. If $1<s\le3/2$ then
$$
            g_\delta(\theta/\delta)=-\delta^{-1}\log(2-s)\le 3E .
$$
Indeed $-\log(2-s)\le2(s-1)$ and $\log s\ge (s-1)/s$. Flatness gives $|F_\delta(\theta/\delta)|\le C_L E^L$ for any $L$, including when the profile is zero. Hence $s^{1-N}B(s)^2=O_K(P^{-K})$ using $\sup_{E\ge0}e^{-PE} E^{2L}\le C_L P^{-2L}$. For $3/2\le s\le2$ the polynomial stays bounded and $s^{1-N}$ is exponentially small.

If $s>2$, the estimate in §2 gives $|T_{2|h|}(1-s)|\le s^{8|h|/3}$. The absolute sum of Fourier coefficients in (9) is uniformly bounded, so
$$
             s^{1-N} B(s)^2\le C s^{1-N+16m/3}
                                \le C s^{1-N/9}.
$$
This is exponentially small for large $N$ and hence faster than every power of $P^{-1}$ since $P\le\delta_0N$. The constants also cover bounded $N\ge12$. Integrate the three backward bounds against the forward measure of mass at most one. This proves (8).

## 4. What (8) would suffice to prove

For any fixed $b>0$, take $f(E)=\exp(-1/E-1/(b-E))$ on $(0,b)$ and zero outside. For any sequence of clocks above with $P\to\infty$, (8) tends to zero if and only if $\mu([u,v])\to0$ on every $0<u<v<b$. This remains true for the supremum over a family of contractions. For example the forward bound on an individual closed band is
$$
       \mu([u,v])\le\frac{\sum_j a_j C_j+C_K P^{-K}}
                                      {\min_{[u,v]} f^2}.
$$

If limiting forward measures identify the positive-energy spectra of a total set of vacuum vectors, vanishing for every member with **one common $b$** gives a gap of at least $b$. Indeed all their limiting positive measures vanish on $(0,b)$, so the spectral projection annihilates a total set. For a generic local scalar under [the rest-channel hypotheses](WILSON_REST_CHANNELS.md#8-ordinary-local-euclidean-measurements) the resulting bound is $b/2$. The test suppresses all invariant vectors. It does not establish uniqueness of the vacuum.

A single time cut does not automatically give a total family after a scaling limit. Neither completeness nor a vanishing bound in (8) has been proved here for Yang–Mills. The polynomial coefficients in monomials can grow exponentially. The uniform error in (8) concerns **exact correlated data from a positive transfer**, and is not a bound on the amplification of experimental or numerical noise.

## 5. General Euclidean slabs, including renormalized fields

The restriction to a single cut in (1) is removable. This matters because a positive-time OS vector generally uses observations on **many** cuts. The extension needs no a priori operator norm bound on its limiting field.

At a fixed cutoff let $\tau$ be the fundamental tick and $K$ its positive transfer in Perron units. Let an observable $A$ be supported in a slab of width $w$ ticks including its two boundary cuts, with the ordinary spatial half-weights on the faces. Write $M_A$ for the integral kernel from the initial to the final cut with the observable inserted, using the same normalization per tick as $K$. Insertion of the reflected complex conjugate gives $M_A^*$ by reversing the integration variables. For bounded observables the pointwise kernel satisfies $|M_A|\le\|A\|_\infty K^w$, simply by positivity of the integrand. A product of any finite number of time-ordered functions, or a general function of all links in the slab, is allowed. The bound can depend on the cutoff. It suffices that the finite insertions and traces below exist.

Add $p\ge1$ ticks of empty space on **each** side of each insertion and put $M=K^p M_A K^p$. Take a periodic time length $2(w+2p)+Nd$ ticks, $\delta=d\tau$, $P=N\delta$. Thus $P$ in this section is the *remaining* free length after the two buffered insertions are removed. The measured values are
$$
 C_l(A)=
 \frac{\operatorname{Tr}\big(K^{(N-l)d} M^* K^{ld} M\big)}
      {\operatorname{Tr}K^{2(w+2p)+Nd}},\qquad 0\le l\le N .           \tag{10}
$$
In particular $C_0$ has a true gap of $2p$ ticks between the two unbuffered observables. The denominator is that of the actual periodic configuration. There is no replacement of the total period by the free length in the partition function. One may use any residual division into the free length and equal buffers, or select the periods to give this exact layout.

Use $H=-\tau^{-1}\log K$ on the positive space. The buffers remove its orthogonal complement. Write $\mu_M$ for the measure on $E_j-E_i$ with weights $e^{-P E_i}|M_{ji}|^2/\operatorname{Tr}K^{2(w+2p)+Nd}$. It satisfies
$$
       C_l(A)=\int s^l\,d\mu_M,\quad
       d\mu_M(-E)=e^{-PE}d\mu_{M^*}(E)\quad(E>0),\quad
       \|\mu_M\|=C_0(A),\qquad\|\mu_{M^*}\|=C_N(A).                  \tag{11}
$$
Only positivity and these identities are needed. In the backward estimates integrate against $\mu_{M^*}$ instead of $\mu_M$. In (8) the error bound is multiplied by $C_0(A)+C_N(A)$, and in (5) by $C_N(A)$. For $|A|\le1$ both endpoint values are at most one since they are expectations of products of bounded functions under the actual normalized Wilson law. In general they are ordinary reflected two-point functions with buffers. Uniform bounds on these two **separated** quantities suffice. A bare operator norm, a coincident-field bound, a comparison of two partition functions and a short-clock pressure hypothesis are unnecessary.

### Passage to a continuum two-point measurement

Suppose $P\to\infty$, $\delta\to0$ and the two endpoint values stay bounded. Suppose at every fixed $t>0$ the values in (10) for $l\delta\to t$ converge to
$$
      C_A(t)=\langle\Psi_A,e^{-tH_{\rm phys}}\Psi_A\rangle
                          =\int_{[0,\infty)}e^{-tE}\,d\rho_A(E) .     \tag{12}
$$
The buffer is included in the vector. Then the linear combination in (8) converges to
$$
                    \int f(E)^2\,d\rho_A(E).                         \tag{13}
$$
In particular **only fixed-separation convergence is required**, even though the coefficients in (9) may grow exponentially in the number of ticks.

For a proof fold $\mu_M$ by absolute value of energy. Its Laplace transform at $l\delta$ differs from $C_l$ by at most
$$
 C_N(A)\sup_{E\ge0}e^{-PE}\big(e^{l\delta E}-e^{-l\delta E}\big)
            \le C_N(A)\,\frac{2l\delta}{e(P-l\delta)} .
$$
Replacing $l\delta$ by a nearby fixed positive time in the folded transform also costs $o(1)$ by the uniform mass bound. On the compact space $[0,\infty]$, all continuous functions vanishing at infinity are uniformly approximable by polynomials in $e^{-E}$ without constant term. Hence the folded measures converge against all such functions to $\rho_A$, even if some weight escapes to infinity. The reflected negative part contributes at most $C_N(A)\sup_{E>0} e^{-PE} f(E)^2=o(1)$. Together with (8) this proves (13). For fixed physical $\delta>0$ one can instead use only the positive integer multiples of $\delta$, with polynomials in $e^{-\delta E}$.

### A total-family criterion

In a specified OS reconstruction suppose the limiting positive-time tests giving vectors $\Psi_A$ in (12) have dense linear span. With the above $f$ strictly positive on $(0,b)$, the following are equivalent.

1. The physical Hamiltonian has no spectrum in $(0,b)$.
2. For **each** test $A$ the combination in (8) using (10) tends to zero, with the same $b$ for all tests.

Indeed (13) is $\|f(H_{\rm phys})\Psi_A\|^2$. Vanishing on a total set implies vanishing of this bounded operator. The spectral theorem gives the result. In a separable reconstruction a countable total family suffices. The family can consist of positive-time Euclidean cylinders of arbitrary finite thickness, with the limit taken for each one separately. If vectors before a fixed positive buffer are total, the buffered ones remain total since the bounded self-adjoint $e^{-tH_{\rm phys}}$ has zero kernel and dense range. Even individual positive buffer lengths cause no problem for testing a **spectral subspace**, since that subspace commutes with the heat operators and each heat operator is injective.

This removes reliance on a time-zero density conjecture when a continuum reconstruction from separated slab correlations is available. The criterion does not provide that reconstruction. In particular it requires that the chosen lattice observables actually converge as specified on a total family, and a proof of condition 2 would still be necessary.

## 6. A one-sided binomial test with explicit finite constants

For a slower test use only a growing number of **fixed physical** time steps $\delta>0$, possibly rounded at the cutoff to $\delta_k\to\delta$. Take $0<r<1$, $n\ge1$, and $L=N-4n-3>0$. Then
$$
   B_{n,r}(s)=\sum_{j=0}^n(j/n-r)_+\binom nj s^j(1-s)^{n-j},\qquad
   \sum_{j=1}^{2n+3} c_j s^j=s(1-s)^2 B_{n,r}(s)^2 .
$$
Use (10) and put $Y=\sum c_j C_j$. We have
$$
 \begin{split}
    I_r&=\int_{E>0}s(1-s)^2(s-r)_+^2\,d\mu_M(E),\\
       &\boxed{\quad I_r\ \le Y\
                   \le I_r+\frac{C_0(A)}{4n}
                             +\frac{4C_N(A)}{e^2 L^2}.\quad}         \tag{14}
 \end{split}
$$
Here $C_0,C_N$ are the two endpoint values of (10). For (1) they can be replaced by one. The scalar $Y$ kills constant contributions exactly.

For $0\le s\le1$ take $X=\operatorname{Binomial}(n,s)/n$. Then $B_{n,r}=\mathbb E(X-r)_+$. Jensen twice and the quadratic upper bound on the squared ramp give
$$
 (s-r)_+^2\le B_{n,r}^2\le\mathbb E(X-r)_+^2
                    \le(s-r)_+^2+s(1-s)/n.
$$
Indeed $(x-r)_+^2\le(s-r)_+^2+2(s-r)_+(x-s)+(x-s)^2$ by checking the two sides of $r$. For $s>1$,
$$
        |B_{n,r}(s)|\le (2s-1)^n\le s^{2n}.
$$
Since $s-1\le s\log s$, the integrand for the backward partner including detailed balance is at most $(\log s)^2 s^{-L}\le4/(e^2 L^2)$. Both parts are positive. This proves (14).

If $r<s_v=e^{-\delta v}<s_u=e^{-\delta u}<1$ then **at each finite cutoff**
$$
           \mu_M([u,v])\le \frac{Y}{s_v(1-s_u)^2(s_v-r)^2}.           \tag{15}
$$
The exact lower inequality in (14) needs no term for finite $n$ or for backward propagation. For data with a certified maximum absolute error $\varepsilon$ use $\widetilde Y+4\cdot9^n\varepsilon$ in the numerator since the coefficient norm $\sum|c_j|$ is at most $4\cdot9^n$ by the binomial theorem. If $\varepsilon\to0$, one can take $n\to\infty$ with both $L\to\infty$ and $9^n\varepsilon\to0$. For example cap $n$ by $\lfloor(N-4)/8\rfloor$ and by $\lfloor\log(1/\varepsilon)/(2\log9)\rfloor$ for positive $\varepsilon$. This allows arbitrarily slow improvement of the data, with correspondingly slow convergence of the test.

Under the hypotheses of (12) at integer multiples of $\delta$, (14) tends to the integral of $s(1-s)^2(s-r)_+^2$ with $s=e^{-\delta E}$ against $\rho_A$. This follows by the folded-transform argument, since the multiplier vanishes at $E=0,\infty$, the negative part is negligible by detailed balance, and the rounded multipliers converge uniformly for $\delta_k\to\delta>0$. Thus the single condition $Y\to0$ for each total-family slab is equivalent to a spectral hole on $(0,-\delta^{-1}\log r)$. It uses no spectral measurement, analytic continuation or derivative of cutoff data. The one-sided inequality (15) is also available without a limiting Hilbert space.

## 7. For bounded local tests it suffices to read one bit on the boundary

This reduction uses the nearest-plaquette Wilson action. Fix a closed rectangular observation box $D$ inside the unbuffered slab. Include all links lying in its faces in the boundary set $S$. Let $I$ comprise the remaining links of the box, and $O$ all other links. Take a non-wrapping box and positive buffers so that each reflected copy is outside the other box, including their boundaries. A plaquette containing a link of $I$ is entirely in $I\cup S$. Indeed a step transverse to such a link starts strictly between the two faces in that transverse coordinate. Thus there is no plaquette joining $I$ to $O$ and the product Haar reference gives conditional independence of $I$ and $O$ given $S$.

For a real $|A|\le1$ in $D$, put $a(S)=\mathbb E[A\mid S]$. This is integration over the interior with the given boundary, independent of what is measured outside. It satisfies $|a|\le1$. At every separation in (10), condition on the complements of both interiors. They integrate independently. It follows **exactly** that
$$
                        C_j(A)=C_j(a),\qquad 0\le j\le N .             \tag{16}
$$
This is a closed spacetime boundary, not a spatial cut. The same function $a$ works at every time, using the translation and reflection of that function at its copy. Gauge-invariant inputs give gauge-invariant conditional means by the interior change of variables. Positive buffers avoid any shared insertion links.

Use either (8) at its finite polynomial value or (14), denoting the positive quadratic form in the inserted test by $\mathcal Q$. The joint form is positive on the entire space of boundary functions since (11) expresses it as a positive weighted sum of squared matrix elements. Constants have zero form, hence are orthogonal to everything in this form. By
$$
          a(S)=-1+\int_{-1}^{1}\mathbf1_{\{a(S)>t\}}\,dt
$$
and convexity, one obtains the identity
$$
     \sup_{A\ {\rm in}\ D,\ |A|\le1,\ A\ {\rm real}}\mathcal Q(A)
              =4\sup_{B\ {\rm event\ on}\ S}\mathcal Q(\mathbf1_B).   \tag{17}
$$
For the upper bound apply Jensen to the average of the signs $2\mathbf1_{\{a>t\}}-1$. For the reverse bound take such a sign on the shell itself. Uniform step approximations to the displayed integral suffice since there are finitely many data terms at each cutoff. Both suprema can be restricted to gauge-invariant functions and events. For complex combinations use the seminorm triangle inequality on their real and imaginary parts.

Consequently, if a total set of positive-time vectors is obtained using uniformly bounded real local cylinders and their linear combinations, it is sufficient to show vanishing of the supremum on the right in (17) for each required physical box, with a common tested interval. This formulation has no bound on the complexity of the event, and a one-bit output does not make the supremum small. If the construction needs unboundedly renormalized fields, the bounded condition requires separate justification. There is also an $L^2$ version of (16) by conditional Jensen and truncation, with the ordinary $L^2$ norm decreasing under the reduction. That version alone does not allow restriction to one-bit outputs with a uniform normalization.

## 8. Replay and limits of verification

The [periodic-filter script](scripts/wilson_periodic_filters.py) and [record](data/wilson_periodic_filters.json) check 97 rational determinant and folded-moment cases plus 60 rational binomial tests with nonsymmetric slab insertions, repeated energy levels and both time orientations. They also include 20 numerical sampled-edge tests, seven backward estimates and eight Fourier windows. The Fourier coefficients are obtained by numerical quadrature. The cancellation check then uses 235 decimal digits with those same coefficients in two evaluations. At $N=384$ the largest monomial coefficient is about $10^{137}$ despite the final answer being less than one. This illustrates why a small raw entrywise error alone is insufficient for that version.

[WilsonPeriodicFilters.lean](UnifiedTheory/Audit/WilsonPeriodicFilters.lean) and the [axiom list](scripts/CheckWilsonPeriodicFilters.lean) give 28 finite scalar checks of the fold, time budget, backward powers, localized first-moment estimates, squared ramp and band bound. These checks do not formalize the Fourier argument, field integration, spectral limits or continuum theory.
