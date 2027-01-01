# The Perron-normalized Wilson trace through refinement

23 December 2026 · Research proof for review · [Reduction of the ordinary partition function](WILSON_SYM27_LAST_STEPS.md) · [Companion chart calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/flat.md) · [Companion bare trace](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/trace.md)

## 1. Statement

Work with the isotropic, four-dimensional periodic $SU(2)$ Wilson transfer at coefficient $B$, with all electric sectors included. Use $\gamma_B(n)$ for its log gap per tick on spatial side $n$. Divide every eigenvalue by the largest and denote the corresponding log energies by $E_j\ge0$. Write
$$
            z_n(s)=\sum_j e^{-s E_j},\qquad L=s/n .
$$
The conclusion below depends on the analytic reduction in [the last-steps argument](WILSON_SYM27_LAST_STEPS.md#1-statement) and the local bounds referenced there. The deduction from that reduction uses the finite-dimensional argument of [the companion project](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/flat.md). We specify the estimates needed to let the time aspect grow and recover the Perron factor from ordinary partition functions.

Let $b=b_k$ at any allowed depth $k$ of the running prescription, and $b\to\infty$. For a sufficiently small **fixed** $\omega>0$ take
$$
             b^\omega/2\le n/2^k\le 4 b^\omega,\qquad
                     L_0\le L\le b^{\omega/2},                        \tag{1}
$$
where $L_0>0$ is fixed. In particular neither $s$ nor $n$ has to be divisible by the number $2^k$. Define
$$
       A(L)=\frac{L^{-9/2}}{2^{9/2}\sqrt\pi}
              \prod_{a\in\mathbb Z^3\setminus\{0\}}
                         (1-e^{-2\pi L|a|})^{-6}.
$$
Then, uniformly in (1) and the earlier run,
$$
       \boxed{\displaystyle
             z_n(s)=b^{3/2} A(L)\log(b/L^3)
                              \big(1+O(1/\log b)\big).}                \tag{2}
$$
For fixed $v\ge2$ integral and $L$ in a compact subset of $(0,\infty)$ it follows that
$$
 \log\frac{Z_B(s,n,n,n)^v}{Z_B(vs,n,n,n)}
   =(v-1)(\tfrac32\log b+\log\log b)
                 +v\log A(L)-\log A(vL)+O_v(1/\log b).               \tag{3}
$$
The left side is positive and **grows** at each fixed aspect. It cannot supply the small [one-cube trace test](WILSON_ASPECT_SEED.md). This is a weak spatial regime even if there was an arbitrarily long ultraviolet run. We obtain a gap **upper** bound at these spatial sides, and more precisely for every $u>0$, $0<\nu<\omega/2$,
$$
 \#\{j:n b^\nu E_j\le u\}
 \sim \frac{(1-3\nu) u^{9/2}}{2^{9/2}\sqrt\pi\,\Gamma(11/2)}
                 b^{3/2-9\nu/2}\log b .                              \tag{4}
$$
In particular $n b^\nu\gamma_B(n)\to0$. There is no contradiction with a finite positive gap in units of a fixed physical length when $b$ tends to infinity. The sizes in (1) are in the large-running-coefficient regime.

## 2. The action entering the chart

First take $N=n/2^k$, $d=s/2^k$ integral and allow the larger interval
$L_0/2\le d/N=L\le 3 b^{3\omega/4}$,
slightly enlarging the spatial interval as well. Put $W=N^3d$. Constants in the proof can depend on $L_0$. Polynomial bounds in the largest of $N,d$ will be absorbed by first fixing the finite number of exponents in the argument, then taking $\omega$ small. For example for $\epsilon=b^{-1/2+1/50}$ we require
$$
    W(1+\log b)=o(b\epsilon^2),\qquad
   \mathrm{poly}(N+d)(\sqrt\epsilon+b\epsilon^3)=O(b^{-c}),
    \qquad b\epsilon^2/\mathrm{poly}(N+d)\gg(\log b)^2               \tag{5}
$$
for the fixed powers below. We use large fixed order $P$ in the reduction.

By (1) of that reduction the ordinary Wilson integral, after division by the scalar $K_k$, is given by the regular integral with log error $O(b^{-c})$. Indeed $W e^{-c'\min(N,d)}$ is smaller than every fixed inverse power. Restrict further to all plaquette chords at most $\epsilon$. The upper bound on the complement is $\exp(CW-c' b\epsilon^2)$ by coercivity and the bounded corrections. Identity caps of radius $c'/\sqrt b$ give a lower bound $\exp(-CW(1+\log b))$. On the restriction the combined log cost of omitting the higher terms of $A_k=S_k^++R_k$, the $D_k$ interaction and the smooth $f_k$ is at most
$$
                     C_P W(b\epsilon^3+\epsilon^2+b^{1-P}).
$$
Use [the three-insertion estimate](WILSON_SYM27_CLASSICAL.md#1-statement), [the two-insertion estimate](WILSON_SYM27_FINITE_ORDER.md#1-what-is-retained) and [the running error](WILSON_SYM27_RUNNING_ERROR.md#1-the-remaining-restriction-on-the-regular-error). The bound is $O(b^{-c})$. Thus we use the positive action $b S_k^+$ on that restriction.

This is exactly of the smooth type admitted by [the finite-dimensional calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/flat.md). It includes the case $S_0^+=S_W$. At depth $k>0$ the direct Wilson part has coefficient $1/8$ and the remaining terms are squared sums of adjoint transports of face vectors with uniformly exponential path moments. Use the finite symmetry average. The positive plaquette multiplier at the trivial field will be written $M(p)$, with compression $M_\perp(p)$ to the curl image. It obeys uniform ellipticity, uniform derivative bounds of every fixed order and $M(p)=I+O(|p|^2)$ near zero by [the construction](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms). A symmetry average can equivalently be made with more squared rows. None of these actions charge a spatial or temporal central seam flip.

## 3. Gaussian determinant and variation with the homogeneous columns

Here is the finite-dimensional input used below, with $N_1=N_2=N_3=N$, $N_4=d$. Let
$$
 \lambda(p)=4\sum_{\mu=1}^4\sin^2(p_\mu/2),\qquad
 g(p)=-\tfrac12\log\det M_\perp(p),\quad g(0)=0 .
$$
Use orthonormal Fourier modes in unnormalized link Euclidean measure, with $p_\mu\in (2\pi/N_\mu)\mathbb Z$ modulo $2\pi$. Put
$$
 \mathcal K=(2\pi^2)^{-(3W+1)} W^{3/2}(2\pi/b)^{9(W-1)/2}
             \prod_{p\ne0}\big[\lambda(p)^{-1} e^{g(p)}\big]^3 .       \tag{6}
$$

### 3.1 Coordinates and factors

Use the 16 central charts with ordinary divergence-free nonconstant log fluctuation $b^{-1/2} y$ and homogeneous log columns $a_i/N_i$, $a_i\in\mathbb R^3$. For the upper cover take $|a_i|\le\pi/2+\eta$ for small fixed $\eta$. For the disjoint lower charts take a small fixed ball and require $|a_i\times a_j|\le\epsilon/\mathrm{poly}(N+d)$ with sufficiently large polynomial. The actual upper domain has the bound with $\mathrm{poly}(N+d)\epsilon$ instead. Choose a commuting approximation $a^*_i=\alpha_i e$ by projection to the axis of a largest column. Its error is at most $\mathrm{poly}(N+d)\sqrt\epsilon$, and $|\alpha_i|\le |a_i|$.

The chart, inverse bounds, Gaussian integration, and factors in §§2–3 of the [companion calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/flat.md) through the paragraph preceding its (11) apply here with $\mathrm{poly}(N+d)$ throughout. To check the aspect dependence, ordered paths still have at most $C(N+d)^2$ swaps. The shifted phases for charge $\pm$ are $\phi_i=\pm 2\alpha_i/N_i$. Every nonzero momentum component has $|\phi_i|\le(1/2+\eta/\pi)|p_i|$ in the principal interval. Pairing the ordinary divergence with the shifted gauge derivative therefore retains the lower bound $c\lambda(p)$ independent of the aspect. The smallest nonzero $\lambda$ is at least $c/(N+d)^2$. Inverting the based gauge chart, bounding the nonconstant fluctuation by $\mathrm{poly}(N+d)\epsilon$, comparing the Hessian and gauge determinant at $a$ and $a^*$, and bounding the dimension in the Gaussian tail all use only polynomial powers. The cutoff and Taylor inequalities are (5). The lower chart remains injective by based windings and the inverse bounds there. At a commuting field the Hessian on the cover is the shifted Fourier multiplier in each adjoint weight, even for paths wrapping a period, by trivialization of that connection.

In particular, after division by $\mathcal K$ the integrated density in $da$ has upper bound, and on the lower domain the corresponding lower bound,
$$
       e^{-b S_{\rm hom}(a)} D(a^*)\,\exp(O(b^{-c})).                 \tag{7}
$$
Here $S_{\rm hom}$ is the positive action on the constant links, and $D$ is the ratio to zero columns of the following product. Include $\prod_i\operatorname{sinc}^2(\alpha_i/N_i)$, and for each of the two charged signs replace each factor $\lambda(p)^{-1} e^{g(p)}$ in (6) for that color by $\lambda(p+\phi)^{-1}e^{g(p+\phi)}$ for $p\ne0$. The neutral factors are unchanged. The omission of $p=0$ is **before** shifting. The normalization in (6) includes the based-gauge projection determinant $W^{-3/2}$, the homogeneous tangent factor $W^3$ and the $9(W-1)$ transverse Gaussian variables. This use of the companion argument does not require the bounded-aspect estimate (11) there.

### 3.2 The smooth compression

On the punctured momentum torus $|\partial^j g(p)|\le C_j |p|^{2-j}$ for every fixed $j\ge0$. Extend the compression by identity on its orthogonal complement. The curl projection is a matrix with quadratic numerator vanishing at zero divided by $\lambda(p)$, and the perturbation of the metric starts at second order. These facts give the asserted derivative estimates. Consequently its Fourier coefficients obey $|\widehat g(a)|\le C(1+|a|)^{-6}$. For $|a|\ge1$ integrate the ball of radius $1/|a|$ directly, then on each outer dyadic shell of radius $r$ integrate by parts seven times for a bound $C r^6(r|a|)^{-7}$. The Fourier series is absolutely convergent. With $\bar g$ the normalized integral on the four-torus,
$$
          \sum_{p\ne0} g(p+\phi)=W\bar g+O((1+L)/N^2).                \tag{8}
$$
Indeed only nonzero frequencies at multiples of the four side lengths give a grid error $O(W N^{-6})$. The omitted value is $O(|\phi|^2)$. This bound is uniform in the stated shifts including zero and in the depth.

### 3.3 The scalar part at growing aspect

For a spatial momentum $p$ put
$$
     h(p)=2\operatorname{arsinh}\sqrt{\sum_{i=1}^3\sin^2(p_i/2)},
     \qquad
     \psi=2(\alpha_1,\alpha_2,\alpha_3)/N,\qquad \beta=2\alpha_4 .
$$
It suffices to consider one charged sign. Set $x=|(\alpha_1,\alpha_2,\alpha_3)|$. For each spatial $p\ne0$ the temporal product of the shifted scalar eigenvalues is
$$
                      e^{d h(p+\psi)}
                            |1-e^{-d h(p+\psi)+i\beta}|^2.
$$
For spatial zero the same formula must be divided by
$2(\cosh h(\psi)-\cos(\beta/d))$, using continuity at zero. Unshifted this last product is $d^2$. These identities follow by the roots-of-unity product.

The spatial vacuum difference obeys the two-sided estimate
$$
        c x\le N\sum_p[h(p+\psi)-h(p)]\le C x .                      \tag{9}
$$
For completeness, [the bare Fourier argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/bare/integral.md) gives strictly negative coefficients for every nonzero frequency, by writing $h$ as a positive mixture of $1-\exp(-u\lambda_3)$, with $\lambda_3$ the spatial Laplacian. It also gives $\widehat h(a)=-1/(\pi^2|a|^4)+O(|a|^{-6})$ by subtracting the localized $|p|$ singularity. In the present large-$N$ regime the left expression in (9) is therefore comparable to $\sum_{j\ne0}(1-\cos(2j\cdot\alpha_{\rm sp}))/|j|^4$. For small $x>0$ split at $|j|=1/x$ for the upper bound. For the lower bound restrict to $|j|\le c'/x$ and use $1-\cos(2j\cdot\alpha_{\rm sp})\ge c(j\cdot\alpha_{\rm sp})^2$. Cubic symmetry gives a constant times $x^2\sum_{0<|j|\le c'/x}|j|^{-2}\ge c x$. Away from zero the sum is continuous and strictly positive on this chart. This proves (9).

The product of thermal factors for $p\ne0$ and its reciprocal are bounded uniformly. In fact on the entire shift segment $d h(p+\psi)\ge c L |j|$ for the principal spatial index $j\ne0$. Differentiating their logarithms along the segment gives variation at most $C_{L_0}(L x+|\beta|)$, since $h$ has bounded gradient there. For spatial zero write $z=d h(\psi)$. After removing $e^z$ from the product, its reciprocal relative to the unshifted value is
$$
                 \frac{2d^2(\cosh(z/d)-\cos(\beta/d))}
                       {|1-e^{-z+i\beta}|^2}
                   \le C(1+z)^2 .                                   \tag{10}
$$
At $z+|\beta|\le c'$ it equals $1+O(z+|\beta|)$ by expansion of numerator and denominator, both with leading term $z^2+\beta^2$. For (10) use $|\beta|\le\pi+2\eta<2\pi$ and bound the denominator below by $c(z^2+\beta^2)/(1+z)^2$. Since $z\le C L x$, the polynomial in (10) is absorbed by part of the exponential from (9). Thus (8)–(10), including the sinc factors, give
$$
 \begin{split}
       D(a^*)&\le C e^{-c L x},\\
       D(a^*)&=1+O(L x+|\beta|+(1+L)/N^2)
                                  \quad(L x+|\beta|\le c').          \tag{11}
 \end{split}
$$
All uses of (8) have $(1+L)/N^2=o(1)$.

## 4. The size of the logarithmic interval

Let $A_i=W^{1/4}a_i/N_i$, $R^2=\sum_i|A_i|^2$, $Q=2\sum_{i<j}|A_i\times A_j|^2$. The Jacobian of this change of twelve variables is one. The same reasoning as in (13) of the companion chart calculation gives $cQ\le S_{\rm hom}\le C Q$ everywhere on the retained chart. Near the origin $S_{\rm hom}=Q(1+O(R))$. For this reasoning note $a_i/N_i=A_i/W^{1/4}$ and use the direct Wilson lower bound, the path-length moment and the metric $M(0)=I$. The exact commutator formula includes the sinc factors uniformly bounded below. Near zero the error in each imaginary face is bounded by its leading cross product times a constant times the size of the two log links, and a transport differs from identity by the sum of log sizes along its path. This justifies the relative estimate even near the rank-one locus.

Here the upper effective radial scale is $L^{-3/4}$. To see this, the spatial columns are $L^{1/4}a_i$ and the temporal column is $L^{-3/4}a_4$. Hence
$$
                 R L^{3/4}\le C(1+L x)+O(b^{-c})
$$
on the upper chart, by the approximation $a^*$ and (5). By (11) we can bound the density factor $D$ above by $C\exp(-c L^{3/4} R)$. On $R\le c' L^{-3/4}$ with small enough $c'$ depending on $L_0$ all columns belong to a disjoint inner chart, subject to the cross-product cutoff. In this region $L x+|\beta|\le C L^{3/4} R$, since the projection only decreases each column. Thus the distortion there is $O(L^{3/4}R+(1+L)/N^2)$.

We give the radial integration to record the size of the error for growing $L$. Outside a fixed narrow cone around rank one $Q\ge c R^4$ and the contribution after removing (6) is $O(b^{-3})$. In the cone write $A=r e v^t+Y$ with $r$ the top singular value, $e\in S^2$, $v\in S^3$, $Yv=Y^te=0$, $|Y|\le c_0 r$. Then
$$
          Q=2 r^2 |Y|^2+Q(Y),\qquad
           dA=\tfrac12 r^5(1+O(|Y|/r))\,dr\,de\,dv\,dY.
$$
This is the six-dimensional normal coordinate calculation in §4 of the companion proof. The factor $1/2$ counts the simultaneous sign ambiguity. The region $r<b^{-1/4}$ costs $O(b^{-3})$ by volume. Above $c'' L^{-3/4}$ for fixed small $c''>0$ the normal Gaussian upper bound and the preceding exponential give $O(b^{-3}\int_{c'' L^{-3/4}}^\infty e^{-c L^{3/4}r} dr/r)=O(b^{-3})$.

Between these scales the Gaussian normal integral is $(\pi/(2 b r^2))^3$. The absolute error in the radial integral after extracting $b^{-3}$ and the fixed angular factors is bounded by a constant times
$$
 \int_{b^{-1/4}}^{c'' L^{-3/4}}
  \left(L^{3/4}r+b^{-c}+(1+L)/N^2+
              \frac1{\sqrt b\,r^2}+\frac1{b r^4}\right)\frac{dr}{r}=O(1).
$$
Use (11) and (7) for the first three terms, and Gaussian moments for $O(|Y|/r)$, the cone cutoff, the quartic $Q(Y)$ and the relative error $O(R)$ in $S_{\rm hom}$. For instance the error from the last two action terms is controlled with a Gaussian of smaller fixed rate times $C b(r^3|Y|^2+|Y|^4)$. Missing the lower-chart cross-product condition costs less than any fixed inverse power by $Q\ge \epsilon^2/\mathrm{poly}(N+d)$ on the excluded set and (5). All $O(1)$ bounds are uniform for the extended aspects. Finally the log length of the interval is
$\tfrac14\log(b/L^3)+O(1)$.
The angular factor is $\tfrac12 |S^2||S^3|(\pi/2)^3$. Combining the 16 charts gives
$$
 \boxed{\displaystyle
       Z_B(s,n,n,n)/K_k
          =\mathcal K\,16\, b^{-3}
                    \left[\frac{\pi^6}{8}\log(b/L^3)+O(1)\right].}    \tag{12}
$$
In particular the growth of the aspect cannot be handled just by treating the whole temporal column ball as fixed in the scaled coordinates.

## 5. A common bulk term, rounding and the Perron eigenvalue

The unshifted scalar product in (6) is given by
$$
  \prod_{p\ne0}\lambda(p)
          =d^2\prod_{p_{\rm sp}\ne0}
               e^{d h(p_{\rm sp})}(1-e^{-d h(p_{\rm sp})})^2 .
$$
Using the same Fourier coefficients as for (9),
$$
      \sum_{p_{\rm sp}} h(p_{\rm sp})
          =N^3\bar h-\frac{1}{\pi^2 N}
                 \sum_{j\in\mathbb Z^3\setminus\{0\}}\frac1{|j|^4}
                                  +O(N^{-3}),
$$
where $\bar h$ is its normalized spatial integral. The log of the thermal product with power $-6$ equals the log of the product in $A(L)$ without the power prefactor, up to $O_{L_0}(N^{-2})$. Indeed $|h(p)-|p||\le C |p|^3$ on the principal cube and $h(p)\ge c |p|$ there. Use $C L |j|^3 N^{-2} e^{-c L |j|}/(1-e^{-c L |j|})$ for the log variation in each nonzero mode, and the exponential tail outside the principal indices.

Let $\Lambda=(3/\pi^2)\sum_{j\ne0}|j|^{-4}$ on $\mathbb Z^3$ and define $p_*$ by
$$
 p_*\, n^3s = \log K_k+
       W[-3\log(2\pi^2)+\tfrac92\log(2\pi/b)+3\bar g-3\bar h] .
$$
The right side is exactly a fixed multiple of $n^3s$ at the given $B,k$. In particular $p_*$ does not vary with the periods. No identification with the infinite-volume pressure is needed. Since $W^{3/2}d^{-6}=L^{-9/2}$ and $16(\pi^6/8)/(2\pi^2(2\pi)^{9/2})=1/(2^{9/2}\sqrt\pi)$, (6), (8) and (12) yield
$$
       \log Z_B(s,n,n,n)-p_*n^3s
           =\Lambda L+\log[b^{3/2}A(L)\log(b/L^3)]
                                               +O(1/\log b).          \tag{13}
$$

Now take arbitrary integers $n,s$ as in (1), allowing also $L$ up to $2 b^{3\omega/4}$. Bound the pressure $\log Z/(n^3s)$ on both sides by rounding each period out or in to a multiple of $2^k$. This uses the nonincrease of the pressure in each length separately, a consequence of axis symmetry and monotonicity of the sequence norms of the positive transfer eigenvalues. Subtract $p_*$ **before** multiplying by the target volume. The relative change of volume is $O(1/N)$ and the change in $L$ is $O((1+L)/N)$, now with $N=n/2^k$ possibly nonintegral. The right side of (13) is $O(L+\log b)$ and the derivative of its main part with respect to $L$ is $O_{L_0}(1)$. Thus the rounding costs $O((L+\log b)/N)=o(1/\log b)$, within the error. This proves (13) on the extended integer range.

Write $\rho_n$ for the Perron eigenvalue with raw Wilson normalization, so $Z_B(s,n,n,n)=\rho_n^s z_n(s)$. Let $s_*=\lceil n b^{3\omega/4}\rceil$. By $z_n(s_*)\ge1$ and $z_n(2s_*)\le z_n(s_*)$,
$$
     \frac{\log Z_B(2s_*)-\log Z_B(s_*)}{s_*}\le
            \log\rho_n\le\frac{\log Z_B(s_*)}{s_*}.
$$
Use (13) at the two lengths, with its available rounding margin at the upper endpoint. Both bounds are
$$
               p_* n^3+\Lambda/n+O(\log b/(n b^{3\omega/4})).
$$
For (1) the error times $s$ is $o(1/\log b)$. This proves (2) by subtracting the Perron term. In particular no Perron estimate on the effective action and no preservation of its spectrum under coarse graining were assumed.

## 6. Counting levels

For $\nu$ as in (4) define a positive measure by atoms at $n b^\nu E_j$ of mass $b^{-3/2+9\nu/2}/\log b$ per state, counting finite log energies. For each fixed $w>0$ its Laplace transform tends by (2) to
$$
                 \frac{1-3\nu}{2^{9/2}\sqrt{\pi}}\, w^{-9/2}.
$$
For the noninteger time $w n b^\nu$ squeeze by the neighboring integer times using positivity. To recover masses on finite intervals, multiply by $e^{-x}$ and map $x$ to $e^{-x}\in[0,1]$. Every nonnegative integer moment, including total mass, converges to the corresponding moment of the same transform of the measure with density
$(1-3\nu)x^{7/2}/(2^{9/2}\sqrt{\pi}\Gamma(9/2))$.
Polynomial approximation on the compact interval proves weak convergence there. Undo the weight on $[0,u]$ using the absence of endpoint atoms in the limit. This proves (4). The counts tend to infinity for every such $u$, whereas the Perron eigenspace has dimension one. That proves the stated gap upper bound.

A fixed terminal spatial size in the [long-time lower bound](WILSON_SYM27_BRIDGE_COST.md) can also be examined by (2) whenever enough previous steps are available. For instance, if $n=2^k m$ with $m$ fixed, stop instead at $i=k-\lceil\log_2(b^\omega/m)\rceil\ge0$. Then $b_i=b+O(\log b)$ by the running estimates, and $n/2^i$ is between $b^\omega$ and $2b^\omega$. The estimates use the common original $Z_B$ irrespective of the stopping choice. Thus along a long enough refinement the long-clock lower bound and the short-clock multiplicities concern the same fine transfer. They do not provide a spatially uniform lower bound as the physical volume diverges.

