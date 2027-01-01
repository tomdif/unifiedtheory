# An ultraviolet spectral density from separated Wilson readings

25 December 2026 AST · Conditional proof for review · [Continuous translates](WILSON_TERMINAL_NET.md) · [Lattice signal](WILSON_TERMINAL_SIGNAL.md) · [Gaussian symbol](WILSON_SYM27_LOCALITY.md)

## 1. What is measured

Use the assumptions of the two signal proofs, including the unverified uniform marked estimates. Fix the penalty and the forward measurement throughout. At a stopping depth $k$ write $d=2^k$ and $b=b_k$. Consider the following ultraviolet limit
$$
                 k\longrightarrow\infty,\quad b\longrightarrow\infty,
            \qquad \min_i\lfloor L_i/d\rfloor\ge C_* b .              \tag{1}
$$
Increase the fixed size constant as in [the arc argument](WILSON_TERMINAL_ARCS.md). Time can also be infinite. The coefficient here is the coefficient **after** stopping. This is a different limit from sending the cutoff to infinity while keeping $b$ in a fixed window.

Take the unaveraged scalar $f$ of [the lattice signal (4)](WILSON_TERMINAL_SIGNAL.md#3-returning-to-a-bounded-reading-of-the-original-field), subtract its mean and set
$$
             A=\theta \tau_{-w d e_4} f,\qquad
             B'=\tau_{w d e_4} f
$$
with $w=r+1$. Use a fixed spatial offset $h\in\mathbb Z^3$ in units $d$, possibly zero. Let $\mu$ be the **mixed** reflected spectral measure of $A$ and $\tau_{dh} B'$, in energy $s$ in units of $d$ ticks. Thus a positive gap of $n d$ has multiplier $e^{-ns}$. On a finite torus this means the measure of energy differences with the endpoint weights in [the calibration formula](WILSON_FILTER_CALIBRATION.md#2-the-calibration-and-the-class-of-measurements). The measures are real signed, of total variation at most one by polarization and the endpoint bounds. In finite time the second endpoint also gives $\int e^{-(L_4/d-4w)s}\,d|\mu|(s)\le1$.

There is a positive $s_0=s_0(h)$ such that for every continuous test $\psi$ of compact support inside $(0,s_0)$
$$
    \lim_{(1)}\int \psi(s)\,d\mu(s)
       =\int \psi(s)e^{-2ws} D_h(s)\,ds,\qquad
    D_h(s)=\frac{s^7}{840\pi^4(1+2\sigma_\infty)^5}+O_h(s^9)>0.     \tag{2}
$$
Here $\sigma_\infty$ is the limiting one-color Gaussian variance of face 12. Equation (2) also holds for the [subsequential continuum family](WILSON_TERMINAL_NET.md) by sending $a\to\infty$, with a decreasing smoothing parameter $\rho_a\to0$ and all three $|h_i|>2r+4$. In this case $s=2^{-a}H$ denotes the rescaled spectral variable of the continuum Hamiltonian. Neither statement asserts absolute continuity of the spectrum before the indicated limit.

In particular every nonempty open subinterval of this window has positive mass for both **diagonal** spectral measures, bounded below by a constant for that interval for all sufficiently advanced members. We will use the sign of the limiting mixed measure on the interval. There is no implicit assumption that the off-diagonal weights at finite cutoff have one sign.

## 2. Limiting Gaussian time coefficients

Write $R(h,n)$ for the limiting covariance of the one-color face 12 at separation $(h,n)$. The limit exists by the covariance convergence in [the soft calculation, §1](WILSON_SYM27_SOFT.md#1-recursion-and-sharp-penalty-threshold), since the two curl factors cancel the inverse Laplacian singularity and a uniform bound suffices. In particular $\sigma_\infty=R(0,0)$ is finite.

Here is a more precise fact than the $n^{-4}$ asymptotic. In some fixed neighborhood of zero momentum $k=(p,q)$, $p\in\mathbb R^3$, the limiting diagonal symbol has the form
$$
          \frac{P(p,q)}{p\cdot p+q^2}+H_0(p,q),\qquad
         P(p,q)=p_1^2+p_2^2+O(|(p,q)|^4),                            \tag{3}
$$
with holomorphic numerator and remainder. Away from zero the symbol extends through a fixed strip about each compact part of the real torus. To check this use (4)–(5) of [the locality calculation](WILSON_SYM27_LOCALITY.md#3-isolating-the-only-pole-near-the-real-torus). In midpoint conventions the diagonal entry is that of $4 R_{\rm curl} C_k R_{\rm curl}^{\top}$ where $R_{\rm curl}$ is exterior multiplication by $\sin(k/2)$, and $C_k$ here denotes the link covariance at the given depth. The zero-alias numerator has the stated expansion by $W=I+O(|k|^2)$, the denominator tends to $k\cdot k$ on complex compact sets by the explicit sine formula, and all other curled terms are uniformly holomorphic and bounded. Take a normal subsequence of these holomorphic terms and the numerator. Equality on the real domain identifies the resulting expression for the limiting covariance. The same argument off zero gives the continuation claimed there. Midpoint phases cancel on this diagonal entry, which is periodic. Reflection in the fourth direction leaves face 12 unchanged, so one may take both pieces even in $q$. The analogous symmetries of the diagonal entry in each spatial direction also hold, by reflection of the linear path rule and the variance under link reversal. Average the pieces over these reflections.

Fix a small $\epsilon>0$. For $0<|p|<\epsilon$ shift the time Fourier integral upwards to $\Im q=2\epsilon$, crossing only $q=i|p|$. Choose $\epsilon$ so that near zero (3) applies and the rest of the contour is in the nonsingular extension. Vertical sides cancel by periodicity. For $|p|\ge\epsilon$ a separate uniform positive shift avoids all poles. The shifted integrals are $O(e^{-c n})$. Hence
$$
 \begin{split}
 R(h,n)&=\int_0^\epsilon e^{-ns}d_h(s)\,ds+O(e^{-cn}),\\
 d_h(s)&=\frac{s}{2(2\pi)^3}\int_{S^2} e^{is h\cdot u} P(su,is)\,d\Omega(u)
                  =\frac{s^3}{6\pi^2}+O_h(s^5).                    \tag{4}
 \end{split}
$$
Indeed the residue has factor $1/(2|p|)$ after the normalized time integral. The angular integral of $u_1^2+u_2^2$ is $8\pi/3$. The odd imaginary term cancels and the expression is real. We can decrease $\epsilon$ at will, adjusting the exponential error.

Put $A_0=1+2\sigma_\infty$ and
$$
      F_h(n)=(A_0^2-4R(h,n)^2)^{-3/2}-A_0^{-3}.
$$
This is the covariance of the two scalar Gaussian readings. Write $\sum_{l\ge1} c_l z^{2l}$ for the analytic function in this display with $z$ in place of $R(h,n)$. In particular $c_1=6A_0^{-5}$. Decrease $\epsilon$ until the $L^1$ norm of $d_h$ from (4), extended by zero off its interval, is strictly inside the radius of convergence. Then
$$
       F_h(n)=\int_0^\infty e^{-ns}D_h(s)\,ds+O(e^{-c'n}),\qquad
         D_h=\sum_{l\ge1} c_l\,d_h^{*2l}.                           \tag{5}
$$
This identity is needed only for large $n$, where the omitted exponential error is controlled by a bounded derivative. The series converges absolutely in $L^1$. At small $s$ the leading term uses $\int_0^s x^3(s-x)^3 dx=s^7/140$. The error of this convolution is $O_h(s^9)$. All higher terms are $O_h(s^{15})$ in sum, for example by bounding the $m$-fold convolution by $C^m(3!)^m s^{4m-1}/(4m-1)!$ there. This proves the coefficient in (2).

## 3. From signed moments to a density on an open interval

Here is the required support argument. Let $\xi$ be a finite real signed measure on $[0,1]$ with moments of order $O(e^{-c n})$ at all sufficiently large integers $n$. Then $\xi$ vanishes on $(e^{-c},1]$. Indeed its Cauchy transform $\int (z-x)^{-1}d\xi(x)$ for $|z|>1$ has a Laurent expansion in $1/z$ extending to $|z|>e^{-c}$ and real on the real part of that interval. By uniqueness the continuation is the original transform in the upper half-plane of this exterior. The negative imaginary part at height $\epsilon$ divided by $\pi$ is the Poisson integral of the measure. It tends uniformly to zero on compact real intervals there, and weakly back to the measure by the approximate identity. Include a neighborhood of $1$ to treat an endpoint atom. This proves the assertion without a sign restriction.

Use $x=e^{-s}$. In (1) take any subsequential weak limit of the mixed measures on this variable. Tightness, support in $[0,1]$ and passage of every fixed positive integer moment follow by the second endpoint bound and $L_4/d\to\infty$. One can take limits of the two diagonal measures at the same time. They form a positive matrix of measures with the mixed entry. For all positive integers $n$ the mixed moments converge to
$$
                    F_h(n+2w).                                     \tag{6}
$$
In fact the Wilson pairing is the covariance of two unreflected readings separated by $(h,n+2w)$ in units $d$. Their generating cones are disjoint. Apply [the local law for arbitrary periods](WILSON_TERMINAL_ARCS.md#3-matching-a-rectangular-array-of-readings) to these two fixed readings and use Gaussian covariance convergence. The same argument works in stationary time by passing the finite-time bound to the limit at each cutoff.

Subtract the pushforward of $e^{-2ws}D_h(s)\,ds$ to $[0,1]$ from any mixed limit. Its moments decay exponentially by (5)–(6). Apply the support argument and choose $s_0<c'$ small enough for positivity. This gives (2) for all mixed limits, which proves the claimed convergence against the indicated tests. For any interval in $(0,s_0)$ choose a nonnegative continuous function $\psi\le1$ of compact support inside it with positive integral in (2). At sufficiently advanced stages the mixed pairing with $\psi$ is at least half that integral. Matrix positivity and the unit diagonal mass bounds give at least its squared half-integral on the indicated interval for each diagonal. This last deduction does not require convergence on sharp sets for signed measures.


## 4. In the reflection space of the small measurements

Choose the common subsequence in [the continuum construction](WILSON_TERMINAL_NET.md#4-a-single-limit-and-its-reflection-hilbert-space) to include every $\rho_a$, for example $\rho_a=\rho/(1+a)$, and use its two vectors of §5 with this choice of smoothing at scale $a$. Translate the second spatially by $2^{-a}h$. We test $e^{-2^{-a}H}$ at integer powers $n\ge1$. The corresponding unaveraged lattice products would have the displacement in (6), with depth $k=j-a$. Averaging changes any one of these covariances by at most $C\rho_a$ by (1) of that proof since all four projections are separated. The local comparison for each fixed $n,h$ costs at most $C_{n,h}/\sqrt{\log(b^\dagger-C+\sigma_*a)}$ uniformly as $j\to\infty$ at fixed $a$. Both errors tend to zero when $a\to\infty$ **after** the continuum extraction. Thus the continuum mixed measures have the same limiting moments (6). Their spectral variable $x$ is already in $[0,1]$. Repeat §3 to obtain (2).

One consequence is that for every $\eta>0$, every sufficiently large real $R$ satisfies
$$
              {\bf1}_{(R,(1+\eta)R)}(H)\ne0 .                      \tag{7}
$$
For example choose $a$ so that $2^{-a}R$ is between $s_0/(4(1+\eta))$ and $s_0/(2(1+\eta))$. On this compact interval of lower endpoints every open window contains one from a fixed finite list of open subintervals with closures inside $(0,s_0)$. Apply the diagonal conclusion of §3 to all of them. This argument does not exclude small holes of fixed absolute size at large $R$.

## 5. The finite-volume count in a prescribed band

Take $h=0$ and a fixed open band $I$ with closure inside $(0,s_0(0))$. In stationary time and for sufficiently large $b,k$ with the spatial sizes in (1), the diagonal conclusion gives weight $\delta_I>0$ for $B'$ on $I$. The assertion is uniform by the sequential statement in §3. Use [the proxy argument](WILSON_TERMINAL_SIGNAL.md#5-counting-linearly-many-states) on the spatial subset supplied by [the arc comparison](WILSON_TERMINAL_ARCS.md#3-matching-a-rectangular-array-of-readings). Enlarging $b$ makes the squared error per site smaller than the required fraction of $\delta_I$. Thus
$$
   \#\{E^0_{\rm tick}:\ d E^0_{\rm tick}\in I\}\ \ge\
                    c_I\prod_{i=1}^3(L_i/d)                         \tag{8}
$$
counting multiplicities. The constants may deteriorate as $I$ approaches zero or becomes narrow. In particular nothing in (2) or (8) ensures energies approaching zero **in the original stopping units**. Under (1) the ratio $D/d$ tends to infinity. The windows in (7) move upwards.

