# All linear plaquette readings on a macroscopic Wilson slab

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Finite checks](scripts/wilson_plaquette_limit.py) · [Record](data/wilson_plaquette_limit.json) · [Prescribed susceptibility](WILSON_VACUUM_LEADING.md) · [Short slab bound](WILSON_PRESCRIBED_BAND.md) · [Scalar version](WILSON_SCALAR_SATURATION.md)

At a fixed physical period in the prescribed construction, **the covariance of all scaled plaquette prices approaches that of three independent Gaussian lattice curvatures in operator norm**. In particular every linear combination in a slab loses its entire ordinary-variance fraction at bounded physical energy if the two reflected slabs leave a diverging number of free ticks. The coefficients and the number of faces may depend arbitrarily on the cutoff. With the [quantitative covariance estimate](WILSON_QUANTITATIVE_COVARIANCE.md), [§6](#6-quantitative-bound-for-linear-readings) gives an explicit upper bound for this fraction, including a gain for sparse rows.

This is a conditional analytical argument. The hypotheses on the pressure, transfer and prescribed recursion matter. The result does not exclude a low-energy state whose overlap with every variance-normalized linear plaquette reading tends to zero. The [nonlinear extension](WILSON_PLAQUETTE_NONLINEAR.md) handles arbitrary bounded functions of a fixed number of these sums. More general readings remain open.

## 1. Statement and inputs

Use the ordinary periodic $SU(2)$ Wilson four-cube $\Lambda_0$ with $n^4$ sites, $4\mid n$, $n\to\infty$, half traces $W_f$, price $1-W_f$, probability Haar and $b\asymp\log n$. Write $V=n^4$ and let $P_n$ be the orthogonal projection on the image of the lattice curl from real edge fields to real oriented face fields, with one chosen positive orientation per coordinate plane. For any complex face coefficients $w$ let $D_w$ be the diagonal matrix of the coefficients. We prove
$$
 \boxed{\displaystyle
 \sup_{\|w\|_2=1}
 \left|b^2\operatorname{Var}\!\left(\sum_f w_f W_f\right)
        -\frac32\operatorname{Tr}(P_n D_w P_n D_w^*)\right|\longrightarrow0.}  \tag{1}
$$
The variance uses absolute squares. Thus the comparison concerns covariance matrices of dimension $6V$.

We use two inputs.

* Use the ordinary axial and diagonal transfer identities, and assume $H=O(1)$ in [the orientation argument](WILSON_ORIENTATION_CURVATURE.md#1-exact-setting). The one-reference pressure bound A6 at a fixed positive physical length at most one quarter of the cube side suffices. This hypothesis is only at the tested coefficient.
* Use the mean and variance limits (1) of [Leading susceptibility](WILSON_VACUUM_LEADING.md#1-result) at the prescribed $b=t_N$ with $n=P_pD_N$ and $p$ fixed. For the mean use also the stated uniform estimate in a fixed real neighborhood. That note and [Vacuum response](WILSON_VACUUM_RESPONSE.md) specify the pinned real recursion estimates used to derive them. The proof below works for any sequence with these input limits.

Let $C_n$ denote the covariance matrix of $b(1-W_f)$ and let $G_n$ have entries $(3/2)|(P_n)_{fg}|^2$. Both are translation invariant. Write their six-by-six Fourier matrices as $\widehat C_n(p),\widehat G_n(p)$, where $p$ is a **four-dimensional** tick momentum. We need three consequences of the local estimates.

1. [Dirichlet variance](WILSON_DIRICHLET_VARIANCE.md) gives $C_n-G_n\succeq-o(1)I$ uniformly as a quadratic form. The same estimate holds in the individually normalized law on the tilted torus $\Lambda_1$ of [the orientation calculation](WILSON_ORIENTATION_CURVATURE.md#2-summable-differences-on-two-tori), with its own curl projection.
2. By [the local Gaussian limit](WILSON_LOCAL_GAUSSIAN.md), every fixed-offset covariance on either torus converges to $G_{\alpha\beta}(x)=(3/2)|P_{\alpha\beta}(0,x)|^2$ for the infinite-lattice projection $P$. Covariances of two fixed face patterns tend to zero at any sequence of separations going to infinity in the actual quotient. On the tilted torus the required pressure comparison follows by cutting both tori into identical open boxes of side $n/2$ and using the mean estimate at adjacent real coefficients. The tilted partition ratio is between $1$ and $H$ by the diagonal transfer with and without the closing translation.
3. For any fixed pair of centered scaled face patterns the high differences in [the orientation calculation (4)](WILSON_ORIENTATION_CURVATURE.md#2-summable-differences-on-two-tori) have bounds independent of $n$ by [the marked rectangle estimate](WILSON_MARKED_RECTANGLES.md). In fact their absolute values at $x$ are at most $C(1+\max_l\operatorname{dist}(x_l,(n/2)\mathbb Z))^{-8}$, in either normalization. The argument there applies also to different types of face in the two slots.

Here are two useful details about convergence. First, $G$ is absolutely summable. The rows of $P$ are square summable, with squared norm the corresponding diagonal entry. On either finite torus the entries of its projection at any fixed offsets converge by Fourier Riemann sums. The multiplier is bounded and continuous except at zero, where we set it to zero. The character meshes tend to Haar since every fixed nontrivial Fourier monomial eventually has average zero. The diagonal entries converge as well, so the $\ell^2$ tails of each projection row outside large fixed neighborhoods are uniformly small in the limit. It follows that the finite Gaussian kernels converge with $\ell^1$ tails. In particular $\widehat G_n(p_n)\to\widehat G(p)$ whenever $p_n\to p$. For the sum of all six species at zero momentum the limiting Gaussian value is $9/2$, since the multiplier has rank three away from zero.

Second, the high differences of the Wilson covariances converge with $\ell^1$ tails too. The bound in item 3 leaves at most sixteen neighborhoods, centered at classes of $(n/2)\mathbb Z^4$. The total outside their radius-$R$ balls is $O((1+R)^{-4})$ by dyadic summation. Except for the actual zero class, these centers have quotient distance at least $n/2$ from zero. The bounded-radius contributions there vanish by item 2, including every fixed translation in the difference. This handles the possible extra centers on a skew torus.

## 2. Why an orientation difference cannot retain a zero mode

Choose distinct axes $i,j,k$ and put $e_+=e_i+e_j$. Use the scaled cell difference $F=b(A_{ik}-A_{jk})$ of [§3 of the orientation argument](WILSON_ORIENTATION_CURVATURE.md#3-comparing-the-shifted-and-unshifted-diagonal-clocks), where $A_\alpha$ averages the four parallel faces of type $\alpha$. In this section expectations on each torus use their **own** probability normalization. The mean of $F$ is zero by symmetry. With $N=n/2$ and $l=0,1$ set
$$
        h_{l,n}(m)=\sum_{x_i+x_j=2m\bmod n}\mathbb E_l[F(0)F(x)],
                 \qquad m\in\mathbb Z/N .
$$
These equal the second moments of the normalized diagonal row sums at displacement $m$. The reflection argument and the marked moment improvement give
$$
 \begin{aligned}
  &h_{1,n}(m)\le0,\qquad |h_{0,n}(m)|\le H[-h_{1,n}(m)]
                                &&(m\ne0),\\
  &\sum_m|h_{l,n}(m)|\le C . &&
 \end{aligned}                                                       \tag{2}
$$
The first line uses the antisymmetric row insertion on the unshifted torus. Its trace bounds the original trace with the closing shift. No sign for the shifted correlation is assumed.

Let $h(m)$ be the corresponding infinite Gaussian layer sum, formed from the covariance of the same cell differences with the scaled face covariance replaced by $G$. It belongs to $\ell^1(\mathbb Z)$. We first show
$$
                        h_{l,n}(m)\longrightarrow h(m)
                      \quad\text{for each fixed integer }m.          \tag{3}
$$
Indeed the 32nd forward difference with step two of $h_{l,n}$ is the layer sum of the 32nd spatial difference with step $2e_+$. By the two convergence details in §1 it tends to the corresponding difference of $h$. On each fixed ball the layer condition modulo $n$ becomes equality. Any pointwise subsequential limit of the $h_{l,n}$, represented on centered integer intervals, is in $\ell^1$ by (2). Its difference from $h$ therefore belongs to $\ell^1$ and has zero 32nd difference of step two. It vanishes, since on each parity it is a polynomial sequence tending to zero at infinity. Diagonal subsequence extraction proves (3).

Let $D$ denote the difference of the two **raw** face types $ik,jk$, and $g_D$ the infinite Gaussian zero-momentum variance of that difference. Each such face enters the sum of $F$ over even layers exactly twice with factor $b/4$, since one of its two complementary axes changes the layer parity. Translation invariance gives
$$
   \sum_m h_{l,n}(m)=
      \frac{b^2}{2V}\operatorname{Var}_l\sum_x(W_{ik}(x)-W_{jk}(x)),
       \qquad \sum_{m\in\mathbb Z} h(m)=g_D/2.                       \tag{4}
$$
For the second identity, sum the Gaussian covariance over even layers. The second slot contributes one half the full sum by the same face count and the first slot has total coefficient one for each averaged orientation, with its indicated sign. Absolute summability justifies the rearrangement.

On $\Lambda_1$, (4) and the Dirichlet lower estimate imply $\liminf_n \sum_m h_{1,n}(m)\ge g_D/2$. But the tail away from zero has just one sign. For every fixed $R$,
$$
  \limsup_n\sum_{|m|>R}|h_{1,n}(m)|
    \le\sum_{|m|\le R} h(m)-g_D/2 .
$$
The right side tends to zero. Now (2) transfers this tightness to the ordinary cube, and (3)–(4) give
$$
                  D^*\widehat C_n(0)D\ \longrightarrow\ g_D.        \tag{5}
$$
This use of the tilted torus is needed because the shift can change the sign of individual terms on the cube.

## 3. From six zero modes to the full operator norm

Put $R_n(p)=\widehat C_n(p)-\widehat G_n(p)$. By the uniform Dirichlet bound there are $\epsilon_n\to0$ such that $R_n(p)+\epsilon_n I\succeq0$ for every character.

At zero momentum (5) gives convergence to zero of the residual quadratic form on every exchange difference of face types sharing one index. These differences span the five-dimensional space of coefficient sums zero because the graph of the six types linked by such exchanges is connected. The remaining vector of six ones has residual tending to zero by the prescribed variance limit $9/2$. Choose a fixed basis from this list. Cauchy–Schwarz for the positive matrix $R_n(0)+\epsilon_n I$ bounds each mixed entry in that basis by the geometric mean of two vanishing diagonal terms. Thus $R_n(0)\to0$.

Next take any sequence $p_n\to p$ with some $p_i\notin\{0,\pi\}$ modulo $2\pi$. Apply the high-difference convergence from §1 on the ordinary cube to each raw centered scaled face covariance with step $2e_i$. Taking its Fourier transform yields
$$
 (e^{2ip_{n,i}}-1)^{16}(\widehat C_n(p_n))_{\alpha\alpha}
       \longrightarrow (e^{2ip_i}-1)^{16}\widehat G_{\alpha\alpha}(p)
$$
with a consistent phase convention. The multiplier on the right is nonzero. This proves convergence of the diagonal entries.

For limits at the remaining corners, use that each raw face Fourier variance is nonincreasing in the absolute angle in each coordinate separately on $[0,\pi]$. To check this, use that coordinate as the clock. For a perpendicular face use a cut insertion and for a face containing the clock a symmetric one-step insertion. At nonzero angles subtract the contact-independent baseline at $\pi$ as in [the derivation of (10)](WILSON_ORIENTATION_CURVATURE.md#4-a-bound-on-all-four-dimensional-fourier-modes). Every geometric term is a positive multiple of
$$
     \frac{1+\cos t}{1-2r\cos t+r^2}\qquad(0\le r<1).
$$
It decreases in $|t|$. Equal eigenvalues give only a possible additional contribution at zero after subtracting the baseline. Zero angle is maximal by the nonnegative off-contact correlations. The argument is unchanged at cut insertions, whose geometric weights carry an additional nonnegative transfer factor.

If $p=0$, use the bound at the origin already proved. If $p$ has a component $\pi$, decrease that absolute angle to the closest available angle to $\pi-\delta$ with fixed $0<\delta<\pi/2$. The new limiting character has a nonexceptional component. This gives an upper bound by the Gaussian value at that modified limit. Send $\delta\downarrow0$ using continuity of $\widehat G$. In both cases the lower bound follows from $R_n+\epsilon_n I\succeq0$. The residual diagonals therefore tend to zero along every convergent sequence of characters. By compactness this convergence is uniform. Cauchy–Schwarz in the positive matrix again gives the off-diagonal result, proving (1).

## 4. Consequences for arbitrary separated linear readings

Let $A,B$ be centered sums of any distinct plaquette traces with coefficient vectors $u,v$. If the quotient distance between their supports tends to infinity in ticks, then
$$
       |\mathbb E(\overline A B)|
             \le o(1)b^{-2}\|u\|_2\|v\|_2
             \le o(1)\sqrt{U(A)U(B)} .                            \tag{6}
$$
Indeed the off-block matrix of $G_n$ has vanishing absolute row and column sums by the Gaussian tail estimate in §1. The operator error is $o(1)$ by (1). Use [the two-link lower bound](WILSON_CELL_CURVATURE.md#3-a-uniform-lower-bound-on-the-ordinary-variance) for the second inequality. There is no cardinality restriction on the two supports. The same argument works for two arbitrary spatial shapes, with no reflection convention.

For the spectral statement take a time slab of width $0\le r<n/2$ and set $d=n-2r$. Let $G$ be any nonzero centered linear combination on that slab. Use the signed tick-energy measure $\nu_G$ at touching reflected slabs. Suppose $d\to\infty$ and $\theta=\theta_n\ge0$ tends to zero. Then
$$
  \boxed{\displaystyle
         \sup_G\frac{\nu_G(E\le\theta)}{U(G)}\longrightarrow0 .}    \tag{7}
$$
In particular this allows any fixed physical energy, any fixed physical slab width less than half the period, and all spatial weights at the prescribed coupling.

To prove (7) choose an integer $L\to\infty$ with $3L\le d$ and $2L\theta\le1$, for example the integer part of $\min(d/3,1/(2\theta))$ with $1/0=+\infty$. At free gap $j=L$ the reflected pairing is between two ordinary readings with the same variance and with both separating gaps at least $L$. By (6) and the [positive heat pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference),
$$
      \nu_G(E\le\theta)\le e^{j\theta}\int e^{-jE}\,d\nu_G(E)
                     \le o(1)U(G).
$$
This also controls static and negative transitions. The argument requires no comparison of ordinary variance to the size of a continuum renormalization.

## 5. The rate for a single row or a sparse slab

For one orientation $\alpha$ take the unit spatial Fourier sum of its **scaled** centered faces at time $t$. Write $K_n(t,k)$ for the ordinary covariance with its time-zero copy at spatial character $k$. Reflection gives $K_n(t,k)\ge0$ for all $t$, using the cut or the symmetric one-tick insertion as appropriate. Let $K_n^G(t,k)$ be its Gaussian comparison. By (1), uniformly in $k$,
$$
 \sum_t K_n(t,k)=\sum_t K_n^G(t,k)+o(1),\qquad
              K_n(t,k)=K_n^G(t,k)+o(1)
$$
for every fixed signed time. The first equality is the Fourier matrix at temporal angle zero and the second follows by Fourier inversion in that angle. The summed absolute Gaussian tail in time tends uniformly to zero by §1. Subtracting any fixed central window from the total, then increasing the window, gives
$$
             \sup_k\sum_{\operatorname{dist}(t,n\mathbb Z)\ge L}
                        K_n(t,k)=o(1) \qquad(L\to\infty).          \tag{8}
$$
Here the signs are needed only for the actual single-orientation covariance. The Gaussian comparison can be bounded in absolute value.

Suppose the slab is covered by $m$ occupied one-tick rows, with a cut counted as one. Assign each face exactly once. Split into at most $9m$ readings, each on a single cut or a single temporal face type in one row, keeping arbitrary spatial weights within it. At fixed gap $j$, the reflected heat form is positive, so its value for $G$ is at most $9m$ times the sum of its values on these readings. For a reading with starting tick $i$ and width $\rho=0$ or $1$ from the facing boundary, its separation from its reflection is $j+2i+\rho$. As $L\le j<2L$ varies these are distinct times with distance at least $L$ from either end of the circle. By (8) and spatial Parseval the sum over these $j$ for that reading is at most $o(1)b^{-2}$ times its squared coefficient norm. Average over the $L$ gaps, using $e^{j\theta}\le e$ and the ordinary variance lower bound as before. Together with (7) this proves
$$
     \frac{\nu_G(E\le\theta)}{U(G)}
             \le o(1)\min\{1,\ m(\theta+1/d)\}.                   \tag{9}
$$
The $o(1)$ is independent of the weights and number of rows, along the chosen sequence of gaps and energies. In particular the fraction for a single row is $o(1/n)$ at $\theta=O(1/n)$. A separate [scalar proof](WILSON_SCALAR_SATURATION.md) works near zero spatial momentum with weaker inputs.

The estimates concern **ordinary-variance normalization**. They give neither an exponential decay rate at large physical time nor a bound for unrestricted readings of an increasing number of these traces. A gap in the continuum spectrum would require additional information of that kind, or an independent sufficient criterion such as [the two-size pressure test](WILSON_DYADIC_TEST.md).

## 6. Quantitative bound for linear readings

Retain §1 and use the **rates** in [Quantitative covariance §1](WILSON_QUANTITATIVE_COVARIANCE.md#1-quantitative-inputs-and-result). In particular for $S=\sum_f(1-W_f)$ we use $t\,\mathbb E_t S/V=9/2+O(b^{-57/256})$ uniformly for $|t-b|\le c_*$ with fixed $c_*>0$, and $b^2\operatorname{Var}_b(S)/V\le9/2+O(b^{-49/256})$. The ordinary and diagonal transfer assumptions and $H=O(1)$ at this same coefficient are unchanged. Constants can depend on this input and the fixed physical period.

Use the signed tick-energy measure and slab notation of §§4–5. Write $s=\theta+1/d$, where $\theta\ge0$ and $d=n-2r>0$. For any nonzero centered linear reading $G$ on the slab, covered by $m\ge1$ occupied rows as in §5, we have for all sufficiently large $n$
$$
 \boxed{\displaystyle
       \frac{\nu_G(E\le\theta)}{U(G)}
            \le C\big(b^{-1/116}+s^4\big)\min\{1,ms\}.}            \tag{10}
$$
For a one-tick row at fixed physical energy this gives $O(b^{-1/116}/n)$, uniformly over its spatial weights. The bound includes static and negative transitions.

### A fourth-power tail for the Gaussian kernel

Take the box length $L=\lfloor b^{1/29}\rfloor$ in [Quantitative covariance (2)](WILSON_QUANTITATIVE_COVARIANCE.md) and put $\varepsilon=b^{-1/116}$. Thus $\|C_n-G_n\|_{\rm op}\le C\varepsilon$ since $L^{-1/4}=O(\varepsilon)$. For the spatial decay estimate we use a third difference of the curl projection multiplier.

Let $\Pi(p)$ be the [Fourier multiplier of $P_n$](WILSON_DIRICHLET_VARIANCE.md#6-the-orientation-constant), with value zero at the origin. Use $|p|$ for Euclidean distance to zero modulo $2\pi\mathbb Z^4$. The multiplier is bounded and its third derivatives away from the origin have size at most $C|p|^{-3}$. Indeed its entries are sums of quadratic products of $e^{ip_i}-1$ and their conjugates divided by $\sum_i|e^{ip_i}-1|^2$. Near zero the denominator is comparable to $|p|^2$ and the derivatives through order three of numerator and denominator have size at most $C|p|^{2-j}$ at order $j$. The quotient rule gives the bound, and away from zero the multiplier is smooth.

For a grid angle $0\le\omega<2\pi$ in direction $i$ write $\Delta_{\omega e_i}\Pi(p)=\Pi(p+\omega e_i)-\Pi(p)$. Uniformly over such angles,
$$
    \frac1V\sum_p\|\Delta_{\omega e_i}^3\Pi(p)\|_{\rm HS}^2
                       \le C\omega^4 .
$$
This is immediate at zero and for $\omega\ge1$. Otherwise $\omega\ge 2\pi/n$. Within $|p|\le6\omega$ use the uniform bound and the count $O(V\omega^4)$. Outside that ball the segments in the third difference stay at distance at least $|p|/2$ from zero. Integrating the third derivative gives a bound $C\omega^3/|p|^3$. A dyadic shell of radius $R\ge6\omega$ has at most $CVR^4$ points, so its contribution to the mean square is at most $C\omega^6/R^2$. These sum to $O(\omega^4)$. Since $(G_n)_{\alpha\beta}(x)=\frac32|(P_n)_{\alpha\beta}(x)|^2$ in position space, Parseval gives
$$
   \sup_\alpha\sum_{\beta,x}|1-e^{i\omega x_i}|^6
                        (G_n)_{\alpha\beta}(x)\le C\omega^4.
$$

For an integer $1\le J\le n/2$ put $M=\lceil n/J\rceil$, $\omega_a=2\pi a/n$, $u(t)=\operatorname{dist}(t,n\mathbb Z)$ and
$$
     B_J(t)=\frac1M\sum_{a=0}^{M-1}|1-e^{i\omega_a t}|^6 .
$$
For $u(t)\ge J$, the geometric sum gives
$$
 \left|\frac1M\sum_{a=0}^{M-1}e^{i\omega_a t}\right|
      \le \frac{1}{M\sin(\pi u(t)/n)}
      \le \frac{n}{2Mu(t)}\le\frac12 .
$$
Thus the average of $|1-e^{i\omega_a t}|^2$ is at least one there. Jensen's inequality for its cube gives $B_J(t)\ge1$ on this tail. On the other hand $\omega_a<2\pi/J$ for every term, so the Parseval estimate yields
$$
      \sup_\alpha \sum_{\beta,x} B_J(x_i)
                          (G_n)_{\alpha\beta}(x)\le C J^{-4}
$$
in any axis. The entries of $G_n$ are nonnegative. Summing the bound over the four axes controls the absolute row and column sums outside quotient sup distance $J$ by $CJ^{-4}$.

### Separated supports and the time tail

For two face sets at distance at least $J$ in ticks, apply the Schur bound to the Gaussian block between them. Combining it with the operator error and the [ordinary variance lower bound](WILSON_CELL_CURVATURE.md#3-a-uniform-lower-bound-on-the-ordinary-variance) gives the quantitative form of (6),
$$
 |\mathbb E(\overline A B)|\le C(\varepsilon+J^{-4})
                                      \sqrt{U(A)U(B)}.             \tag{11}
$$
Here the coefficient estimate before dividing by the ordinary norms carries $b^{-2}$, converting scaled prices to half traces.

For one orientation and the normalization of §5 we also claim
$$
        \sup_k \sum_{u(t)\ge J} K_n(t,k)
                        \le C(\varepsilon+J^{-4}).                \tag{12}
$$
At fixed spatial momentum $k$, the temporal Fourier sums of $K_n(t,k)$ and $K_n^G(t,k)$ are diagonal entries of the respective four-dimensional multipliers. They differ by at most $C\varepsilon$ at every grid angle. The expansion of $|1-e^{i\omega_a t}|^6=(1-e^{i\omega_a t})^3(1-e^{-i\omega_a t})^3$ has absolute coefficient sum at most $2^6$, including when frequencies coincide modulo $2\pi$. Thus the two sums against $B_J$ differ by at most $64C\varepsilon$. Taking absolute values in the spatial Fourier sum, the Gaussian estimate in the time axis gives $\sum_t B_J(t)|K_n^G(t,k)|\le CJ^{-4}$. Finally $K_n(t,k)\ge0$ and $B_J\ge\mathbf1_{\{u(t)\ge J\}}$. These prove (12) uniformly in $k$, with no sign needed for the Gaussian time correlations.

### Free gaps and row count

For $s\ge1/8$ use $\nu_G(\mathbb R)\le U(G)$ by Cauchy–Schwarz on touching reflected slabs, since $s^4\min\{1,ms\}\ge 8^{-5}$ in this case. For $s<1/8$ choose $J=\lfloor1/(3s)\rfloor$. Then $3J\le d$, $2J\theta\le1$ and $J^{-1}\le6s$. For each integer $J\le j<2J$ both free gaps are at least $J$. The [reflected heat pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) at $j$ majorizes $e^{-1}\nu_G(E\le\theta)$. Applying (11) to the reading and its reflected copy gives the first bound $C(\varepsilon+J^{-4})U(G)$ on the band weight.

For the second bound split into the at most $9m$ single-orientation readings of §5. For a piece of width $\rho$ starting $i$ ticks from the facing boundary, with $i+\rho\le r$, the time separation is $j+2i+\rho$. These times are distinct as $j$ varies and lie in $[J,n-J]$ since $n-j-2i-\rho\ge d-j$. With spatial coefficients $w$ of this piece, spatial Parseval and (12) bound the **sum** of its reflected heat pairings over the $J$ gaps by $Cb^{-2}\|w\|_2^2(\varepsilon+J^{-4})$. At each gap the heat form is positive semidefinite, so Cauchy–Schwarz costs at most $9m$ times the sum of the separate forms. Averaging over the gaps and using the variance lower bound on the full reading gives
$$
             \nu_G(E\le\theta)\le
                 C(m/J)(\varepsilon+J^{-4})\,U(G).
$$
Taking the better of the two estimates proves (10). The power here concerns the fraction of ordinary variance in this linear observation class. It does not give a lower bound on the support of the reconstructed spectrum.
