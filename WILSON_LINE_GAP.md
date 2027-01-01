# A volume-independent gap from single-link histories

21 December 2026 · Research draft · [Exact constants](scripts/wilson_line_gap.py) · [Checks](data/wilson_line_gap.json) · [Lean inequalities](UnifiedTheory/Audit/WilsonLineGap.lean)

**Claim.** On the ordinary four-dimensional anisotropic SU(2) Wilson lattice, keep **every spatial plaquette**. Let $b\ge0$ be the temporal coefficient and $s\ge0$ the spatial coefficient multiplying $1-\tfrac12\mathrm{Tr}\,U_p$. On a finite periodic spatial three-torus with all periods at least three set

$$
 q=\left\lceil\sqrt{4b^2+9}\right\rceil .
$$

Then the first energy above the vacuum, in inverse time steps, satisfies the following volume-independent lower bounds.

| Sufficient condition | $-\log(\lambda_1/\lambda_0)$ at least |
|---|---:|
| $s q\le3/112$ | $\log(5/4)/q$ |
| $s q\le1/56$ | $\log(2)/q$ |

Here $\lambda_0,\lambda_1$ are the top two transfer eigenvalues. Interpret a zero second eigenvalue as infinite energy. The argument works on the whole temporal-gauge link space and hence on the physical Gauss subspace. It uses no flux restriction, marker, extra matter or twist. It does **not** cover the weak-coupling isotropic continuum trajectory. The [older bridge argument](external/yang_mills/WilsonBridgeSamplingAndTheAnisotropicTransferGap.txt) uses $224s\lceil4(1+b)\rceil\le1$. We change the comparison by resampling an entire link history and bounding how long a discrepancy lasts inside it.

## 1. The one-link kinetic kernel

Write $x(U)=\operatorname{Tr}U/2$, $c_b(U)=e^{b x(U)}/\int e^{b x}$. Let $C_b$ act by convolution independently on each spatial link, and let $V$ be the spatial sum of $1-x(U_p)$. The transfer in temporal gauge is

$$
 T=e^{-sV/2} C_b e^{-sV/2}.
$$

It commutes with simultaneous spatial gauge transformations. Integrating the temporal links implements the gauge projection, so the physical operator is its restriction. On each finite volume the continuous positive kernel has a unique positive top eigenfunction $h$, which is gauge invariant by uniqueness. Haar measure has mass one.

For $b>0$, the multiplier on degree $l=0,1,\ldots$ on the unit three-sphere is $I_{l+1}(b)/I_1(b)$. Indeed the SU(2) character $\sin((l+1)\theta)/\sin\theta$ and Haar weight $2\sin^2\theta/\pi$ give the difference $I_l-I_{l+2}=2(l+1)I_{l+1}/b$ before division by the dimension and normalization. This also proves positivity as an operator. The Bessel identities here follow from [the angular integral](https://dlmf.nist.gov/10.32#E3) and [the recurrence](https://dlmf.nist.gov/10.29#E1).

For clarity, the decay estimate needs no large-$b$ approximation. Let $R_n=I_{n+1}/I_n$ for $n\ge1$. Differentiating gives
$R_n'=1-(2n+1)R_n/b-R_n^2$. It is positive since $R_n$ is the mean of $x$ under the density proportional to $e^{bx}(1-x^2)^{n-1/2}$ on $[-1,1]$ and the derivative is its variance. The mean identity follows by logarithmic differentiation of [the integral for $I_n/b^n$](https://dlmf.nist.gov/10.32#E2). Consequently
$$
 R_n < \exp[-\operatorname{arsinh}((2n+1)/(2b))]
 \le \exp[-\operatorname{arsinh}(3/(2b))].
$$
Since $\operatorname{arsinh}z\ge z/\sqrt{1+z^2}$ for $z\ge0$, raising the multiplier of degree $l$ to the $q$th power bounds it by $e^{-3l}$. Bounding each character by its dimension gives

$$
 \|c_b^{*q}-1\|_\infty
 \le\sum_{l\ge1}(l+1)^2 e^{-3l}
 <\frac{1+1/20}{(1-1/20)^3}-1<\frac9{40}=:\delta .
$$

At $b=0$ the density is already constant. The term $e^3>20$ follows by retaining powers through degree eight.

## 2. A whole time history in an arbitrary exterior

Fix the spatial field at time zero to $X$. Use the probability on times $1,\ldots,n$ obtained by normalizing the product of $n$ kernels of $T$ with a free final slice. Its expectation of a bounded final reading $f$ equals $(T^n f)(X)/(T^n 1)(X)$. Conditional on all links other than $i$, the history of link $i$ is a chain with kinetic transitions $c_b$ and one-time weights $e^{F_t}$. Dropping constants, $|F_t|\le4s$ since the link has four spatial plaquettes. The last time has a half weight. The initial slice contributes only constants to this conditional law.

We use the following elementary comparison. Two positive densities relative to a common measure with oscillation at most $D$ in their log ratio have total variation distance at most $\tanh(D/4)$. For the normalized ratio with range $[u,v]$ the distance is at most $(1-u)(v-1)/(v-u)$ by the chord bound on the positive part. Maximizing with $v/u\le e^D$ gives the expression stated.

**Propagation along one link.** Condition on the link at one time. For a jump of $q$ steps in either direction the unnormalized kernel to the new endpoint $y$ is between

$$
 (1-\delta)e^{-4s(q-1)} W(y)
 \quad\text{and}\quad
 (1+\delta)e^{4s(q-1)} W(y).
$$

Here $W$ includes the endpoint field and the partition function of the path beyond it. It is common to both starting values. The inequality simply bounds the $q-1$ interior weights inside the free convolution. In the backward direction a forced endpoint at time zero may instead be coupled identically. By the log ratio bound, the total variation diameter between any two starting values is at most

$$
 \tanh\big(\operatorname{artanh}\delta+4s(q-1)\big)
 \le \frac{\delta+4sq}{1+\delta\,4sq}\le\rho .
$$

Indeed the addition formula is increasing in the second hyperbolic tangent, which is at most $4sq$. In the first row the fraction is at most $12/37$, so use $\rho=13/40$. In the second it is at most $166/569$, so use $\rho=3/10$.

Maximally couple the endpoints of successive complete $q$-step intervals, filling the intervening bridges conditionally. Once equal, use the same remaining path. In an incomplete last interval use the trivial bound if still unequal. At distance $j$ from an initial disagreement the resulting mismatch probability is at most $K(j)=\rho^{\lfloor j/q\rfloor}$. This estimate allows probability one inside the first interval.

**Changing an exterior link at one time.** For each affected plaquette the change in $F_t$ has oscillation at most $4s$. If only that factor changes, the marginal at time $t$ therefore changes by at most $\tanh s\le s$ in total variation. Given the time-$t$ link the earlier and later histories are unchanged in law. Couple that marginal first and propagate outward in both directions. The probability of disagreement at time $u$ is at most $sK(|u-t|)$. A change of the initial link $X_i$ instead costs at most $K(u)$ with all exterior fields held fixed.

## 3. From the coupling to the whole transfer spectrum

Choose $L>1$ with $\rho L<1$, and $\kappa=\log L/q$. Use for each link the distance
$d_i=\sum_{t=1}^n e^{\kappa t}{\bf1}_{U_{i,t}\ne U'_{i,t}}$.
The preceding one-change estimates give costs $s e^{\kappa t}C$ and $B$ respectively, where

$$
 C=\sum_{j\in\mathbb Z}e^{\kappa j}K(|j|)
 \le q\,\frac{1+L}{2}\left(\frac{1}{1-\rho L}+\frac1{L-\rho}\right),
 \qquad
 B=\sum_{j\ge1}e^{\kappa j}K(j)\le \frac{qL}{1-\rho L}.
$$

For the bound on $C$, pair opposite $j$ (allowing zero twice) and group by $\lfloor |j|/q\rfloor=k$. The function $F(x)=L^x+L^{-x}$ is convex and increasing for $x\ge0$. Using the chord on each interval gives
$$
 \sum_{v=0}^{q-1} F(k+v/q)
 \le \frac{q+1}{2} F(k)+\frac{q-1}{2}F(k+1)
 \le \frac q2 [F(k)+F(k+1)] .
$$
Multiply by $\rho^k$ and sum the two geometric series. The bound on $B$ uses the upper endpoint in each block.

Take any two initial fields $X,X'$. Among couplings of their **full** path laws minimize the expected sum of the $d_i$. The product is compact and this cost is lower semicontinuous, so a minimizer exists. Write $D_i=\mathbb E d_i$. Leave both exteriors fixed and jointly redraw the two histories of link $i$ from their respective conditional laws. To do this with many changes, interpolate the starting link and the differing plaquette factors one at a time and glue the single-change couplings along their common intermediate laws. Each intermediate field still has the same bound. All draws can be taken measurably by the common-density part of maximal coupling, then the residual densities and conditional bridge kernels. Equivalently, use the triangle inequality for the optimal expected distance. The new joint draw preserves both full marginals. Minimality gives

$$
 D_i\le B+s C\sum_{p\ni i}\sum_{j\in p,\ j\ne i}D_j .
$$

There are twelve terms counting multiplicities. For $L=5/4$ the first row gives $12sC\le 12(3/112)(2187/703)=19683/19684$. For $L=2$ the second gives $12sC\le (12/56)(315/68)=135/136$. Hence $D_i\le B/(1-12sC)$ uniformly in $n$ and spatial volume. By the final-slice union bound, for $N$ spatial links,

$$
 \operatorname{osc}_X\frac{T^n f(X)}{T^n1(X)}
 \le 2\|f\|_\infty N\,\frac B{1-12sC}\,e^{-\kappa n}.
$$

The volume prefactor is harmless here. Choose a real eigenbasis, possible since the kernel is real. For any eigenfunction $v$ in it of positive eigenvalue $\lambda<\lambda_0$, take $f=v$. At fixed volume $\lambda_0^{-n}T^n1$ converges uniformly to $h\int h$ with $h$ normalized in $L^2$. This follows from compact spectral convergence in $L^2$ followed by one continuous-kernel step. The function $v$ is bounded by the same smoothing. The oscillation on the left divided by $(\lambda/\lambda_0)^n$ tends to a **positive** constant since $v/h$ is nonconstant. Taking $n$th roots proves $\lambda/\lambda_0\le e^{-\kappa}$ independently of $N$. The spectral theorem extends the resulting heat bound to every vector orthogonal to the vacuum. In particular this controls gauge-invariant excitations in the original model.

## 4. Continuous time and the open problem

In the [earlier bridge normalization](external/yang_mills/WilsonBridgeSamplingAndTheAnisotropicTransferGap.txt) take time spacing $1/b$ and $s=\eta/b$ while keeping spatial spacing fixed. Since $q/b\to2$, the two rows imply the following bounds for the interacting Hamiltonian
$H_\eta=\tfrac12\sum_e(-\Delta_{S^3,e})+\eta V$.

| Magnetic coefficient | Gap at least |
|---|---:|
| $0\le\eta<3/224$ | $\log(5/4)/2$ |
| $0\le\eta<1/112$ | $\log(2)/2$ |

For completeness, at fixed spatial volume put $w=e^{-sV/2}$. The form of $b(I-T)$ is the sum of $b(1-w^2)$ and the form of $b(I-C_b)$ evaluated on $wf$. The first term tends uniformly to $\eta V$. For each fixed degree the kinetic multipliers have $I_{l+1}/I_1=1-l(l+2)/(2b)+O_l(b^{-2})$ by [the fixed-order asymptotic](https://dlmf.nist.gov/10.40#E1). Thus finite harmonic trial spaces give the min-max upper bounds. In these spaces $wf-f=O(1/b)$ in norm, costing $O(1/b)$ in the kinetic form of that difference since $0\le I-C_b\le I$. The cross term is $O(b^{-1/2})$ by Cauchy–Schwarz in the form. For normalized vectors with uniformly bounded energy the squared tail of $wf$ at total degree at least $D$ is bounded by a constant divided by $b(1-e^{-D\operatorname{arsinh}(3/(2b))})$ by §1. Its limiting upper bound goes to zero with $1/D$. Since $w\to1$ uniformly, any sequence of the lowest two orthonormal eigenvectors has a strongly convergent subsequence as $b\to\infty$. Keeping a finite harmonic cutoff, passing to the limit and then increasing the cutoff gives the form lower bound on every combination of the two limits. Min-max gives convergence of both levels. Therefore $b\log(\lambda_0/\lambda_1)$ tends to their difference. The constants are uniform in the original box size.

The earlier sufficient range was $\eta<1/896$ with lower bound $\log(2)/4$. The first row increases that sufficient range by a factor $12$ at a lower guaranteed rate. The second row increases the range by a factor $8$ and doubles that earlier lower bound. These are comparisons to that argument alone.

**What remains.** On the isotropic trajectory $s=b\to\infty$ the product $sq$ grows like $2b^2$. The comparison loses even its single-history contraction there. Failure of this sufficient test says nothing about the value of the physical gap. An estimate for the original neutral correlations on growing physical boxes at weak coupling is still needed. A fixed-spatial-spacing Hamiltonian bound cannot replace it.

## 5. Why sharpening the single-history comparison alone has a limit

Here is a lower bound for **any** sum of worst-case single-neighbor sensitivities in this weighted Hamming distance. It applies even to an optimal coupling with arbitrarily fine time resolution. Take spatial periods at least five so that the four staples of a link use twelve distinct other links. For any one of those twelve neighbors arrange a pair of exterior histories differing only in that one link at one interior time $t$.

At times other than $t$ make the four unit-quaternion staples sum to zero, for instance in opposite pairs. At $t$ make the other three staples sum to zero by taking the three cube roots of unity on a common circle. The remaining staple can be switched between $+1$ and $-1$ by varying just the selected link. Thus the conditional laws are the free kinetic chain tilted at $t$ by $e^{\pm s x}$. The exterior configurations can be approximated by positive-measure neighborhoods. The spatial action is finite for every exterior.

Take $t$ and $n-t$ to infinity at fixed $b,s$. At any finite set of offsets from $t$ the free chain converges to the stationary reversible chain by the convolution bound in §1. Write $r(b)=I_2(b)/I_1(b)$, extended by zero at $b=0$. At offset $j$, the means of $x$ under the two choices are $\pm r(s)r(b)^{|j|}$ since $x$ is a degree-one eigenfunction. Every coupling has disagreement probability at least half the difference of these means, as $|x|\le1$. Divide the cost by the single exterior disagreement cost $e^{\kappa t}$. Pairing offsets $\pm j$ gives a factor $2\cosh(\kappa j)\ge2$. First sum finitely many offsets, then send their number to infinity. Summing the twelve separate suprema gives the necessary row lower bound
$$
 12 r(s)\frac{1+r(b)}{1-r(b)} .
$$
Positive link-dependent weights cannot fix failure of this criterion. At an output link of largest weight, each output weight divided by its input weight is at least one. For $s=b\to\infty$ this lower bound diverges. When $s=\eta/b$ it tends to $4\eta$ because $r(s)=s/4+O(s^3)$ and $r(b)=1-3/(2b)+O(b^{-2})$.

One can improve the last obstruction using $\operatorname{sign} x$ in place of $x$. In the stationary limit the signed difference of the two tilted densities divided by two, at offset $j$, is
$$
 c_b^{*|j|} * \frac{\sinh(s x)}{\int\cosh(s x)} =
 s\,r(b)^{|j|} x + O(s^3)
$$
uniformly in $j$, by supremum-norm contraction. The half-difference in the sign means is therefore at least $(4/(3\pi))s r(b)^{|j|}-O(s^3)$ by integrating $|x|$ against Haar. Pair offsets as above, using the nonnegative absolute half-difference before dropping the exponential weights. Sum only $|j|\le Mb$ at fixed $M$. The total error is $O_M(bs^3)$, vanishing when $s=\eta/b$. Sending $b$ and then $M$ to infinity yields a limiting row lower bound $64\eta/(3\pi)$. A contraction uniformly separated from one by this method requires **$\eta<3\pi/64$**. This is a limitation of the comparison. It does not predict a phase transition. The calculation points to the specific missing ingredient, namely control of typical or correlated exterior histories in place of twelve independent worst cases.

## Replay

~~~sh
python3 -B scripts/wilson_line_gap.py
lake build UnifiedTheory.Audit.WilsonLineGap
lake env lean scripts/CheckWilsonLineGap.lean
~~~

The script verifies the rational constants and probes both sides of the sufficient tests. Lean checks finite inequalities. The chain couplings, transfer argument and passage to continuous time are analytic proofs for review.
