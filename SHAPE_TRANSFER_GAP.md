# The gap of the confined shape clock

21 December 2026 · [Model](CONSERVED_FLUX_SHAPES.md) · [Integer checks](scripts/shape_transfer_gap.py) · [Record](data/shape_transfer_gap.json) · [Lean lemmas](UnifiedTheory/Audit/ShapeTransferGap.lean)

Two prepared unit windings give the shape a finite correlation length. At $\lambda=1/100$ the slowest change of shape is **angular**. Keeping the accumulated clock angle gives an even slower mode. The rates below hold on the entire hyperbolic plane, for arbitrarily many hops.

| Observables | Largest normalized eigenvalue modulus off the ground state | Certified lower bound on the log gap per hop | Independent quadrature estimate of the log gap |
|---|---:|---:|---:|
| Shape | $[0.79851812,0.79851834]$ | 0.22499727 | 0.22499749 |
| Shape and accumulated clock angle | $[0.91083313,0.91083336]$ | 0.09339531 | 0.09339545 |

At this same strength **eight hops uniquely maximize the clock score** over all even lengths at least four and all competing harmonics. Measuring the loop angle still leaves a confined midpoint for every even length from 14 onward. Sections 4 and 5 prove these claims.

These are gaps of the Euclidean transfer chosen in [the conserved-current model](CONSERVED_FLUX_SHAPES.md#2-how-the-currents-reach-the-shape). Its oscillator trace holds each shape fixed during the readout. A hop is an internal clock step. A conversion to physical time, mobile oscillator dynamics and a continuum gauge vacuum would each require additional arguments. In the zero-winding sector the confinement and the isolated ground state both disappear.

The [joint calculation](JOINT_FLUX_GAP.md) uses these spectral bounds to compare sectors before choosing any winding. It includes the absolute energy of the shape minimum.

## 1. Which spectrum controls a long clock?

On the unit disk use $t=|z|^2$, $x=t/(1-t)=\sinh^2(r/2)$ and $d\mu=dx\,d\theta/(2\pi)$. Let

$$
A_m(z,w)=e^{-\lambda(x_z+x_w)}h(z,w)^3 U(z,w)^m,\quad
h=\frac{\sqrt{(1-|z|^2)(1-|w|^2)}}{|1-z\bar w|},\quad
U=\frac{|1-z\bar w|}{1-z\bar w}.
$$

Here $m$ labels a harmonic of the **accumulated angle**. The separate label $n$ is the Fourier frequency of the **location** $z$ about the center. If a hop adds $\arg U(z,w)$ to a circle coordinate, its transfer decomposes in that coordinate as $\bigoplus_{m\in\mathbb Z} A_m$. Reversal conjugates the phase. Each block is self-adjoint on $L^2(d\mu)$, and Hilbert–Schmidt for $\lambda>0$ by $h\le1$ and $\int e^{-2\lambda x}d\mu=1/(2\lambda)$.

The strictly positive kernel $A_0$ has a simple maximal eigenvalue $L$ and a positive normalized eigenfunction $f$, radial by rotation symmetry. Indeed taking absolute values in the extremal Rayleigh quotient forces constant phase, precluding both a second orthogonal maximizer and an opposite extremal eigenvalue. The power series in §2 makes $A_0$ positive semidefinite. It is also injective. Zero quadratic form forces orthogonality to every $e^{-\lambda x}(1-t)^{3/2}z^i\bar z^j$. After removing the common factor, polynomials are dense for the resulting finite weighted measure on the closed disk. Thus $-\log(A_0/L)$ defines a self-adjoint generator by spectral calculus, with energy measured per hop.

For $m\ne0$, $\|A_m\|<L$. Equality in the absolute-value bound would force $U(z,w)^m$ to be a ratio of endpoint phases times a constant sign almost everywhere. The product around any triangle would then be constant almost everywhere, hence everywhere by continuity and full support. Triangles with a vertex at the origin have products $U(z,w)^m$ that vary. For $|m|\ge2$ we use the [free return estimate and column argument](CONSERVED_FLUX_SHAPES.md#an-all-harmonic-estimate)

$$
\|A_m\|\le \|T_m\|\le 2/(|m|+1).
$$

The bound vanishes at large order, so the strict gaps persist on the direct sum for every $\lambda>0$. The quantitative lift and score below depend on that free estimate. The shape-only gap calculation is independent of it.

For either transfer $A$, $P F=(Lf)^{-1}A(fF)$ is a reversible Markov transition with stationary measure $f^2d\mu$ and a uniform circle factor when included. With $q$ the corresponding ratio in the table,

$$
|\operatorname{Cov}(F_0,G_k)|\le q^k\sqrt{\operatorname{Var}(F)\operatorname{Var}(G)}.
$$

This follows by centering and applying the spectral theorem on the orthogonal complement. In stationarity the observables $\operatorname{Re}z$ and the cosine of the accumulated angle attain their respective exponential rates. Each has nonzero overlap with the strictly positive radial eigenfunction in its leading angular block. Fixed endpoints define a bridge, whose interior tends to this stationary law away from the endpoints for shape observables by projection onto $f$. The lifted result uses absolute spectral values and does not assume positivity of every magnetic block.

### Why one winding cannot do this

The free $A_0$ has no isolated ground state. It is bounded by the row integral $\int_0^\infty (1+x)^{-3/2}dx=2$. Compactly supported unit tests approximate its norm by their Rayleigh quotients. Translate two copies arbitrarily far apart by hyperbolic isometries. They remain near-optimal, become orthogonal, and their cross term tends to zero by decay of $h^3$. Thus the second variational level equals the first. The same construction works with any finite number of translates. A top eigenfunction would have to be unique up to phase by strict kernel positivity, hence its modulus invariant under all translations, impossible in $L^2$ of infinite area.

One nonzero winding gives an upper-half-plane weight $e^{-c/v}$, $c>0$, after an isometry if necessary. Dilating both coordinates by the same large factor is an isometry and makes the weight tend uniformly to one on each of the two compact supports. Contraction gives the matching upper bound. The top cannot be attained since multiplication by the half weight strictly decreases each nonzero vector's norm. For two confined windings as $\lambda\downarrow0$, first fix the two separated tests and then send $\lambda$ to zero. The same min–max argument proves both leading scalar eigenvalues approach the free norm, so the log gap closes. There is no uniform gap down to zero coupling.

## 2. Reducing all angular frequencies to three leading eigenvalues

Write $E(t)=e^{-2\lambda t/(1-t)}$ and $d(t)=\sqrt{E(t)}(1-t)^{3/2}$. Let $p=|z||w|$ and $\theta=\arg z-\arg w$. After dividing out $d(t_z)d(t_w)$ the kernel is

$$
(1-pe^{i\theta})^{-(3+m)/2}(1-pe^{-i\theta})^{-(3-m)/2}.
$$

For $m=0,1$ each angular coefficient is a positive sum of rank-one kernels. With $n\ge0$, $c_j=(3/2)_j/j!$, $g_j(t)=d(t)t^{j+n/2}$,

$$
A_{m,n}=\sum_{j\ge0} b_j |g_j\rangle\langle g_j|,\qquad
b_j=\begin{cases}
c_j c_{j+n}&m=0,\\
j+n+1&m=1.
\end{cases}
$$

The scalar negative frequencies are identical. For $m=1$ and frequency $-n$ the coefficients are $j+1$, bounded by the displayed ones. Conjugation treats $m=-1$. For $m=2,n=0$ the same expansion holds with $b_j=(5/2)_j(1/2)_j/(j!)^2\le c_j^2$ by comparing factors.

**Scalar angular modes.** At fixed radii the scalar kernel decreases with $|\theta|$ on $[-\pi,\pi]$. Integrate the indicators of its superlevel sets. Each set is a centered arc $[-s,s]$ with coefficient $\sin(ns)/(\pi n)$ for $n\ne0$. Since $|\sin(ns)|\le |n|\sin s$, every nonzero coefficient is bounded in absolute value by the first one. Taking absolute values in the radial integral bounds all nonradial norms by $\|A_{0,1}\|$. Only the second radial eigenvalue could exceed it.

**Certified intervals.** Section 3 gives the following enclosures.

| $(m,n)$ | Largest eigenvalue | Upper bound on trace | Independent quadrature |
|---|---:|---:|---:|
| $(0,0)$ | $[0.86927346,0.86927356]$ | 1.41938797 | 0.869273464 |
| $(0,1)$ | $[0.69413069,0.69413080]$ | 1.06183956 | 0.694130699 |
| $(1,0)$ | $[0.79176316,0.79176326]$ | 1.25943166 | 0.791763167 |

The second scalar radial eigenvalue is at most $1.41938797-0.86927346=0.55011451$ by positivity. Quadrature gives 0.36107732. Thus the first nonzero angular frequency attains the second scalar level. For $m=1$, §3 bounds the squared norms at every nonzero angular frequency by 0.57311035, below $0.79176316^2$. All $|m|\ge2$ have norm at most $2/3$. This identifies the second level on the lift. Divide by $L$ and use $-\log q\ge 2(y+y^3/3+y^5/5)$ with $y=(1-q)/(1+q)$ for the reported log bounds.

## 3. How the bounds are checked

Set $a=2\lambda=1/50$. Angular integration leaves radial measure $dt/(1-t)^2$. The inner products $\langle g_i,g_j\rangle=I_{i+j+n}$ use only

$$
I_k=\int_0^1 E(t)(1-t)t^k\,dt,\qquad
J_k=\int_0^1 E(t)t^k\,dt,\qquad
B_k=\int_0^1 \frac{E(t)t^k}{1-t}\,dt.
$$

Integrate the derivative of $t^k(1-t)^3 E(t)$. For $k>0$ this gives $k I_{k-1}-(2k+3+a)I_k+(k+3)I_{k+1}=0$. At $k=0$ the endpoint contributes $-1$. Put $q_k=I_{k+1}/I_k$. Then

$$
q_{k-1}=\frac{k}{2k+3+a-(k+3)q_k},\qquad I_0=\frac{1}{3+a-3q_0}.
$$

Both expressions increase with their argument on $[0,1]$. Start with $0\le q_{32768}\le1$, run backwards, then multiply forwards to enclose all needed moments. The same integration with powers two and one of $1-t$ gives

$$
aJ_k=kI_{k-1}-(k+2)I_k,\qquad aB_k=kI_{k-1}-J_k\qquad(k>0).
$$

The script rounds each endpoint outward in units of $10^{-36}$ using integer division. Reported bounds are rounded outward again to $10^{-8}$.

**Finite positive matrices.** Retain $0\le j<N=2048$ in the kernel. The nonzero eigenvalues of this truncation equal those of the Gram matrix of $\sqrt{b_j}g_j$, diagonally similar to $H_{ij}=I_{i+j+n}b_j$. Given a positive vector $v$, $\min_i (Hv)_i/v_i$ and $\max_i(Hv)_i/v_i$ enclose the leading eigenvalue by pairing with a positive left eigenvector. Floating point proposes $v$ by iteration. The verifier converts it to positive integers and checks every row using endpoint bounds with integer arithmetic. The proof needs no estimate on the accuracy of the proposal.

From $c_{j+1}/c_j=(2j+3)/(2j+2)$, induction gives $c_j^2\le2j+1$. The three blocks in the table and the $m=2$ radial block all have $b_j\le2j+3$. The omitted positive trace bounds the norm error by

$$
\sum_{j\ge N}(2j+3)I_{2j}\le(2N+3)J_{2N}+2B_{2N}\le10^{-7}.
$$

Indeed after summing the geometric series the integrand apart from $E t^{2N}$ is $(1-t)[(2N+3)/(1-t^2)+2t^2/(1-t^2)^2]$. This proves the upper bounds. The lower bounds follow directly from positive truncation.

**All nonradial blocks at unit holonomy.** For $n\ge1$, expand the squared Hilbert–Schmidt norm of $A_{1,n}$, grouping $i+j=s-n=k$. The coefficient of $I_s^2$ is

$$
\sum_{i=0}^k(i+n+1)(k-i+n+1)
=\frac{(k+1)[k(k-1)+6(n+1)(s+1)]}{6}\le(s+1)^3.
$$

Since $I_s\le 1/[(s+1)(s+2)]$, the sum for $s\ge K$ is bounded by $\sum_{s\ge K}(s+1)I_s=(K+1)J_K+B_K$. At $K=128$ this gives 0.15650991 for every $n\ge128$. For $1\le n<128$ the verifier sums through $s=511$ and uses the same tail at $K=512$, giving at most 0.57311035 in total. The negative frequencies satisfy the same bounds.

## 4. Certifying the eight-hop maximum

At the origin define $P_m(M)=A_m^M(0,0)$, $b_m(M)=P_m(M)/P_0(M)$, and the score $b_1-\sup_{m\ge2}b_m$. Here $b_m(M)$ is a clock moment, distinct from the expansion coefficients of §2. Every even return is nonnegative by reversal.

For $m=0,1,2$ the origin couples only to $n=0$. Both endpoint vectors are $g_0$ and $\|g_0\|^2=I_0\le1/2$. Use $N=1024$, start $v_i=I_i$, perform $M-2$ multiplications by the radial $H$ and read $v_0$. Omitted terms are nonnegative. For the upper error, telescope the powers. Each operator and truncation has norm at most $L<1$ by scalar domination, so add at most $(M-2)[(2N+3)J_{2N}+2B_{2N}]/2$.

| Hops | Interval for $b_1-b_2$ |
|---:|---:|
| 4 | $[0.23838874,0.23852277]$ |
| 6 | $[0.39533661,0.39573497]$ |
| 8 | $[0.43826890,0.43908063]$ |
| 10 | $[0.42151679,0.42294132]$ |
| 12 | $[0.37966221,0.38197856]$ |

These are score upper bounds at every displayed length. At eight hops $P_2(8)\ge0.02872836$, while $P_m(8)\le(1/2)(1/2)^6=1/128$ for $m\ge3$. Thus the eight-hop interval also bounds the score below.

Cauchy–Schwarz makes successive even ratios of $P_0$ nondecreasing. For even $M\ge12$,

$$
\frac{P_0(M+2)}{P_0(M)}\ge\frac{P_0(12)}{P_0(10)}\ge0.75500322,
\qquad P_1(M+2)\le\|A_1\|^2P_1(M)\le0.62688906 P_1(M).
$$

Therefore every later score is at most $b_1(12)\le0.43471365$, strictly below the eight-hop lower bound. This comparison concerns expected separation per accepted loop. It does not include the cost of preparing windings or sampling loops.

## 5. Conditioning on the measured loop angle

The earlier [midpoint tail argument](CONSERVED_FLUX_SHAPES.md#4-confinement-and-the-clock-test) applies before measuring the loop angle. At $\lambda=1/100$ a uniform bound survives that measurement. For every even $M\ge14$ and every angle $\theta$, the conditional midpoint law satisfies

$$
\Pr(r>R\mid\theta)\le26\exp[-\lambda(\cosh R-1)/2].
$$

At 64 hops its total variation distance to the unconditional law is below 0.0072, uniformly in the measured angle.

To prove this, put $d=(M-12)/2$. Section 4 gives $P_0(12)\ge0.085$ and $b_1(M)\le0.435(0.831)^d$. For $m\ge2$ use $P_m(M)\le\tfrac12(2/(m+1))^{M-2}$ and $P_0(M)\ge0.085(0.755)^d$. A first term plus an integral bounds $\sum_{m\ge2}(2/(m+1))^p$ by $(2/3)^p[1+3/(p-1)]$. Therefore

$$
S_M=\sum_{m\ge1}b_m(M)\le0.435(0.831)^d+
\frac{(2/3)^{10}(4/3)}{0.17}(0.589)^d <0.442.
$$

Here $(2/3)^2/0.755<0.589$. Applying the same estimate to square roots at $d=1$ gives

$$
\sum_{m\ge1}\sqrt{b_m(M)}
\le\sqrt{0.435(0.831)}
+\frac{(2/3)^6(8/5)}{\sqrt{0.17(0.755)}}<0.602+0.393<1 .
$$

Split the bridge into two halves. Its joint Fourier coefficients in the angle are $p_m(z)=|A_m^{M/2}(0,z)|^2/P_0(M)$ with respect to $d\mu(z)$. These integrate to $b_m(M)$ and $0\le p_m\le p_0$ by absolute values. Thus the joint density at $\theta$ is $p_0+2\sum_{m\ge1}p_m\cos(m\theta)$ relative to uniform angle measure, with convergence in $L^1(d\mu)$ uniform in $\theta$. The marginal density lies within $2S_M$ of one, giving a continuous choice of conditional law at every angle and total variation distance at most $2S_M/(1-2S_M)$ from $p_0$. This gives the quoted 64-hop bound.

For a tail event of unconditional probability $T$, its integral against $p_m$ is at most $\min(T,b_m)\le\sqrt{T b_m}$. Hence its conditional probability is at most $3\sqrt T/(1-2S_M)<26\sqrt T$ when $T>0$. Inserting $T\le e^{-\lambda(\cosh R-1)}$ gives the result.

## Reproduction and scope of verification

~~~sh
python3 -B scripts/shape_transfer_gap.py
lake build UnifiedTheory.Audit.ShapeTransferGap
lake env lean scripts/CheckShapeTransferGap.lean
~~~

The Python program requires NumPy and SciPy. Pass `--write` to regenerate the [JSON record](data/shape_transfer_gap.json). The independent check uses two Gauss–Legendre grids in $-\log(1-t)$ and angular integrals evaluated by the hypergeometric function. The `certificate` fields for bounds use the reported common denominator. Grid estimates under `quadrature` play no role in those bounds.

The [Lean file](UnifiedTheory/Audit/ShapeTransferGap.lean) checks the arc inequality, monotonicity of the reverse ratio, the coefficient induction step, the finite positive-vector test, and the growth comparison. The passage from kernels to moment sums, the spectral arguments, the free high-harmonic bound and the integer run are outside that formalization.
