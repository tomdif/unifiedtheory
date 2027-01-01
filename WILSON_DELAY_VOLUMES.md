# What normalized overlaps determine about the Wilson spectrum

30 December 2026 (New York) · Finite theorem and conditional continuum test · [Geometry from local overlaps](LOCAL_QUANTUM_GEOMETRY.md) · [Earlier finite detector](WILSON_SLICE_DETECTOR.md) · [Local moment inputs](WILSON_LOCAL_EVENT_SPECTRUM.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

A normalized Gram matrix records the angles between vectors. Its determinant is the squared volume they span after normalization. We use this observation twice. In the first application the vectors are complete boundary fields propagated halfway through a slab. In the second they are time translates of observations in a single small box. The order of limits and the spectral conclusions differ.

For local gauge-invariant measurements see the [single-walk reduction](WILSON_SINGLE_WALK_SPECTRUM.md) and its [finite list at each resolution](WILSON_FINITE_WALK_WINDOW.md).

## 1. Full positive transfer spectrum at a fixed cutoff

Take the ordinary $SU(2)$ Wilson transfer on one fixed finite periodic spatial box at fixed positive coefficient. Use the [positive, gauge-projected transfer](WILSON_SLICE_DETECTOR.md#2-transfer-identity) with Perron eigenvalue normalized to one. Only the following properties are required. The spatial configuration space is compact with a full-support probability reference. The transfer $Q$ is self-adjoint and positive semidefinite, and has a continuous strictly positive kernel. List its strictly positive eigenvalues **with multiplicity** as $1=\lambda_0>\lambda_1\ge\lambda_2\ge\cdots$, and write $E_i=-\log\lambda_i$ in one-tick units. Strict kernel positivity gives a simple leading eigenvalue with a continuous everywhere positive eigenfunction. Gauge-null states are omitted.

For integer $n\ge2$ define
$$
 B_n(x,y)=\frac{Q^n(x,y)}{\sqrt{Q^n(x,x)Q^n(y,y)}},
 \qquad D_r(n)=\sup_{x_1,\ldots,x_r}\det[B_n(x_i,x_j)]_{i,j=1}^r .
$$
For each fixed $r$ within the positive rank,
$$
 \boxed{\displaystyle
 -\lim_{n\to\infty}\frac1n\log D_r(n)=
       S_r=\sum_{i=0}^{r-1} E_i,\qquad E_{r-1}=S_r-S_{r-1}.}         \tag{1}
$$
Here $S_0=0$. Above the positive rank $D_r(n)=0$. This is an inverse statement about normalized data. Any unknown positive endpoint multipliers cancel.

**Proof.** Write $f_x=Q(x,\cdot)$. Then $Q^n(x,y)=\langle f_x,Q^{n-2} f_y\rangle$. The $f_x$ have uniformly bounded norms. If $e_0$ is the normalized Perron function, $Q^n(x,x)\ge e_0(x)^2$ and $Q^n(x,x)\le\|f_x\|^2$. Thus the normalization affects determinants only by bounded factors depending on the box and $r$.

The unnormalized matrix is the Gram matrix of $Q^{(n-2)/2} f_{x_i}$. The norm of the $r$th exterior power of this operator is $\prod_{i<r}\lambda_i^{(n-2)/2}$ by diagonalization. The squared volume is therefore at most $C_r\prod_{i<r}\lambda_i^{n-2}$. For the lower bound take continuous orthonormal eigenfunctions $e_0,\ldots,e_{r-1}$. Some $r$ points have invertible evaluation matrix, since otherwise the evaluation vectors would fail to span and a nonzero linear combination would vanish everywhere. Projection onto those eigenfunctions gives squared volume
$$
       |\det[e_j(x_i)]_{1\le i\le r,\,0\le j<r}|^2
                               \prod_{j<r}\lambda_j^n .
$$
Projection cannot increase squared volume. This proves (1). The points for the lower bound can be kept fixed for all $n$. In particular a dense list of field configurations suffices.

**Probabilistic reading.** On a periodic time circle of length $2n$ with that same spatial box and coupling, the joint density $p$ of the opposite cuts is $Q^n(x,y)^2/\operatorname{Tr} Q^{2n}$. Hence
$$
          B_n(x,y)=\left(\frac{p(x,y)^2}{p(x,x)p(y,y)}\right)^{1/4}.
$$
This ratio is also the small-cell limit using probabilities of paired cells at $x,y$ and the corresponding matched pairs. The volume factors cancel. Accurate measurement of tiny cell probabilities can nevertheless be extremely costly.

The calculation is valid for every fixed cutoff. Constants in the determinant bounds can deteriorate under refinement and growing spatial volumes. Increasing the time period on a fixed spatial box does not give the four-cube continuum estimate below.

## 2. A test on ordinary four-cubes with missing delays

Use the reconstruction and projection hypotheses for [one event covering an energy interval](WILSON_THRESHOLD_DENSITY.md#1-lower-bound-from-a-single-event-family), with the same ordered extraction of ordinary isotropic $SU(2)$ four-cubes. Take unit physical delays and a fixed open box compactly inside positive time. Let $p_j(A)=\Pr(\Theta A,\tau_j A)$ for one event on that box, using the same event at every delay in a given matrix. For each $n$ choose distinct integer offsets
$$
           0\le k_1<\cdots<k_r\le K_n,\quad
                            r=r_n\ge2,\qquad K_n=o(n).
$$
Only probabilities at $n+k_i+k_j$ are used. In particular $r$ can grow, and neither a bound on the number of missing delays outside this window nor a complete grid within it is required. Form
$$
   M_{ij}=1+p_{n+k_i+k_j}(A),\qquad
   G_{ij}=M_{ij}/\sqrt{M_{ii}M_{jj}}.                               \tag{2}
$$
The added one is a known common constant component. The matrix is positive semidefinite by the positive reflected measure at every sufficiently large cutoff for the fixed list. Its entries are well conditioned for normalization since $1\le M_{ii}\le2$.

One may take as the statistic $T_n$ **either**
$$
             \lambda_{\min}(G)\qquad\text{or}\qquad
                         (\det G)^{1/(r-1)} .
$$
For any $m>0$ the following is sufficient for a selected mass gap at least $m$,
$$
 \boxed{\displaystyle
 \liminf_{P\to\infty}\liminf_{D\to\infty}
          \sup_A T_n(A)\le e^{-mn+o(n)}
      \quad\text{along an unbounded sequence of }n.}               \tag{3}
$$
$D$ is fine ticks per unit and $P$ the physical period. At each $n$ the entire list is fixed before these limits. One can even take the minimum over all eligible offset sets of size at least two **inside** the supremum, choosing offsets differently for different events, periods and cutoffs. The window $K_n$ is fixed in advance. Estimate (3) remains open.

## 3. Why an arbitrary sublinear window works

Suppose the selected spectrum meets $(0,m)$. Choose a physical energy $m_0$ strictly above such a spectral point and strictly below $m$. By the one-event input there is a single event family whose limiting reflected measures in $x=e^{-E}$ dominate $c\,dx$ on some $[a,b]\subset(e^{-m},1)$ about $e^{-m_0}$. Shrink the interval to be compact there. The constant can be very small but is independent of the degree and delay. For any fixed $n$ and window, every ordered subsequential moment limit on that family therefore satisfies
$$
 w^* M w\ge c a^n\int_a^b\left|\sum_{i=1}^r w_i x^{k_i}\right|^2dx .
                                                                    \tag{4}
$$
Use the thermal representation with positive measures on $x>0$, including the possible signed energy differences at finite cutoff. To deduce (4) it suffices to test a continuous cutoff inside the covered interval and equal to one on $[a,b]$. No finite-mesh density lower bound is assumed. For fixed $n$ the unit sphere of coefficient vectors is compact, the matrix entries bounded, and there are only finitely many offset sets. Thus the estimate in limits also holds for minimizing choices by taking subsequences.

Here is an elementary conditioning bound for polynomials of degree at most $K=K_n$. Put $\delta=(b-a)/(2(K+1))$. In the even-numbered subintervals of width $\delta$ starting at index zero, choose $y_0,\ldots,y_K$ with $|p(y_i)|\le\|p\|_{L^2[a,b]}/\sqrt\delta$. Then $|y_i-y_j|\ge\delta |i-j|$. The numerator of each Lagrange basis polynomial has coefficient sum in absolute value at most $2^K$ since $0\le y_i\le1$. The denominator has magnitude at least $\delta^K i!(K-i)!$. Summing gives
$$
   \|\operatorname{coeff}(p)\|_2\le
       \frac{4^K}{\sqrt\delta\,\delta^K K!}\|p\|_{L^2[a,b]}
                  \le e^{C_{a,b}(K+1)}\|p\|_{L^2[a,b]} .           \tag{5}
$$
For the last inequality use $K!\ge (K/e)^K$ for $K\ge1$. Zero coefficients at missing powers create no additional cost.

In (4) the coefficient norm is exactly $\|w\|_2$. Diagonal normalization loses at most a factor two in the eigenvalue bound. Consequently the ordered lower limit of the least eigenvalue is at least $c' a^n e^{-C_{a,b}(K_n+1)}$. The largest eigenvalue of $G$ is at least one because the diagonal is one. Therefore $(\det G)^{1/(r-1)}$ is at least the least eigenvalue as well. Since $-\log a<m$ and $K_n=o(n)$, either lower bound contradicts (3). This proves the implication.

## 4. One limiting record and a sharp rate

Instead of the supremum in (3), one may use the [single averaged record of bounded events](WILSON_LOCAL_EVENT_SPECTRUM.md#3-an-average-of-ordinary-local-event-probabilities) under its hypotheses. Use one common limiting sequence for its full list of moments. Let $g$ be the positive spectral edge of the strict unselected OS word space and $R=e^{-g}$, with $R=0$ for no positive spectrum. The moment measure dominates $c_I\,dx$ on each compact interval $I\subset(0,R)$. With $G$ constructed from those moments as in (2), (4)–(5) imply
$$
             \limsup_n -\frac1n\log T_n\le g .                     \tag{6}
$$
Thus exponential upper bounds on this statistic also suffice along any unbounded subsequence. Extra components in the measured spectrum can reduce the rate.

For the [pure continuum mixture of words](WILSON_LOCAL_EVENT_SPECTRUM.md#2-a-pure-continuum-moment-sequence-from-ordered-smearings) use unit spacing. The moment measure is supported on $[0,R]\cup\{1\}$. In this case the limit in (6) equals $g$ for **both** statistics, even when the offsets and size change with $n$. Indeed the atom at one, including the added constant, produces a rank-one term. The remaining normalized matrix has norm at most $C r R^n$ by its trace. All eigenvalues from the second down are bounded by this number. The largest is at most $r$, and $r\le K_n+1$ is sublinear. This proves the reverse estimate. For $R=0$ the matrices eventually have rank one and the rate is infinite.

For the least eigenvalue there is an additional tolerance. If, besides the band, there are at most $j$ extra isolated frequencies above $R$ and below one in the $x$ variable, then $r\ge j+2$ suffices for the same equality by the rank bound. If there are finitely many extra points above every $R+\epsilon$ and $r_n\to\infty$, use that bound at $R+\epsilon$ then send $\epsilon\downarrow0$. This recovers a band edge even when isolated contributions occur closer to the stationary mode. In a general nonrelativistic model the isolated contributions can be genuine lower excitations. The selected relativistic conclusion uses the separate local spectral input in §3.

## 5. Checks and limitations

The [finite replay](scripts/wilson_local_probe.py) includes a transfer on two binary coordinates with eigenvalues $1,a,a,a^2$, $a=3/5$. Put $z=(1-a^n)/(1+a^n)$. The maxima $D_2,D_3,D_4$ are $1-z^4,(1-z^2)^2,(1-z^2)^4$. Their log rates in units $-\log a$ are $1,2,4$, whose increments recover $1,1,2$ with the repeated level. There are 15 exact checks of these formulas and 24 exact squared-minor checks on positive atomic measures.

For a separate measure take uniform probability on $[0,1/2]$ plus one unit atom at $3/4$, and use (2) with offsets $0,2$ or $0,2,5$. To avoid cancellation the [record](data/wilson_local_probe.json) uses the exact rational reciprocal of the sum of reciprocal eigenvalues, between $\lambda_{\min}/r$ and $\lambda_{\min}$. At delay 1,024 its negative log divided by the delay is $0.28997$ for two probes and $0.70352$ for three. The limiting rates are $\log(4/3)$ and $\log 2$ respectively.

These are ill-conditioned measurements at long delays. Entrywise error $\epsilon$ in a normalized matrix can shift its least eigenvalue by $r\epsilon$. Neither small numerical values nor a finite-lattice gap show (3). The fixed-lattice spectral theorem and the ordered physical criterion are separate deductions.
