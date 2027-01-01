# Four large rectangles recover a microscopic Wilson plaquette

[Three-rectangle bound](WILSON_STRAIGHT_SEGMENTS.md) · [Single-rectangle span](WILSON_RECTANGLE_SPAN.md) · [Conditional products](WILSON_GRAPH_EXCLUSION.md#2-the-actual-conditional-products) · [Checks](scripts/wilson_rectangle_algebra.py) · [Record](data/wilson_rectangle_algebra.json)

In the stationary, homogeneous $SU(2)$ Wilson law a product of **four ordinary half traces** of macroscopic spatial rectangles retains a microscopic plaquette after one transfer step. Averaging a corrected degree-four polynomial over anchor positions also recovers the centered plaquette in relative $L^2$ on the original cut. These are different statements from the exact product of four **based matrices** and the almost-sure rational reconstruction from scalar traces below.

Use the probability conventions of the [rectangle estimate](WILSON_RECTANGLE_SPAN.md), with coupling $b\ge1$, cut law $\pi$ and physical Perron transition $P$. Work in one coordinate plane of the spatial torus, with corresponding periods $n_x,n_y$ and largest allowed sides $D_j=\lfloor(n_j-1)/2\rfloor$. Other periods are at least three. Fix $L\ge2$ and take
$$
                L\le t\le D_x-1,\qquad L\le s\le D_y-1.
$$
Coordinates are lifted integers, reduced periodically on the lattice. All four rectangles below have sides between $L$ and the corresponding $D_j$. At fixed physical volume one can take $L=\lceil\ell/a\rceil$ for fixed $\ell>0$ strictly below both physical half-periods.

## 1. Four common-base matrices

Use the elementary square with corners $(0,0),(1,0),(0,1),(1,1)$. Label the two positive horizontal links $u,z$ in order of increasing height, and the two positive vertical links $v,w$ in order of increasing abscissa. Put
$$
               W=\operatorname{Re}(u w z^{-1}v^{-1}).
$$
The real part is the fundamental half trace. From $(-t,-s)$ let $A_i$ go right then up to $(i,0)$ and $B_j$ go up then right to $(0,j)$ for $i,j=0,1$. Use path order for quaternion products. The four rectangle holonomies to opposite corner $(i,j)$, based at the common anchor, are
$$
 H_{00}=A_0B_0^{-1},\quad H_{10}=A_1 u^{-1}B_0^{-1},\quad
 H_{01}=A_0vB_1^{-1},\quad H_{11}=A_1w z^{-1}B_1^{-1}.
$$
Consequently
$$
 H_{00}H_{10}^{-1}H_{11}H_{01}^{-1}=A_0 u w z^{-1}v^{-1} A_0^{-1}.   \tag{1}
$$
Taking the real part is a gauge-invariant joint reading. This uses the relative orientations in a common frame. It does not express $W$ as a scalar polynomial of those four traces.

## 2. One product of scalar traces after a single step

Write $T_{ij}=\operatorname{Re}H_{ij}$ and define
$$
                   R_{ts}=64 T_{00}T_{10}T_{01}T_{11}.
$$
For absolute constants $C,c>0$,
$$
          \boxed{\ \|P(R_{ts}-W)\|_\infty
                       \le C(e^{-cs/b}+e^{-ct/b}) .\ }           \tag{2}
$$
The same estimate holds after subtracting both stationary means, with a factor two. Thus for any integer $k\ge1$ it holds after $P^k$ as well. For the projection to physical energies $\le E_*$ the corresponding $L^2$ error is at most $e^{a E_*}$ times the right side, by the spectral theorem.

For the calculation, temporarily integrate $A_0,A_1$ as independent Haar quaternions with the other variables fixed. Call this integration $E_A$, and define $E_B$ analogously. Put
$$
 \begin{array}{ll}
  d_0=(B_0 v z)\cdot (B_1 z),& d_1=(B_0 u w)\cdot(B_1 z),\\
  e_0=(A_0 u w)\cdot (A_1 w),& e_1=(A_0 v z)\cdot(A_1 w).
 \end{array}
$$
These are real four-dimensional dot products, equal to half traces of the quotient. Uniform $Q$ on $S^3$ has $\mathbb E[(Q\cdot p)(Q\cdot q)]=p\cdot q/4$. Applying it to each row, or each column, gives
$$
            E_A R_{ts}=4d_0d_1,\qquad E_B R_{ts}=4e_0 e_1,
            \qquad E_B E_A R_{ts}=W.                              \tag{3}
$$
The $d_i$ only depend on $t$ and the links, since the shared left prefix of $B_0,B_1$ cancels. Similarly $e_j$ only depend on $s$ and the links.

**How Haar integration is used.** Condition on the two neighboring cuts and all other slab links except selected private links. On a pair of neighboring vertical lines $x=0,1$ in the two $A$ paths, choose alternating links in the same interval of $r$ vertical ticks, using opposite parities in the two columns. No two selected links belong to a common face. Each column has at least $\lfloor r/2\rfloor$ selected links. No selected link enters $B_0,B_1$ or the target if the interval is inside $[-s,0]$ with its final vertex at most zero. By the [single-link product bound](WILSON_GRAPH_EXCLUSION.md#2-the-actual-conditional-products), the conditional law of $A_0,A_1$ is independent between the two paths and has total variation distance at most $C e^{-cr/b}$ from the product Haar pair. Indeed each degree-$k$ Fourier matrix has norm at most $\exp[-k\lfloor r/2\rfloor/(4b+1)]$. For large $r/b$ sum the dimensions squared as there, and for bounded $r/b$ use total variation at most one. The same statement holds in the horizontal direction for the $B$ paths. All intervening multipliers are fixed at this conditioning.

First apply this with $r=s$ to $R_{ts}-4d_0d_1$, then separately with $r=t$ to $4d_0d_1-W$. Both differences have zero corresponding Haar average. All quantities are bounded absolutely. Conditioning down to the preceding cut gives (2). The two steps use separate conditional expectations. No independence of all the crossing paths under the original law is required.

**Two-sided insertion.** The same conditional argument keeps both neighboring cuts. With $M_G$ multiplication by a reading $G$ and $\Pi$ the physical projection through $E_*$,
$$
  \|P M_{R_{ts}-W} P\|\le C(e^{-cs/b}+e^{-ct/b}),\qquad
  \|\Pi M_{R_{ts}-W}\Pi\|\le C e^{2aE_*}(e^{-cs/b}+e^{-ct/b}).
$$
Indeed on a stationary three-cut slab pair the middle-cut difference with arbitrary endpoint states. After conditioning, the remaining expectation of their absolute product is bounded by their two norms by Cauchy–Schwarz. The second assertion uses the inverse of $P$ on the band. The same proof works for the corrected product in §3, by averaging its one-coordinate residual in the second step. Thus the comparison applies to matrix elements in arbitrary low-energy states.

**A one-tick obstruction.** Write $\phi=W-\mathbb E_\pi W$ and $\rho=R_{ts}-\mathbb E_\pi R_{ts}$. The companion [neutral plaquette estimate, §3 onward and appendix](external/yang_mills/NeutralPlaquetteResponseInTheGaussianWilsonChannel.txt) gives, at sufficiently large coupling, uniformly in the stated spatial periods,
$$
  \mathbb E_\pi(1-W)^2\le C b^{-2},\qquad
  \langle\phi,P(I-P)\phi\rangle_\pi\ge c b^{-2}.
$$
It uses the actual stationary cuts, with the periodic-time limit taken first. In particular $\|\phi\|_2\asymp b^{-1}$ and $\|P\phi\|_2\ge c'/b$ by positivity and Cauchy–Schwarz. If $L/(b\log b)\to\infty$, (2) implies $\|P\rho\|_2\ge c''/b$. Since $\|\rho\|_2\le64$, the squared one-tick norm fraction is at least a constant times $b^{-2}$. This rules out extending the superpolynomial one-tick estimate to all degree-four products on the physical sequence. A one-tick lower bound allows energies of order $1/a$. It supplies no fixed-physical-energy lower bound.

## 3. Recovery on the original cut by degree-four polynomials

The raw product has fluctuations even at a flat target. Use the corrected polynomial
$$
 R^*_{ts}=R_{ts}
   -24\sum_{i=0}^1(T_{i0}^2T_{i1}^2-1/16)
   -24\sum_{j=0}^1(T_{0j}^2T_{1j}^2-1/16).
$$
Average it over any $N_x$ distinct allowed horizontal and $N_y$ distinct allowed vertical offsets in a Cartesian product, calling the result $\widehat W$. Put $p_x=b/N_x$, $p_y=b/N_y$. Then
$$
 \boxed{\displaystyle
 \|\widehat W-W\|_{L^2(\pi)}^2
   \le C\left[p_xp_y+(p_x+p_y)\mathbb E_\pi(1-W)^2\right].}       \tag{4}
$$
The coefficient absolute sum is bounded independently of the number of offsets. Centering both readings only decreases the error. Using the companion estimate in §2 gives
$$
 \frac{\|(\widehat W-\mathbb E_\pi\widehat W)-\phi\|_2^2}{\|\phi\|_2^2}
                  \le C(b^2p_xp_y+p_x+p_y).
$$
In particular on the physical sequence with $b$ of order $\log(1/a)$ and $N_x,N_y$ of order $1/a$, the right side is $O(ab+a^2 b^4)$. This holds uniformly for the target location. The same four-trace formula with the target square replaced by a rectangle of sides $r_x,r_y$ uses sides $t,t+r_x$ and $s,s+r_y$ and gives (2) and (4) whenever these are allowed. The plaquette moment and relative conclusions above concern $r_x=r_y=1$.

**Proof of (4).** For unit vectors $p,q$, rotational invariance of $Q$ gives
$$
 \mathbb E[(Q\cdot p)^2(Q\cdot q)^2]=[1+2(p\cdot q)^2]/24 .
$$
Indeed the invariant fourth-moment tensor is the sum of the three pairings times the same coefficient, determined by $\mathbb E|Q|^4=1$. Hence
$$
 \begin{aligned}
 E_A R^*_{ts}-W&=D_t=1-W-2(d_0-d_1)^2,\\
 E_B R^*_{ts}-W&=E_s=1-W-2(e_0-e_1)^2.
 \end{aligned}
$$
For instance the column terms have zero correction mean under $E_A$ because they use two independent $A$ variables. We have $E_B D_t=E_A E_s=0$ and
$$
      |D_t|, |E_s|\le3(1-W)
$$
since $|uw-vz|^2=2(1-W)$. Without the correction, the one-coordinate residual $4d_0d_1-W$ need not be small even at $W=1$.

Put $Z_{ts}=R^*_{ts}-W-D_t-E_s$. It is bounded by an absolute constant and has zero Haar mean separately over either path pair. For $s>s'$ condition on private links as in §2 in the outer interval $[-s,-s']$ of the two vertical arms, meaning that only those selected links remain random. The entire shorter expression $Z_{t's'}$ is fixed for **every** $t'$ because its remaining vertical line lies at $x=-t'$ outside the two arms. Thus
$$
   |\mathbb E_\pi Z_{ts} Z_{t's'}|\le C e^{-c|s-s'|/b}.
$$
The same bound in the other coordinate follows by a separate conditioning, with the trivial constant bound at equality. Taking the better bound gives $C\exp[-c\max(|t-t'|,|s-s'|)/b]$. For $D_t,D_{t'}$ the horizontal argument, retaining $W$, gives
$$
     |\mathbb E_\pi D_tD_{t'}|
            \le C e^{-c|t-t'|/b}\mathbb E_\pi(1-W)^2 ,
$$
and likewise for $E_s,E_{s'}$. For each fixed lattice index the exponential kernels sum to $O(b^2)$ in two dimensions and $O(b)$ in one. Bound the square of the sum of the three averaged contributions by three times the sum of their squares. This proves (4).

By boundedness, fixed polynomials in finitely many target plaquette traces can also be approximated in absolute $L^2$ by substitution, with at most four times the degree. The estimate for a linear combination of errors by the triangle inequality costs the sum of the absolute coefficients. No claim of a uniform relative estimate for arbitrary cancellations or growing families follows.

## 4. What scalar traces determine exactly

**No everywhere-continuous decoder.** Put the identity on every link except the two vertical edges of the target. Give those edges values $\mathbf i,\mathbf i$, or $\mathbf i,-\mathbf i$. The target half traces are $1$ and $-1$. Every allowed large axis-aligned rectangle, in any spatial plane, sees at most one of the two exceptional links, since a rectangle containing both would have width one. It therefore gives identical scalar traces in the two configurations. Thus even the full scalar list admits no universal continuous decoder. Any almost-sure identity using a continuous decoder would extend to all configurations by full support of the finite Wilson law, so in particular no scalar polynomial identity holds. The distinction from (1) is essential.

**Almost-sure rational recovery.** Suppose $D_j-L\ge7$ in both directions. Then at each fixed regulator the scalar list determines $W$ almost surely by a rational function. If the lower physical side length stays strictly below both half-periods, the number of traces required and the degrees of numerator and denominator stay bounded along the fine sequence.

First fix two horizontal lines at heights differing by an allowed length. On their integer lifts let $U_i,V_i$ transport horizontally from the respective origins to column $i$, and $Y_i$ go vertically between the lines at that column. Put $Q_i=U_iY_iV_i^{-1}$. For any $L\le |i-j|\le D_x$, the scalar rectangle between the columns equals $Q_i\cdot Q_j$ by cyclic cancellation. This also works on the lifted periodic lattice when a path crosses a seam. For each block of four successive columns form the $4\times4$ matrix with rows the four real components of these unit quaternions. Every such matrix used below is nonsingular almost surely. Under product link Haar, condition on horizontal links. The four column products are then independent Haar by disjointness, even for a block straddling a seam. The stationary cut has the same null sets.

Here is an explicit way to fill the missing Gram entry between columns 0 and 1. Put $m=L+3$, $r=D_x-L-6\ge1$ and $k=\lceil(m-1)/r\rceil$. Starting at 0 make $k$ pairs of jumps $+m,-(m+c_i)$ followed by one $+m$, where the integers $0\le c_i\le r$ sum to $m-1$. The final column is 1. At each visited column start a block of four, with matrix $Q^{(j)}$ in visit order. Every difference between columns of consecutive blocks has magnitude in $[L,D_x]$. Thus the matrices
$$
        M_j=Q^{(j-1)}(Q^{(j)})^{\mathsf T},\quad j=1,\ldots,2k+1
$$
are known entirely from allowed traces. Cancellation gives
$$
 Q^{(0)}(Q^{(2k+1)})^{\mathsf T}
       =M_1 M_2^{-\mathsf T} M_3 M_4^{-\mathsf T}\cdots
                      M_{2k}^{-\mathsf T} M_{2k+1}.
$$
The first entry is the desired trace. The formula applies after translation or reversal and uses at most $16(2k+1)$ scalar inputs, with a common denominator of degree $4k$ and numerator degree at most $4k+1$.

This recovers width-one rectangles of every allowed height. Repeat with the coordinates exchanged, now using these recovered width-one traces to fill the missing height-one entry. For this second argument the two vertical lines are one tick apart, and the horizontal products joining them are distinct single links in each four-row block. Thus the same Haar nonsingularity proof works. If $k_x,k_y$ denote the two jump parameters, at most $16^2(2k_x+1)(2k_y+1)$ original traces are needed. Bounded jump parameters give bounded rational degree by finite composition. This generic reconstruction uses inverse matrices. There is no uniform bound here on their condition numbers. At fixed finite regulator the recovered bounded variable lies in the closed scalar trace algebra in $L^2$, since polynomials are dense for the induced probability on the compact trace list.

The [finite checks](scripts/wilson_rectangle_algebra.py) use rational quaternion arithmetic, the 24 Hurwitz units as a spherical fourth-moment design, alternating private links and lifted Gram chains. They check algebra and geometry. The estimates on the original stationary measure use the analytical argument above.

The scalar results concern spatial rectangles on one cut. The [companion cycle identity](external/yang_mills/FourLongWilsonRectanglesRecoverTheNeutralPlaquetteSpectrum.txt) instead uses products of long thin temporal rectangles between two cuts. Neither construction alone proves a physical mass gap.
