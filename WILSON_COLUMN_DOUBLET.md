# The full transfer gap and two slow states on a short circle

25 December 2026 AST · Proof for review · [Odd-sector exponent](WILSON_COLUMN_SPECTRUM.md) · [Domains](WILSON_COLUMN_DOMAINS.md) · [Pressure](WILSON_COLUMN_PRESSURE.md) · [Extension](WILSON_COLUMN_EXTENSION.md)

## 1. Statement

Use exactly the short-circle geometry of [the odd-sector proof](WILSON_COLUMN_SPECTRUM.md#1-claim-and-its-limitations). Thus the spatial lengths of the ordinary $SU(2)$ Wilson transfer are $m,N,N$, with
$$
     2\le m\le b^{1/10000},\qquad n=\lceil b^{1/20}\rceil,\qquad
       r=n\lceil m\sqrt b/n\rceil,\qquad N=s r,\quad s\ge4\text{ even}.
$$
The normalized gauge-projected transfer $K$ includes all electric sectors. Write $0=E_0<E_1\le E_2\le\cdots$ for its energies in ticks with multiplicity. Use the explicit $D=\tau_m N^2\asymp\sqrt b\,N^2/m^2\asymp b^{3/2}s^2$ of the odd-sector proof. Uniformly in these sizes as $b\to\infty$,
$$
   \boxed{\displaystyle
         \log(1/E_1)=(1+o(1))D,\qquad
              E_2\ge\exp(-C b^{-1/1000}D).}                            \tag{1}
$$
In particular the first excitation is simple and lies in sector $100$ for sufficiently large $b$. The two-dimensional space below the second excitation has a direct description. If $\psi>0$ is the unit Perron function and $f$ a suitably signed real unit first excited eigenfunction, then
$$
               \|f-\operatorname{sgn}(\bar p)\psi\|_2=o(1),\qquad
        \bar p(U)=N^{-2}\sum_x \Re W_x(U)                               \tag{2}
$$
for the once-winding compact lines $W_x$ at a spatial time cut. Norms use probability Haar on the raw links. In particular the signed winding process has a two-state limit at times scaled by $E_1^{-1}$, as made precise in §6.

The lower bound on $E_2$ still allows it to tend to zero. This is a separation in exponential rates. It is a result about the physical lattice transfer in a restrictive shape, with the shortest length at most a small power of the coefficient. It gives no positive continuum mass estimate.

## 2. A plane with both signs is unlikely

Use periodic time $N$ so the three dimensions perpendicular to the short circle have period $N$ each. Write $p_x=\cos\theta_x$ with $x$ now also carrying the time coordinate. Put $\epsilon=b^{-1/250}$, which is distinct from the $b^{-0.03}$ threshold used for the extension. We first prove
$$
                 \Pr\{1-|\bar p(U_0)|>\epsilon\}
                                   \le \exp(-c\epsilon^2 D).          \tag{3}
$$
This concerns **one actual time slice**.

The bounds of [the column pressure proof](WILSON_COLUMN_PRESSURE.md#1-scope-and-statement) hold in this range with error coefficient $C b^{-0.04}$. Indeed the [error estimates](WILSON_COLUMN_SPECTRUM.md#3-rates-of-error-in-the-pressure-and-a-tail-insertion) also apply to the bounded sources there, since the extra term $\sqrt b\,m r_b^2$ in units $n^3/m^3$ is $o(b^{-0.04})$ for $r_b=C n\sqrt{m n^3/b}\log(2+b)$. Consequently the disjoint-box estimate (3) of [the domain proof](WILSON_COLUMN_DOMAINS.md#2-a-cost-for-one-or-more-mixed-blocks) holds in the form
$$
       \Pr\{\text{all }k\text{ disjoint boxes have }1-|P_z|\ge u\}
                            \le \exp(-c u b^{3/2}k),
                        \qquad \epsilon/16\le u\le 1/2.                \tag{4}
$$
Here $P_z$ denotes the box mean, using single cubes or adjacent pairs of side-$r$ cubes. To check uniformity in $u$, keep the fixed small Gaussian parameter $\xi$ of that proof. The positive exponent from either of the two parts is at least $c u k r^3/m^3$. Relative to $k r^3/m^3$ the losses are $O(b^{-0.04}+m/b+b^{-3/2})=o(\epsilon)$. The same source cutoff probability works for every $u$.

Consider the coarse plane of the $s^2$ single cubes using times $0,\ldots,r-1$. If more than $\epsilon s^2/16$ of them have $1-|P_z|\ge\epsilon/16$, a union bound using (4) costs at most $2^{s^2}\exp(-c\epsilon^2 b^{3/2}s^2)$. When there are fewer such exceptions, replacing the means by their own signs changes their combined average by at most $\epsilon/8$. It suffices also to control the case with a fraction at least $\epsilon/16$ of each sign. Assign a bit $l_z=0$ if $P_z\ge0$, $l_z=1$ otherwise, throughout the $s^3$ coarse torus.

Group all edges where the bit changes into components by adjacency on a common elementary square, also allowing shared endpoints. Retain **only** the components containing a horizontal change in our plane. Let $k$ be their total edge count. We claim that if a fraction at least $\epsilon/16$ of each sign occurs in that plane, then $k\ge c\epsilon s^2$. When $k\ge s^2$ this holds. Otherwise set $\beta=d l$ on the retained components, zero elsewhere. This is a closed integer one-form since every changed edge of a square belongs to one common component. A nonzero period in any axis would require at least one changed edge on each of its $s^2$ parallel lines, impossible. Hence $\beta=d g$ for a periodic integer primitive $g$, by path integration. On the designated plane $g$ and $l$ differ by a constant because their horizontal differences agree there.

For the mean $a$ of $g$ on the full torus,
$$
                   \sum_{\rm plane}|g-a|\le C k .                    \tag{5}
$$
Indeed first $\sum_{\rm torus}|g-a|\le C s\sum_e|d g(e)|=C s k$ by averaging the differences to every translate, telescoping along coordinate paths of length at most $3s$. On any vertical line the value of $|g-a|$ in the plane is bounded by its line average plus the total variation along that line. Summing gives (5). Two values differing by one on the plane require the left side to be at least the smaller count. This proves the claim.

The number of retained edge sets with total size $k$ is at most $2^{2s^2} C^k$. Choose the first plane edge of each component in a fixed ordering of the horizontal edges of the plane. List the component sizes in that order, at most $2^k$ compositions, and count the rooted shapes by bounded-degree tree walks. The retained sets need not be enumerated elsewhere in the bulk. For each set, the probability all those edges change is at most $\exp(-c b^{3/2} k)$ by (4) with two-cube means and a greedy disjoint subcollection. Summation proves that, except on probability at most $e^{-c\epsilon^2 D}$ after changing $c$, the full slab average over the first $r$ times has absolute value at least $1-\epsilon/4$.

To pass to time zero subtract this average from $\bar p(U_0)$. Multiplication by $N^2$ gives a sum of fine forward time differences of $p$ on the slab, with deterministic coefficients of magnitude at most one by telescoping. Use both signs in the second inequality of (4) in the pressure proof with source size $a_0\epsilon\sqrt b/m^2$ times these coefficients for a small fixed $a_0>0$. The cost in the log moment is at most
$$
         C b^{-0.04}N^2 r/m^3+C a_0^2\epsilon^2 N^2 r/m^3 .
$$
The Markov gain for a difference at least $\epsilon/2$ is $a_0\epsilon^2\sqrt b\,N^2/(2m^2)$. Since $r\sim m\sqrt b$ and $b^{-0.04}=o(\epsilon^2)$, this proves (3).

## 3. Concentration on the whole low spectral space

Use $\mathcal G$ from [the odd-sector proof](WILSON_COLUMN_SPECTRUM.md#2-the-normalized-operator-and-its-potentially-slow-states). Put
$$
             G_\pm=\mathcal G\cap\{\pm\bar p\ge1-\epsilon\},\qquad
             G=G_+\cup G_- .
$$
Let $P_*$ be the spectral projection of $K$ on $[1/2,1]$. Then
$$
             \sup_{u\in\operatorname{ran}P_*,\ \|u\|=1}
                            \int_{G^c}|u|^2=o(1).                     \tag{6}
$$
For $\mathcal G^c$, (5) of the odd-sector proof applies since $K\ge\frac12|u\rangle\langle u|$ for every such $u$. Use the argument of (4) there. For the other exception use $P_*\le2^N K^N$ and take the trace against its indicator. The integral is bounded by
$$
                2^N\operatorname{Tr}(K^N)\Pr\{1-|\bar p(U_0)|>\epsilon\}
$$
with exactly the periodic probability of (3). The raw one-step kernel is bounded by one, and (5) of the odd-sector proof gives $|\log\rho|\le C m N^2\log(2+b)$ for the raw Perron eigenvalue. Hence
$\log\operatorname{Tr}(K^N)\le \log\operatorname{Tr}(K^2)\le C m N^2\log(2+b)$.
These costs are $o(\epsilon^2 D)$ uniformly, proving (6). In particular the two masses $\int_{G_\pm}\psi^2$ are each $1/2-o(1)$ by the center symmetry and uniqueness of the positive Perron function.

## 4. Joining two slices of the same sign

There is a common integer $k=O(b^{0.498})$ such that
$$
                  K^k(U,V)\ge\exp(-C b^{-1/1000}D)
                      \qquad (U,V\in G_+\ \text{or}\ U,V\in G_-).     \tag{7}
$$
Use the [extension](WILSON_COLUMN_EXTENSION.md) from each slice to its distributed compact field $C_\psi$, using $\psi$ here just for the real angle field of that proof. Write $\sigma=0$ or $\pi$ for the common target angle. In addition to (2) of the extension,
$$
                      N^{-2}\sum_x|\psi_x-\sigma|^2\le C\epsilon .
$$
Indeed its construction uses $\psi_x=f_{s,w_0}(\theta_x)$, zero near zero and $\pi$ near $\pi$ with fixed endpoint neighborhoods. Thus the squared distance to the target is at most $C(1\mp\cos\theta_x)$ pointwise. The normalized sum is bounded by the definition of $G_\pm$.

Keep all transverse links identity while moving $\psi$ linearly to $\sigma$ in $d=\lceil b^{0.498}\rceil$ steps with distributed angles. Its time action is at most $C b N^2\epsilon/(m d)$ and its spatial action is at most $C b (d+1) N^2\langle|\nabla\psi|^2\rangle/m$, with the spatial sum per area of the extension. In units $D$ the costs are bounded by $C m\sqrt b\,\epsilon/d$ and $C d m^3 b^{-0.03}\log^2(2+b)/\sqrt b$. Both are $O(b^{-1/1000})$. In the path to $C_\psi$ all costs of the extension are also $O(b^{-1/1000}D)$. In particular the angular and transverse changes in (12) there cost at most $C(m^4\log^2(2+b)b^{-0.03}+m^2\log(2+b)b^{-0.03\cdot3/7})D$, and the longer end pieces use at most $C b^{0.49}m^2\log^3(2+b)N^2$.

Join the two paths at the common constant field. In the raw integral require each integrated space and time link to lie within $b^{-3}$ of its prescribed value, using the corresponding frame changes. This incurs at most $C (d+1)mN^2\log(2+b)$ in additional log cost by the Haar balls and the Lipschitz bound on face energies. Relative to $D$ this is $O(m^3 b^{-0.002}\log(2+b))=O(b^{-1/1000})$. Normalizing only increases the kernel since $\rho\le1$. This proves (7).

## 5. Dimension and the eigenfunction

For any real $u$ of norm one the ground-state identity is
$$
 \langle u,(I-K^k)u\rangle
    =\tfrac12\int K^k(U,V)
       \frac{(u(U)\psi(V)-u(V)\psi(U))^2}{\psi(U)\psi(V)}\,dU\,dV .
$$
Here $\psi$ again denotes the Perron function. Expand the square and use $K^k\psi=\psi$ to verify the identity. The function is strictly positive on the compact space. Since the raw kernel is bounded by one,
$\|\psi\|_\infty\le1/\rho\le\exp(C mN^2\log(2+b))$.
Restrict to pairs inside $G_+$ or inside $G_-$ and apply (7). Then for some $C_1$,
$$
 \langle u,(I-K^k)u\rangle\ge e^{-C_1 b^{-1/1000}D}
      \sum_{A=G_+,G_-}
          \left[\left(\int_A u^2\right)\left(\int_A\psi^2\right)
                                -\left(\int_A u\psi\right)^2\right].    \tag{8}
$$

If $e^{-E_2}<1/2$ the lower bound in (1) already holds for large $b$. Otherwise choose a real unit vector in the first three eigendirections orthogonal to both $\psi\mathbf1_{G_+}$ and $\psi\mathbf1_{G_-}$. Its sum of brackets is at least $1/3$ for large $b$ by (6). The left side is at most $1-e^{-k E_2}\le k E_2$. Absorb the factor $3k$ by increasing $C_1$. This proves the lower estimate on $E_2$. Since [the odd-sector proof](WILSON_COLUMN_SPECTRUM.md) supplies a state of energy $e^{-(1+o(1))D}$ in sector $100$, there is exactly one nonvacuum eigenvector at that scale, up to scalars. This proves (1), simplicity, and its sector identification without an assumption on the order of other sectors.

For $u=f$ the sum of brackets in (8) tends to zero since the left side is at most $kE_1$. On each $G_\pm$ the squared distance to the best multiple of $\psi$ is the bracket divided by $\int_{G_\pm}\psi^2$. The two multiples have opposite signs by parity, and absolute value tending to one by normalization and (6). Choose the orientation positive on average over $G_+$. This proves (2).

## 6. A scaling limit of winding readings

Take the stationary process of time slices with invariant density $\psi^2$ and transition kernel $K(U,V)\psi(V)/\psi(U)$. It gives the infinite-time periodic limit at fixed spatial volume. For a fixed finite list of distinct scaled times $a_i$ read the sign of $\bar p$ at ticks $\lfloor a_i/E_1\rfloor$. Then the joint law converges to the stationary symmetric two-state chain with jump rate $1/2$ in the scaled time. The same assertion holds for $\bar p$ itself and even for a single winding $\Re W_x$ in a prescribed column at each reading.

To see this, translate the finite list so the first sampled tick is zero. Between consecutive ticks $K^j$ converges in operator norm to the two-mode expression with spectral values $1,e^{-(a_{i+1}-a_i)}$ on $\psi,f$, with error tending to zero on the remaining space by (1). More explicitly the latter error is bounded by $e^{-j E_2}$ and the rounding of $jE_1$ tends to zero. On the first two modes multiplication by the sign has limiting matrix with diagonal zero and off-diagonals one, by (2) and parity (ties have probability zero). Insert these matrices in the usual transfer products between Perron vectors. This gives the mixed moments of the claimed chain, which determine the joint law on signs. Equation (6) makes the replacement by $\bar p$ harmless in $L^1$. For a prescribed single winding the expected absolute difference from the sign equals $1-\mathbb E|\bar p|$ by translation invariance, because each winding lies between $-1$ and $1$. It also tends to zero. This proves the finite-dimensional convergence. No assertion of path-space tightness is needed.
