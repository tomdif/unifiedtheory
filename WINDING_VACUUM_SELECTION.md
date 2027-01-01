# Can the vacuum choose two winding currents?

21 December 2026 · [Conserved currents](CONSERVED_FLUX_SHAPES.md) · [Code](scripts/winding_vacuum_selection.py) · [Data](data/winding_vacuum_selection.json) · [Lean](UnifiedTheory/Audit/WindingVacuumSelection.lean)

**In the original protected model the answer is no.** The zero sector wins even at finite time resolution with all temporary violations of Gauss balance included. The obstruction comes from positivity of the angular weights.

**A local extension selects both winding magnitudes.** Give each return link a neutral four-site fermion ring. Its closing hop reads the parity of the electric field. No winding or fermion number is prescribed. Pauli filling then pays for two unit windings and the full shape cost at the parameters below. Replacing the fermions by hard-core bosons reverses the effect. The new matter and its coupling are assumptions.

At the selected classical shape the limiting Hamiltonian on this graph has four ground states and a gap between **0.413 and 0.500** in inverse lattice-spacing units. This is a finite Abelian system with matter. There is no conclusion here about the infinite-volume or continuum Yang–Mills mass gap.

## 1. Why the existing clock rejects winding

Use the [two-arm graph and independent return filters](CONSERVED_FLUX_SHAPES.md#3-what-survives-at-finite-time-resolution). At finite step $x$, denote the fixed return currents by $(m,n)$. Off Gauss balance they need not equal currents measured at other cuts. Let $R_{mn}$ be this block of the transfer, $\rho_{mn}=\|R_{mn}\|$, and $Z_N(m,n)=\operatorname{Tr} R_{mn}^N$. Use the [free bridge](FREE_SHAPE_BRIDGE.md) at even hop count $M\ge4$. The moments $b_j$ are even, nonnegative, summable and come from a probability measure on the circle, with $b_0=1$.

For the normalized determinant approximation put
$$
r=1-g\sqrt x\in(0,1),\qquad a=\frac{1-r^2}{1+r^2},\qquad
\mu_j=r^{|j|}(1+a|j|),\qquad \ell_j=-\frac{\log\mu_j}{x}.
$$
The sequence $\mu$ is summable and strictly decreases for $j\ge0$ since $\mu_{j+1}/\mu_j\le\mu_1=2r/(1+r^2)<1$. Its Fourier series is nonnegative. Indeed convolution of $r^{|j|}$ with itself gives these coefficients after normalization at $j=0$, so the series is a positive multiple of the squared Poisson kernel.

Write $z$ for all link currents and $\partial$ for incidence. The diagonal is $K(z)=\prod_e\mu_{z_e}\prod_v b_{(\partial z)_v}$. The middle convolution in $R=\sqrt K D_s\sqrt K$ has kernel $\prod_e b_{z'_e-z_e}$. It is bounded by summability and positive by the angular representation. Since $\sum_z K(z)<\infty$, the blocks are positive trace class. The zero configuration ensures $\rho_{00}>0$.

**Bound on every closed history sum.** For $N\ge1$,
$$
 Z_N(m,n)\le(\mu_m\mu_n)^N Z_N(0,0),\qquad
 -x^{-1}\log(\rho_{mn}/\rho_{00})\ge \ell_m+\ell_n . \tag{1}
$$
To see this, expand the cyclic trace in link configurations. Each time slice supplies one $K$ and one difference kernel. The two fixed links contribute $(\mu_m\mu_n)^N$ and their difference factors equal one. Express every $b$ as an angular expectation of a character, using independent angles at the vertices and on the free link differences. Each free integer now sums separately to $\sum_j\mu_j e^{ij\theta}\ge0$ for its corresponding angle combination. All remaining dependence on $(m,n)$ is a phase of modulus one from the vertex factors. Taking absolute values leaves the integral at $(0,0)$. Absolute summability justifies all interchanges. Take $N$th roots and use the spectral expansion of the trace.

The argument works for any number of separately protected links. A positive marker cost can only strengthen the obstruction. Without the independent filters the original finite transfer mixes return labels, so a comparison of exact sectors requires a different question.

## 2. A local way to reverse the preference

Attach four neutral spinless fermionic modes to each incoming return edge at the common vertex. Write $w$ for that edge's electric integer. Set $U_0=U_1=U_2=1$ and $U_3=e^{i\pi w}$. With cyclic indices add
$$
 F(w)=J\sum_{j=0}^3
 [1-U_j c_j^\dagger c_{j+1}-\overline U_j c_{j+1}^\dagger c_j],
 \qquad J>0 .
$$
Each bond is positive since the hopping has spectrum in $\{-1,0,1\}$. Electric parity implements a half-turn of the compact link angle. It commutes with Gauss transformations and every allowed square shift. The ring holonomy can be measured by its level splitting. Moving the phase to a different bond by rephasing the four modes preserves that holonomy. This interaction preserves winding and does not pick an orientation.

The four momenta are $(2\pi j+\pi w)/4$, with energies $-2J\cos p$ in addition to the common constant $4J$. Minimize over the entire Fock space by occupying negative levels. Zero modes may be filled or empty.

| Electric parity | One-particle energies in units of $J$ | Ground energy | Ground multiplicity |
|---|---|---|---|
| Even | $-2,0,0,2$ | $2J$ | 4 |
| Odd | $-\sqrt2,-\sqrt2,\sqrt2,\sqrt2$ | $(4-2\sqrt2)J$ | 1 |

The odd sector gains $D=2J(\sqrt2-1)$ per arm. Its ground state carries two particles. The same gain occurs if both rings are restricted to two particles each. Starting with empty, number-conserving rings would prevent reaching the filled ground states.

**Statistics control.** Replace fermions by commuting hard-core modes on different sites, keeping the same two local states, hopping strengths and parity contact. In the occupation basis the untwisted hopping has nonpositive off-diagonal entries. Taking the modulus of a trial vector cannot increase its energy when simultaneously removing the twist. Thus the periodic ground energy is lowest. Independent diagonalizations of the full 16-state spaces at $J=3$ give

| Matter | Even $w$ | Odd $w$ |
|---|---:|---:|
| Fermions | 6.000000 | 3.514719 |
| Hard-core bosons | 3.514719 | 6.000000 |

The energy difference is a zero-temperature result. At inverse temperature one the fermion **ring alone** gains only 1.151105 in free energy because of the even sector's zero modes. A thermal comparison also needs gauge and marker partition functions.

## 3. Global minimization and a fixed-graph spectral gap

Use $g=0.83$, $J=3$ and one clamped marker with $t=1/2$, $\kappa=0.2$, $c=t(1-t)\kappa^2/2=0.005$. For the limiting square Hamiltonian set $\delta_m=E_m-E_0$, $m=|w|$. The [arm estimates](CONSERVED_FLUX_SHAPES.md#preparing-and-relaxing-the-field) give
$$
 23g^2m^2/8\le\delta_m\le3g^2m^2 .
$$
These estimates cover the full unbounded bypass current. The two arms balance separately at the shared vertex. In each sector the marker displacement is unitary and the residual energy is scalar. After subtracting a single common constant, the ground energy at classical coordinates $(u,v)$ is
$$
 f(m)+f(n)+c C(m,n;u,v),\qquad
 f(m)=\delta_m-D\,1_{m\ {\rm odd}},\qquad
 C=\frac{m^2+n^2(u^2+v^2)}v,\quad v>0.
$$

Here $f(1)<-0.418$, $f(0)=0$, and $f(m)>0$ for every $m\ge2$. Replacing either unit magnitude costs at least $0.418$ before the marker. A competitor could recover at most $2c=0.01$ of marker energy because
$$
 v(C-2mn)=(m-nv)^2+n^2u^2 .
$$
Hence the joint minimum is attained only at $m=n=1$ and $(u,v)=(0,1)$. Each sign is free. The calculated excess over the zero sector is $-0.96250688$. A single winding can escape to the boundary of shape space and approach an infimum $0.47625344$ above this value. Escape at varying shape has no interpretation as an excitation of a clamped Hamiltonian.

**The coupling threshold.** With $J$ variable and all else fixed, nonzero even magnitudes are dominated by zero. An odd magnitude above one is dominated by one, since $\delta_m>\delta_1$ and $\inf C=2mn$. Only the three sector infima $0$, $\delta_1-D$, $2(\delta_1-D)+2c$ remain. Both magnitudes are strictly preferred when $D>\delta_1+2c$. Between the two thresholds $\delta_1<D<\delta_1+2c$, the single-winding infimum is approached at the boundary. This comparison retains the absolute marker cost in every sector.

### Spectrum at the fixed center

Set $(u,v)=(0,1)$ for all competitors. The scalar shift now splits as $c(m^2+n^2)$. The cheapest change of winding magnitude replaces one unit by zero, costing
$$
 \boxed{\Delta_{\rm center}=6(\sqrt2-1)-\delta_1-0.005
       \ \in (0.413,0.500).}
$$
To show this is the gap above the entire ground eigenspace we must exclude cheaper excitations inside a ground sector.

* The displaced marker has spacing one. The odd ring's first excitation costs $\sqrt2 J$ over full Fock space.
* In the $w=1$ gauge arm let $h=1/(2g^2)$ and $d_k=g^2(2k^2-k+3)+2h$. The operator has diagonal $d_k$ and hopping $-h$. The growing diagonal and bounded hopping give compact resolvent. A vector supported on $k=-1,0,1$ with entries $(2,6,3)$ has quotient $(4d_{-1}+36d_0+9d_1-60h)/49<3$.
* On the codimension-one subspace $\psi_0=0$, put row weights $p_{\pm1}=4$ and $p_k=1$ farther out. On each surviving edge bound $2|\psi_i\psi_j|\le (p_j/p_i)|\psi_i|^2+(p_i/p_j)|\psi_j|^2$. The remaining diagonal is bounded below by $\min(d_1-h/4,d_2-5h,d_3-2h)>4$. The negative half-line has larger diagonal. The min-max principle puts the second eigenvalue above four, so the gauge ground state is simple and its gap exceeds one. Reflection handles $w=-1$.

This proves the fourfold degeneracy and the displayed gap. In a single selected winding sector the gap including the marker is exactly one. At the fixed center, an observable commuting with both windings cannot resolve the lower, sector-changing transition. The wider interval above uses only analytic arm estimates. The [integer rotor bounds](WINDING_HAMILTONIAN_GAP.md#2-an-interval-with-no-omitted-current-error) tighten the gap to $[0.481253440106,0.481253440107]$ including the bypass tails. [Allowing the shape to change between readouts](JOINT_FLUX_GAP.md) lowers the gap and raises the selection threshold.

## 4. Selection before taking the time-step limit

Keep the independent return filters. In each block tensor the gauge transfer with $\exp[-x(F(m)+F(n)+H_{\rm contact})]$ at a fixed shape. This is an explicit choice of transfer for the new matter. The block energy uses $-x^{-1}\log\rho_{mn}$ and the exact ground energies of the rings and marker. Gauss balance can still fluctuate. Three estimates suffice.

**Reflection at the shared vertex.** For each closed history, Fourier-expand the $N$ vertex factors at the common origin only. With its $N$ angles fixed the two identical arms separate, so
$$
 Z_N(m,n)=\int A_m(\theta)A_n(\theta)\,d\nu^N(\theta),\qquad
 A_{-m}=\overline{A_m}.
$$
Here $\nu$ is the angular probability law with coefficients $b_j$. Reversing every current on one arm proves the conjugation identity. By Cauchy–Schwarz and taking roots,
$\rho_{mn}\le\sqrt{\rho_{m,-m}\rho_{n,-n}}$.

**Cost of loading opposite currents.** The temporal weights satisfy
$$
 \mu_{j+1}\mu_{j-1}\ge\mu_1^2\mu_j^2 .
$$
At zero there is equality. For $j\ge1$ cancel $r^{2j}$ and use $\mu_1^2=1-a^2$. The difference is $a^2[(1+ja)^2-1]\ge0$. Evenness handles negative $j$.

Take every $(0,0)$ history and add the directed six-cycle on one arm and its negative on the other, at every time slice. Also take the opposite shift. These are bijections onto the two opposite-unit blocks. Incidence and all time differences stay fixed. The geometric mean of the two new path weights is at least $\mu_1^{12N}$ times the original by the preceding inequality on twelve links. Sum and use Cauchy–Schwarz and global current reversal. Thus $\rho_{1,-1}\ge\mu_1^{12}\rho_{00}$.

**Combine the estimates.** Write $d_m=-(2x)^{-1}\log(\rho_{m,-m}/\rho_{00})$ for $m\ge0$. Equation (1) gives $d_m\ge\ell_m$, and the loading bound gives $d_1\le6\ell_1$. The gauge price for any signs is at least $d_{|m|}+d_{|n|}$, attained for opposite unit labels when both magnitudes are one. Subtract $D$ on each odd arm. A sufficient condition for selecting both magnitudes and the central shape is
$$
 \min(D,\ell_3)-6\ell_1>2c . \tag{2}
$$
Indeed, an even replacement costs at least $D-6\ell_1$ and an odd replacement of magnitude three or more costs at least $\ell_3-6\ell_1$. Either exceeds the largest recoverable marker cost. Opposite signs attain the minimum. The reflection bound alone need not decide if equal signs tie.

For an explicit step range let $0<y=g\sqrt x\le0.1$. Using $\log(1+z)\le z$ and $-\log t\ge 1-t$ gives
$$
 6\ell_1\le\frac{3g^2}{1-y}\le\frac{10g^2}{3},\qquad
 \ell_3\ge g^2\frac{9-16y+10y^2-2y^3}{2-2y+y^2}\ge3.7g^2 .
$$
Thus the left side of (2) is at least $0.18$ throughout this range. For the free driver with $x=2g^2 b_1^4$ the numerical margins are

| Hops | $g\sqrt{x}$ | Left side of (2) minus $2c$ |
|---:|---:|---:|
| 8 | 0.278287 | −0.314145 |
| 10 | 0.148448 | 0.063867 |
| 12 | 0.075328 | 0.243641 |
| 16 | 0.017510 | 0.371913 |
| 24 | 0.000740 | 0.407051 |

At eight hops (2) is inconclusive. A different bound below proves selection there as well. These estimates concern sector minima. A finite-step bound on all excitations would also need the second eigenvalues of the full blocks.

### The free eight-hop driver

**Result.** At $M=8$ and $J=3$ the exact free-driver transfer with the specified determinant approximation has $d_1<2.35$, while $\ell_3>2.68$. Hence either nonunit magnitude costs **more than 0.125** even after crediting the entire $0.01$ marker energy. This uses the original $b_j$ at all orders. The [shape-weighted eight-hop clock](SHAPE_TRANSFER_GAP.md#4-certifying-the-eight-hop-maximum) has a different law. Its $b_1$ is in $[0.629435,0.629979]$ by the radial return bounds there. The free driver's is in $[0.534454,0.534455]$. The proof that follows concerns the free source feeding the marker. It does not establish selection by a driver whose moments already depend on the selected shape.

**Removing links to bound the price.** In the angular representation of §1 the ratio $Z_N(1,0)/(\mu_1^N Z_N(0,0))$ is the expectation of a cosine. Its angle is the sum over time of the vertex angle differences across the fixed return edge. The joint density $W$ of all vertex and link-difference angles is a product of copies of
$$
 f(t)=\sum_{j\in\mathbb Z} b_j e^{ijt},\qquad
 F(t)=\sum_{j\in\mathbb Z} \mu_j e^{ijt}
$$
on integer linear forms. Explicitly take vertex angles $\theta_{v,t}$ and free edge angles $\psi_{e,t}$ with cyclic time. Each individual angle has a factor $f$. For an oriented free edge $e=(u,v)$ the exponent of the current $z_{e,t}$ in the character is
$$
 B_{e,t}=\theta_{u,t}-\theta_{v,t}+\psi_{e,t-1}-\psi_{e,t}.
$$
Its integer sum supplies $F(B_{e,t})$. The fixed unit return contributes $\mu_1^N$ times the character of $A=\sum_t(\theta_{E_1,t}-\theta_{O,t})$. Simultaneous negation of the angles cancels the sine. To interpolate, give each free factor a separate exponent $s_{e,t}\in[0,1]$.

Here is the needed correlation inequality. Suppose $W(\alpha+\beta)W(\alpha-\beta)$ is a positive semidefinite kernel in $\alpha,\beta$. Then the covariance of $\cos A$ and $\cos B$ for any two integer linear forms is nonnegative. In the two-copy covariance identity set the two torus variables equal to $\alpha+\beta,\alpha-\beta$. This surjective homomorphism preserves normalized Haar measure. The product of cosine differences is
$$
 4[\sin A(\alpha)\sin B(\alpha)][\sin A(\beta)\sin B(\beta)],
$$
so the covariance has the claimed sign. The kernel condition is preserved by composition with linear forms and by products. For $F^s$ it follows from
$\log F(t)=\text{constant}+4\sum_{j\ge1} r^j\cos(jt)/j$.
Duplicating gives a positive sum of cosine products in the exponent, and the exponential series preserves positivity. The condition for $f$ is checked below.

Differentiating the source expectation in one exponent $s$ gives its covariance with $\log F$. The positive cosine coefficients therefore allow us to **lower** the expectation by setting $s=0$ on every unneeded edge at every time. Indeed $F^0=1$ has only the zero current Fourier coefficient. The removed edge angles now integrate to one. Delete the three bypass edges on the first arm and all eight free edges on the second. The remaining five free currents run along a chain between the endpoints of the charged return. If $L_w$ is its transfer norm **excluding** the factor $\mu_w$, reflection at the common vertex and the preceding deletion give
$$
 \frac{\rho_{1,-1}}{\rho_{00}}\ \ge\
 \left(\frac{\rho_{1,0}}{\rho_{00}}\right)^2\ \ge\
 \left(\mu_1\frac{L_1}{L_0}\right)^2. \tag{3}
$$
In detail, the reflection inequality at finite $N$ says $Z_N(1,0)^2\le Z_N(1,-1)Z_N(0,0)$. If $S_w$ denotes the five-link strip transfer, the cosine expectation after deletion is exactly $\operatorname{Tr} S_1^N/\operatorname{Tr} S_0^N$ by restoring the integer sums. The omitted $\mu_1^N$ is common to the conversion back to a charged trace. Consequently $Z_N(1,0)/Z_N(0,0)\ge \mu_1^N\operatorname{Tr} S_1^N/\operatorname{Tr} S_0^N$. Now take $N$th roots. Independence of the arms at finite time is unnecessary.

**Positivity of the duplicated angular law.** In the basis $e^{in\alpha-im\beta}$ the coefficient of $f(\alpha+\beta)f(\alpha-\beta)$ is $b_{(n-m)/2}b_{(n+m)/2}$ when $m,n$ have the same parity and zero otherwise. Opposite indices have identical rows and columns by evenness. The two matrices to check, after normalizing the diagonals, are
$$
 H_{ij}=\frac{b_{i+j+p}b_{|i-j|}}{\sqrt{b_{2i+p}b_{2j+p}}},
 \qquad i,j\ge0,\qquad p=0,1.
$$
Absolute convergence allows finite matrix positivity to imply positivity of the kernel. Here are the details of the [integer certificate](scripts/winding_vacuum_selection.py).

1. Set $Z=P_0(8)$, $C_*=64/(5Z)\in(38,39)$. The [free return formula](FREE_SHAPE_BRIDGE.md) for $j\ge2$ gives
   $$
   b_j=\frac{C_*}{j^6}
   \frac{1-15z+98z^2-310z^3+381z^4+\xi z^5}{(1-z)^8},
   \quad z=j^{-2},
   $$
   with $\xi=5Z/64$ for even $j$ and $-155$ for odd $j$. This follows by summing the ninth powers at $j-1,j-3,\ldots>0$. For $j\ge8$ the fraction lies in $[1-15z,1]$ by bounding the numerator below by $1-15z$ and above by $1-8z$. The program uses rational brackets from the free bridge for $P_0,P_1$, evaluates through $j=179$ and bounds the tails of $S_k=\sum_{j\ge1}j^k b_j$ by integration for $k=0,1,2$.
2. On the first 88 indices a rational Gram witness proves $H\ge0.079I$ for each parity. Floating point proposes $L$ via Cholesky. The code rounds entries to multiples of $10^{-8}$, checks each normalized coefficient by squaring rational intervals, and verifies $\|H-0.08I-LL^T\|_\infty<0.001$ in the maximum absolute row sum norm.
3. On indices $i,j\ge24$, compare with $T_{ij}=b_{|i-j|}$. Its symbol is bounded below by $1-2b_1+2b_2-2\sum_{j\ge3}b_j>0.1$, since $b_1>4b_2$ puts the minimum of the first two harmonics at $\pi$. For $d=|i-j|$, the ratio $H_{ij}/T_{ij}$ is $(1-d^2/(i+j+p)^2)^3$ times a factor in $[1-15/48^2,1+16/48^2]$ by step 1. Thus the row sum of absolute errors is at most $2(16 S_0+3 S_2)/48^2<0.02$. This gives $H\ge0.08I$ on the tail.
4. Globally $H_{ij}\le2b_d$. The finite check covers $i,j<88$. When both indices are at least three use step 1 and the direct bounds at $j=6,7$, giving a factor at most $39/[38(1-15/36)]<2$. For $i<3$, $j\ge24$, the squared factor is at most $39\cdot3^6/(0.95\cdot0.0018\cdot j^6)<4$, since $b_{2i+p}>0.0018$.
5. Extend a finite test vector by zero to negative indices and average its compressed quadratic forms over all length-64 sliding windows, dividing the sum by 64. Each window lies in the certified head or tail, and each index occurs 64 times. This certifies $0.079I$ for the matrix with entries $(1-d/64)_+H_{ij}$. Its difference from $H$ has absolute row sum at most $4 S_1/64<0.057$. This proves positivity on the full half-line.

**The strip calculation.** Let $k_0=k_6=w$ and let $k_1,\ldots,k_5$ vary independently. Its diagonal and convolution are
$$
 K_w(k)=\prod_{i=1}^5\mu_{k_i}\prod_{i=0}^5 b_{k_{i+1}-k_i},\qquad
 T(k,l)=\prod_{i=1}^5 b_{k_i-l_i}.
$$
Then $L_w=\|\sqrt{K_w}T\sqrt{K_w}\|=\|\sqrt T K_w\sqrt T\|$. In the box $[-4,4]^5$ the certificate verifies $L_0^{\rm box}\le2.68$ and $L_1^{\rm box}>2.18$. For the first bound it checks $T K_0 v\le2.68 v$ on all 59,049 entries of a positive test vector. For the second it tests the Rayleigh quotient on $\sqrt{K_1}v$. The trial vectors are proposed by power iteration. All subsequent contractions round outwards using integer arithmetic at scale $10^9$, with overflow checks.

Outside the box in the zero sector, reaching magnitude five and returning requires variation at least five on each side. For a path of length $j$, maximize the product of $b$ factors over nonnegative increments summing to five. This is an upper bound because $b_0,\ldots,b_5$ decrease and later coefficients are no larger than $b_5$. Maximizing the product for lengths $j,6-j$ bounds the omitted diagonal. Multiplying by $\|T\|\le(1+2S_0)^5<2.4^5$ gives error below $0.007$ in the second representation of $L_0$. Thus $L_0<2.69$ and $L_1>2.18$ without a cutoff.

Finally $0.112<x<0.113$, $\mu_1>0.949$ and $\mu_3<0.732$ by direct rational bounds. Equation (3) gives $d_1<2.35$ since $(0.949\cdot2.18/2.69)\exp(2.35\cdot0.112)>1$ already at cubic Taylor order. The inequality $-\log(1-u)\ge u+u^2/2$ gives $\ell_3>2.68$. Replacing $6\ell_1$ by $2.35$ in the sector comparison proves the claim.

## 5. Checks and remaining limits

The [script](scripts/winding_vacuum_selection.py) compares explicit fermionic hopping matrices with all Fourier occupation sums, computes the hard-core control, and diagonalizes the gauge arm at cutoffs 10 and 18. It also contracts the 18-edge graph on periodic histories of one or two transfer slices. The 16 unpinned currents run independently. An incidence-matrix enumeration checks the one-slice contraction at cutoff one. For the eight-hop driver the ratios $Z_N(m,n)/Z_N(0,0)$ are

| Slices | Cutoff | $(1,0)$ | $(1,1)$ | $(1,-1)$ |
|---:|---:|---:|---:|---:|
| 1 | 8 | 0.846061 | 0.698340 | 0.733926 |
| 1 | 16 | 0.846469 | 0.699379 | 0.734262 |
| 2 | 5 | 0.689182 | 0.448178 | 0.503917 |
| 2 | 7 | 0.689944 | 0.449746 | 0.504440 |

A hard cutoff can break the shift bijection. For example, the one-slice opposite ratio at cutoff one is 0.515138, below the infinite-sum lower bound 0.534109. The proof uses complete integer sums. These finite contractions check the indexing and signs.

The [18 Lean checks](scripts/CheckWindingVacuumSelection.lean) cover the occupation bounds after Fourier diagonalization, the temporal product inequality, sector comparison from scalar hypotheses, the optimal shape, explicit margins, and the trial and row estimates. The operator arguments, closed-path sums, Fourier representation and min-max analysis are written proofs.

~~~sh
python3 -B scripts/winding_vacuum_selection.py --write
lake build UnifiedTheory.Audit.WindingVacuumSelection
lake env lean scripts/CheckWindingVacuumSelection.lean
~~~

**Selection and preparation remain distinct.** A state prepared at zero winding stays there under the protected dynamics, even when its energy exceeds the global minimum. Equilibration across sectors would require an operation changing the winding. This model uses one classical shape and one clamped marker. Reusing a marker weight at many independently clamped shapes changes the total cost. A mobile shape, a thermal ensemble over the whole bridge and a graph-independent bound each require further analysis.

The [six-cycle perturbation](JOINT_FLUX_GAP.md#3-letting-the-six-cycles-fluctuate) explicitly changes the winding dynamics and lifts the degeneracy in a scalar transfer model. The ring particle numbers remain conserved.
