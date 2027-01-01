# An all-sector Wilson lattice gap through 0.835

24 December 2026 AST · Proof for review · [Shared sites](WILSON_SHARED_SITES.md) · [Replay](scripts/wilson_shared_transfer.py) · [Numerical record](data/wilson_shared_transfer.json) · [Lean deductions](UnifiedTheory/Audit/WilsonSharedTransfer.lean)

## 1. Statement and inputs

Consider the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson model with probability Haar measure and plaquette factor $\exp(b\operatorname{Tr}(U_p)/2)$. Write $\lambda_j$ for its time-transfer eigenvalues in decreasing order, including all eight electric sectors, and $U(t;\mathbf M)=\sum_{j>0}(\lambda_j/\lambda_0)^t$ for the excited trace on the spatial rectangle $\mathbf M$.

The argument below gives
$$
 \boxed{\quad 0\le b\le 0.835,\quad M_i\ge5
       \quad\Longrightarrow\quad
       \lambda_1/\lambda_0\le\exp(-0.15522095).\quad}
$$
It also applies to the periodic infinite-volume vacuum as described in §6. This is a lower bound in **lattice units**. It gives no estimate on a sequence of bare couplings tending to infinity.

It suffices to bound $U(4;5,5,5)$ by $0.00267929$. Below $0.820$ use the [earlier bound $0.00229026$](WILSON_MARKED_PAIRS.md#5-from-operator-bounds-to-the-transfer-gap). Here we prove the required estimate on the closed interval $[0.820,0.835]$. The analytic steps include the character and reflection estimates, Gram inequalities, gauge cuts, path integration and integer-period comparison linked below. The accompanying code checks finite inequalities. Only the indicated parts of the proof are formalized.

Use $B=0.835$, $x=c_1(b)$, $u=c_1(B)$, $c_j(t)=I_{j+1}(t)/I_1(t)$. On the $5^3$ spatial slice take the magnetic Wilson probability law. In the normalization of the [transfer features](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#1-the-transfer-and-its-features) the multiplier of a Haar feature of degrees $k_i$ is $\prod_i c_{k_i}(b)$. The [spatial reflection and Rayleigh estimate](WILSON_SWARM_SECTORS.md#2-interpreting-the-path-input) uses 375 squares and 15375 pairs from spatial reflections to give
$$
 \lambda_0\ge L(x)=1+1500x^6+246000x^{12},\qquad
 L(u)>V=1.10597907.
$$
Compress the transfer to centered gauge-invariant functions in each sector $f$ and multiply by $L(u)/\lambda_0$. Denote the result by $D_f$. This removes the constant feature. Interlacing gives $U(4;5,5,5)\le\sum_f\operatorname{Tr}D_f^4/V^4$.

Use the **same positive mass** $w(k)$ from [the shared-site construction](WILSON_SHARED_SITES.md#2-a-single-weight-valid-for-all-choices-of-marks) for each degree vector before testing it with different nonnegative prices. It uses a minimum over orders of path integration, separately for each collection. The proof checks $x^N/L(x)$ for $N\ge4$ and $x^4(Q-4x^2)/L(x)$ increasing up to $u$, with $Q=1.1359$. Thus the sum of scaled squared centered feature norms at those degrees is at most $w(k)$. The charges computed by separate recursions for a root, two marks and the total mass are bounds for sums of this one measure.

## 2. A magnetic square inequality

Let $E_i$ integrate link $i$ conditionally under the magnetic law, $P_i=I-E_i$, $H=\sum_iP_i$, and $A_{ij}$ project onto $\operatorname{ran}P_i\cap\operatorname{ran}P_j$. In the conditional problem on any face $p$ we use
$$
 C=0.204344,\quad \mu=0.736,\quad \alpha=0.520,\qquad
 H_p^2\succeq\mu H_p+\alpha\sum_{i\ne j\in p} A_{ij},\quad H_p=\sum_{i\in p}P_i .       \tag{1}
$$
The sum is ordered. $C$ bounds the pair cosine after removing the common range. For distinct links on no common face the two conditional integrations commute.

Here are details of a new certificate for (1). The [verifier](scripts/wilson_shared_cuts.py) uses the [tilted pair Gram estimate](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/pair.md) up to $4B$. In units $1/1024$ the knots have spacing 32 to 512 and 64 thereafter, ending at $\lceil 4096B\rceil$. The exterior fields of a square have lengths at most $3B$. Subdivide them in steps of $130/1024$ with a clipped final interval. Sort the four lengths by relabeling. No restriction is placed on the field directions.

For a real centered unit vector $F$ in this conditional problem write $F_I$ for conditioning on the links in $I$. Use the ten averages $a,b,c,r,s,t,d,e,v,w$ in [the unequal-link calculation, §2](WILSON_UNEQUAL_LINKS.md#the-ten-matrix-tests), using $d$ there for $d'$ and $j=1$ as the homogenizing constant. In particular $a,c$ average the squared singleton and triple norms and $t$ averages $\langle F_{ikl},F_{jkl}\rangle$ with four distinct indices. Write $z$ for the average of $\|A_{ij}F\|^2$. Then
$$
 \langle F,H_p F\rangle=4(j-c),\qquad
 \|H_pF\|^2=4(4j-7c+3t).
$$
Use that reference's nine positive semidefinite tests valid for arbitrary vectors. In the three singleton estimates use $x_i=\|F_i\|$,
$$
 S_a=x^\top Kx/4,\quad K_{ii}=0,\quad K_{ij}=R_{ij}/3,\qquad
 D_a=\sum_i D_i x_i^2/4,\quad Q_a=\sum_i Q_i^{\rm corr}x_i^2/4.
$$
The [individual field calculation](scripts/wilson_staple_gap.py) supplies these bounds by conditional projection, using the direct and integrated kernels. Cap the direct cosine by $C$ and also cap $Q_i^{\rm corr}$ by $D_i+C^2(1-D_i)$, since the minimum squared projection bound over the three remaining choices is at most the row average $D_i$. Use upper bounds throughout in the correlation arguments, including when a common witness covers several boxes.

Add $z\ge0$, $j-c\ge0$ and the permutation average of the Gram matrix of
$$
 F-A_{ij}F,\quad F_{ikl}+F_{jkl},\quad F_i+F_j,\quad F_k+F_l,\quad
 F_{kl},\quad F_{ik}+F_{il}+F_{jk}+F_{jl}.
$$
Every term after the first omits $i$ or $j$, hence is orthogonal to $A_{ij}F$. The first diagonal entry is $j-z$. The remaining entries follow by nesting conditional projections and permutation averages. All twelve matrices appear in the function **square_form**.

If (1) fails, the following expression is positive,
$$
 10^{22}\big[\mu(j-c)+3\alpha z-(4j-7c+3t)\big].
$$
To it add the quadratic forms of the [stored integer rows](data/wilson_shared_squares.json) in the twelve matrices. Also add $(0.91j-c)$ times the positive part of the current coefficient of $c$. Indeed the basic pair bound gives $H_p^2\succeq(1-3C)H_p$ by expanding the square. The kernel consists of constants by equivalence to product Haar. Thus $4(j-c)\ge(1-3C)j\ge0.36j$.

Write $l_\xi$ for the resulting coefficients. Since every normalized average has absolute value at most one, put
$$
 b_*=l_j+\sum_{\xi\in\{b,c,r,s,t,d,e,v,w,z\}} |l_\xi|,\qquad
 M=-(b_*+l_a)I-l_{S_a}K-\operatorname{diag}(l_{D_a}D_i+l_{Q_a}Q_i^{\rm corr}).
$$
The verifier checks $b_*<0$ and all leading minors of $M$ strictly positive over the rationals. The putatively positive sum is bounded above by $b_*(1-a)-x^\top Mx/4<0$ since $0\le a=x^\top x/4\le1$. This contradiction proves (1). The 39 sets of integer rows cover 8855 boxes by comparison of their parameter bounds. The replay uses no numerical optimizer.


## 3. Tree inequalities with integer weights

Fix a root link $i=(0,e_1)$. Choose vertices inducing a tree containing $0$ and excluding $e_1$, and take its edge boundary $J$ apart from $i$. The [gauge argument and formulas (S3)–(S5)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/cuts.md) imply, for invariant $g$,
$$
             \sum_{j\in J} w_j\|A_{ij}g\|^2\ge\|P_i g\|^2               \tag{2}
$$
under the following matrix test. Set $c_{jk}=C$ for cofacial links and zero otherwise, $d_j=1-c_{ij}^2$, $M_{jj}=d_j$, $M_{jk}=-c_{jk}-c_{ij}c_{ik}$ for $j\ne k$. The test is $M-\operatorname{diag}(d_j/w_j)\succeq0$. For each of 513 [stored trees](data/wilson_shared_packets.json) check the geometry and a positive integer vector $p$ with $Mp>0$, then set
$$
             w_j=10^{-9}\lceil 10^9 d_j p_j/(Mp)_j\rceil.
$$
After congruence by $\operatorname{diag}(p)$ the tested matrix is symmetric and diagonally dominant with nonnegative diagonal, by its nonpositive off-diagonals and nonnegative row sums. This proves the test directly.

Average each inequality over the independent coordinate reflections fixing the unoriented root, with translation as needed. These reflections preserve the three winding bits. There are 80 orbits of the other links. Round the per-link charges up to multiples of $10^{-9}$ after dividing by the orbit sizes. Allow a transverse exchange as a **separate** tree inequality, valid by the geometry of (2) even when the particular flux does not have this symmetry. The verifier sums nonnegative combinations of these inequalities in units of $10^{-10}$, compares every charge to the available coefficient and returns their total credit $\Lambda$.

Sum (1) over faces. Each link is on four faces and each ordered cofacial pair occurs once. Noncofacial products equal $A_{ij}$. With budget $\alpha$ per cofacial link and 1 otherwise, (2) gives credit $0.7035636697$ at each root, so that
$$
 H^2\succeq(4\mu-3+0.7035636697)H,\qquad
 H\succeq\gamma I,\quad\gamma=0.647
$$
on centered invariant functions. The last step uses the kernel as in §2.

## 4. Pay for a face and its cuts together

Fix a sector with $r$ odd axes. For the weights of §1 write $Y_i$ and $W_{ij}$ for the masses touching $i$ and touching both $i,j$, respectively. Let $y$ be the root bound in [the shared-site record](data/wilson_shared_sites.json). Set $\delta_i=1-Y_i/y$, $d_{ij}=1-W_{ij}/y$. For $F=Hg$, support and Cauchy give
$$
 \langle F,D_fF\rangle\le\sum_k w(k)\left\|\sum_{i:k_i>0}P_i g\right\|^2 .
$$
Indeed $P_i$ annihilates the centered feature when $k_i=0$. Subtract this right side from $y(1-s)\|F\|^2$ and divide by $y$. With $X_i=\|P_i g\|^2$ and $A^g_{ij}=\|A_{ij}g\|^2$ the difference is
$$
 \sum_i(\delta_i-s)X_i+
 \sum_{i\ne j}(d_{ij}-s)\operatorname{Re}\langle P_i g,P_jg\rangle .       \tag{3}
$$
We use $s=0$ and a second value $s_r$ in each row below.

In one face the four corners have the same coefficient $c$ by translation and independent reflection. Let $o$ denote the opposite coefficient for the orientation of the root. For $r=0,3$ both opposite coefficients are equal. Choose a common face parameter $h\ge s$ and use (1) at weight $h-s$. For a residual pair with coefficient $z=d_{ij}-h$ use [the signed angle inequality](WILSON_MARKED_PAIRS.md#4-a-sector-comparison-using-continuity-of-each-walk-at-its-endpoints)
$$
 z\operatorname{Re}\langle P_i g,P_jg\rangle\ \ge\
 (z+C|z|)A^g_{ij}-(C|z|/2)(X_i+X_j).
$$
Thus in the ordered row rooted at $i$, each cofacial pair has available coefficient
$$
                \alpha(h-s)+d_{ij}-h+C|d_{ij}-h|                          \tag{4}
$$
for $A^g_{ij}$. Other pairs have at least $\underline d_{ij}-s$ from the site computation. The coefficient of $-X_i$ is at most
$$
 K=s-\delta+2\sum_{\ell=1,2}
 [(1-\mu)(h_\ell-s)+C(2|c_\ell-h_\ell|+|o_\ell-h_\ell|)].                \tag{5}
$$
There are two faces per transverse direction $\ell$. Here $\delta$ is the following lower bound for $\delta_i$.

With root in the first direction split the possible fluxes according to whether the two transverse bits agree. In each group let $Y^+$ be the largest one-mark **directed** upper sum from the site record plus its long-word allowance. Put $\delta_0=\max(0,1-Y^+/y)$. This is safe even if the neutral centering deduction is omitted from $Y^+$. Every occupied root continues at both endpoints along distinct other links. The straight continuation coefficient $d_{\rm st}$ is the same at both ends. The five possible partners at each end give
$$
 Y_i/y\le(1-d_{\rm st})+2(1-c_1)+2(1-c_2),\qquad
 \delta=\max(\delta_0,2(c_1+c_2)+\underline d_{\rm st}-4).                 \tag{6}
$$

### Why a vertex calculation suffices

The lower endpoints in units of $10^{-8}$ are as follows. In the neutral sector the upper endpoints for $c,o$ are $0.91679887,0.93269425$ by disjoint collections. Else use 1 for each.

| $r$ | Corner | Opposite | Straight | $s_r$ | Vertices |
|---:|---:|---:|---:|---:|---:|
| 0 | 61826386 | 71931333 | 70749620 | 0.61 | 6 |
| 1 | 55071375 | 68730693 | 48270916 | 0.47 | 36 |
| 2 | 44727151 | 61868114 | 43525805 | 0.42 | 36 |
| 3 | 40145193 | 57923113 | 39258438 | 0.39 | 6 |

For $r=0,3$ the two transverse pairs $(c_\ell,o_\ell)$ coincide. Split the corner interval at the kink of (6), if present. At each rectangle vertex take $h=\min(c,o)$, and interpolate $h$ using the same vertex weights as the point, for example the product of the linear weights on the two intervals. This gives the same $h$ from all roots of a face because all axes are equivalent in that sector.

For $r=1,2$ take $h=\min(c,t_r)$ with $t_1=0.80,t_2=0.77$. This rule is independent of which opposite orientation the root uses. Split each corner interval at $t_r$. When the transverse bits agree impose $c_1=c_2,o_1=o_2$ and split once more at the kink of (6). Otherwise split the resulting corner rectangles along $c_1+c_2=(4+\delta_0-\underline d_{\rm st})/2$. The vertices come from the grid and its intersections with this line. Take all endpoint choices in the two opposite intervals. One can order $c_1\le c_2$ when testing vertices by simultaneously exchanging the two transverse positions and the charges in (2). This uses both tree columns.

To justify interpolation, fix the actual $g$ and root. After distributing the two diagonal halves of each signed pair symmetrically between its two ordered rows, the residual in this row is
$$
               z A^g_{ij}-C|z|(X_i-A^g_{ij}).
$$
It is concave in $z$ because $A^g_{ij}\le X_i$. The rest of the row lower bound is affine in the corner, opposite, common face and slack parameters, with (6) affine on each piece. Thus a lower bound valid for all $g$ at all vertices holds by convex combination for the interior. The vertex certificates may choose **different** tree combinations. This argument keeps the signed diagonal loss and the corresponding pair credit together.

At each of the 84 vertices and both shifts, the integer replay verifies positive budgets, applies (2) to those budgets, and computes $K-\Lambda$. Write $J_0,J_1$ for the row maxima at zero and $s_r$. Then (3) is at least $-J_a\langle g,Hg\rangle$ for $a=0,1$ respectively. On the centered invariant space this proves
$$
 0\preceq D_f\preceq y(I+J_0H^{-1}),\qquad
 D_f\preceq y((1-s_r)I+J_1H^{-1}),\qquad \|D_f\|\le v=y(1+J_0/\gamma).   \tag{7}
$$

| $r$ | $10^8 y$ | $J_0$ up | $J_1$ up | $10^8 v$ up |
|---:|---:|---:|---:|---:|
| 0 | 9895636 | 0.337879 | 0.863099 | 15063373 |
| 1 | 5586928 | 0.505825 | 0.903963 | 9954790 |
| 2 | 3965091 | 0.617386 | 0.972677 | 7748694 |
| 3 | 3348374 | 0.581456 | 0.929455 | 6357541 |

The next step uses the unrounded rational losses in the record.


## 5. The angular part of the trace

Put $w_4(h)=(1-h/4)_+^2$. Use [the inverse-eigenvalue argument](WILSON_820_REPLAY.md#2-work-on-the-inverse-eigenvalue-axis) on both inequalities in (7). If $e$ is a unit eigenvector at $v/x$ then $x\ge1$ and
$$
 \left\langle\frac{(1+J_0/\gamma)H}{dH+k}\right\rangle_e\le x,
 \quad (d,k)=(1,J_0),(1-s_r,J_1).
$$
The rational comparison of the supporting lines with $x^{-3}$ uses 146, 120, 119 and 111 lines respectively in the four sectors by type. It yields
$$
 \operatorname{Tr}D_f^4\le v^3\big[a_0\operatorname{Tr}D_f+
                                 a_1\operatorname{Tr}(D_f w_4(H))\big],
 \quad a_1=(1-a_0)/(1-\gamma/4)^2,                                     \tag{8}
$$
where $10^8a_0$ is $6393986,7734089,7563324,8841083$ respectively. This step uses a $D_f$ eigenbasis only.

### Local angular estimates

The [angular replay](scripts/wilson_shared_readout.py) repeats [the deleted-face argument and equations (2)–(7)](WILSON_ANGULAR_TRANSFER.md#2-delete-the-four-faces-at-one-link) with
$$
 \alpha_{\rm ang}=0.104732,\quad \beta_{\rm ang}=0.109825,\quad
 \mu_1=0.508,\quad\nu=0.190,\quad \sigma^2=0.535 .
$$
Here $\mu_1,\nu$ bound $c_1(3B),c_2(3B)$ and $\sigma^2$ bounds the three-dimensional projected variance from below. In the notation of that argument the first 32 coefficients of $Z^2(A'-0.795B_*')$ are positive and the constant alone exceeds the tail bound $4\cdot3000^3(12/64)^{32}$, with $16B^2<12$. This proves the needed monotonicity up to the larger endpoint. All 4096 occupied patterns give fundamental ratios below $0.795$, from $0.292254$ for empty neighbors to $0.792013$ for full occupancy, with upward rounding. For degree at least two use $0.380$ by the higher-mode Bessel bound. The support estimate (7) of that argument may retain the weaker gap $0.630$. A universal price $0.795$ follows from $w_4(h)\le(1-h/m)^2$ on $h\ge0$ for support size $m\ge4$ and Cauchy on the $m$ conditional expectations.

### The lone elementary square

Use [the one-link comparison](WILSON_MK_STRONG.md#4-the-elementary-plaquette-at-b), the [uniform interval version](WILSON_WINDOW_THERMAL.md#6-the-starting-trace-and-the-clocks-used-here) and [the three-staple moment](WILSON_VISIT_BOUND.md#5-a-self-consistent-field-estimate). The exterior length is $r'\le3b$ and $t$ is the real coordinate of the remaining path in the exterior frame. For each of five coupling intervals of width $0.003$ from $0.820$ to $0.835$, the unnormalized one-link integrand in that comparison is bounded by
$$
  0.001+\frac{(r')^2}{1+(r')^2/14}\left(0.008+t^2/4\right).
$$
The two Bessel series use terms 0 through 20 with error at most $2\cdot 12^{21}/(4^{21}21!22!)$ on squared arguments through 12. The cell counts in order are $6951,6968,6992,7015,7036$. The three-staple squared field has mean at most $3.01420102$, the deleted normalizer is at least $0.94567671$ and the pair residual before the field saving is at most $0.13616059$. The resulting single and joint projection bounds are $D_1\le0.18927864$, $D_2\le0.06580339$. With full precision before rounding,
$$
 R_\square=\big((1+3C)D_1+3(1-C)D_2\big)/4\le0.11559577 .
$$
This contributes at most $375u^4 R_\square$ to the second trace in (8) in the neutral sector. The normalization uses $x^4 L(u)/\lambda_0\le u^4$ throughout the interval.

### Sharing the base cost between two positive comparisons

For the remaining features let $n=\sum k_i$. Use the nonnegative base price
$$
                      p_n=0.093+0.00095 n
$$
through degree 120. If $R(k)$ is a valid angular price, use $R(k)\le p_n+(R(k)-p_n)_+$. Pay the first part using the shared-site upper bound and the rest using the independent-word comparison of [the visit calculation](WILSON_VISIT_BOUND.md#2-positive-loop-weights). Both dominate the scaled feature mass degree by degree. This split needs no inequality comparing their respective **numerical sums**.

For the constant part take the shared upper $Z(0)$ plus its long-word allowance, deducting $1+375u^4Q$ in the neutral sector. For the slope take 375 times the precentering degree entry, deducting $1500u^4Q$ there. The degree entry omits collections containing a word longer than 180. None of those can contribute at $n\le120$. Excess positive charges in these bounds above the cutoff cause no problem.

For $5\le n\le12$, charge the positive part of the price excess on each of 230791 short cases after grouping. For $13\le n\le120$ use the [affine angular bounds](WILSON_ANGULAR_TRANSFER.md#longer-collections) $a+b'C_{\rm ord}/n+d'E_{\rm ord}/(2n)$ for ordered cofacial and repeated-edge marks. Replace $a$ by $(a-p_n)_+$ and keep the other two nonnegative terms. The floats in choosing a triple only select among checked upper bounds. The actual sums use the [ordered-mark identities](WILSON_ANGULAR_TRANSFER.md#4-computing-ordered-marks-without-subtracting-unrelated-bounds). Finally use $0.795$ for all degrees above 120. The independent series tail here subtracts the low degrees of **that very same upper series** from its total after removing the empty collection and elementary squares.

## 6. Summation, propagation and checks

Let $X,R$ denote upper bounds for the two traces of (8) including the elementary term, and $T$ the bound for $a_0 X+a_1 R$. The quantities below are per sector, rounded up in units $10^{-8}$. The evaluation of $T$ uses interval values before display rounding.

| $r$ | Multiplicity | $10^8 X$ | $10^8 R$ | $10^8 T$ |
|---:|---:|---:|---:|---:|
| 0 | 1 | 252689054 | 52942724 | 86685120 |
| 1 | 3 | 59595049 | 16369181 | 26103324 |
| 2 | 3 | 33693299 | 10978579 | 16990864 |
| 3 | 1 | 25545746 | 9113133 | 14081303 |

Using the upward $v$ of (7),
$$
 U(4;5,5,5)\le\sum_r\binom3r T_r v_r^3/V^4\le0.00267929.
$$
Use the [integer-period comparison](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side) and [earlier-trace credit with clipping](WILSON_820_REPLAY.md#4-independent-clock-calculation) at ratio 1.55 and offset 110. At time 1800 and side 3600 the resulting binary parameter satisfies $z_{1800}\ge282.40238059$. With $g=0.15522095$,
$$
 z_{1800}/1800-3.003/1799\ge g,\qquad 1800g>15.
$$
The tail induction gives $U(t;\mathbf M)\le e^{-gt}$ for all integers $t\ge1800$, $5\le M_i\le2t$. At fixed sides let $t$ tend to infinity. Positivity gives §1. The [periodic vacuum argument, §12](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/growth.md#12-the-periodic-vacuum-and-the-os-gap) applies with this $g$ and the increased starting time. Reducing a longest side by one has summable error for each bounded local observable. The common periodic limit inherits the gap on the cyclic space reconstructed by time reflection.

### Reproduction

Run from the repository root with C++17 and Python with python-flint. Keep Python assertions enabled.

    python3 -B scripts/wilson_shared_transfer.py --bits 192 > /tmp/wilson-shared-192.json
    python3 -B scripts/wilson_shared_transfer.py --bits 320 > /tmp/wilson-shared-320.json
    cmp data/wilson_shared_transfer.json /tmp/wilson-shared-192.json
    cmp /tmp/wilson-shared-192.json /tmp/wilson-shared-320.json
    lake build UnifiedTheory.Audit.WilsonSharedTransfer
    lake env lean scripts/CheckWilsonSharedTransfer.lean

The replay recompiles the walk counter, checks the shared-site record and verifies both witness files. The earlier interval $[0,0.820]$ is read from [its separate certificate](data/wilson_marked_pairs.json) and can be regenerated with [its verifier](scripts/wilson_marked_pairs.py). The [20 Lean statements](scripts/CheckWilsonSharedTransfer.lean) cover finite counting, interpolation, arithmetic and order implications. They do not certify the Wilson integrals, implementation of the interval calculations or the continuum limit.

