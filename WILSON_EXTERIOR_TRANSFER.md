# The ordinary Wilson lattice gap through 0.842

25 December 2026 AST · Proof for review · [Exterior moments](WILSON_EXTERIOR_MOMENTS.md) · [Two-arc counting](WILSON_QUADRATIC_VISITS.md) · [Replay](scripts/wilson_exterior_transfer.py) · [Record](data/wilson_exterior_transfer.json)

## 1. Claim and scope

Consider the four-dimensional isotropic $SU(2)$ Wilson lattice measure with density proportional to $\prod_p\exp(b\operatorname{Tr}U_p/2)$ against probability Haar. Write $T$ for the positive time transfer, with eigenvalues $\lambda_0\ge\lambda_1\ge\cdots$ including the electric sectors. On periodic spatial rectangles with integer sides $M_i$ the claim is
$$
 \boxed{0\le b\le0.842,\quad\min_i M_i\ge5
   \quad\Longrightarrow\quad \lambda_1/\lambda_0\le e^{-0.05003486}.}
$$
Local connected time correlations in periodic vacuum limits obey the corresponding exponential rate in lattice units. Stronger rates on smaller coupling intervals, including $0.15522095$ through $0.835$, remain available. A construction of a nontrivial continuum theory and a gap on the physical scale are open.

This proof extends [the shared-site calculation](WILSON_SHARED_TRANSFER.md). Its notation and analytical inputs carry over. Here are the changes, the quantitative checks and the assembly. Use the previous fourth-trace upper bound $0.00267929$ for $0\le b\le0.835$ on the $5^3$ spatial torus. In the rest of the argument take $0.835\le b\le B=0.842$.

## 2. One common positive majorant

Write $x=c_1(b)$ and $u=c_1(B)$, $c_j(z)=I_{j+1}(z)/I_1(z)$, with
$$
 0.204544898<u<0.204544899,\qquad c_2(4B)<c=0.281045 .
$$
Use the centered transfer in the magnetic law, multiplied by $L(u)/\lambda_0$, and denote its compression to sector $f$ by $D_f$. The [Rayleigh estimate](WILSON_SWARM_SECTORS.md#2-interpreting-the-path-input) gives $\lambda_0\ge L(x)=1+1500x^6+246000x^{12}$. With $V=1.11117531<L(u)$, interlacing gives
$$
 U(4;5,5,5)=\sum_{j>0}(\lambda_j/\lambda_0)^4
 \le V^{-4}\sum_f\operatorname{Tr}D_f^4 .
$$
The same transfer and time convention is used in the propagation step.

In [the path expansion](WILSON_SHARED_SITES.md#1-the-quantity-to-bound) retain $\rho=17/25$ and $q=1.009$. The edge check at degree two passes on 256 cells. At degrees $k\ge3$ use $(B/(4u))^k\le(1.04q)^k$. The [vertex argument](WILSON_VISIT_BOUND.md#2-positive-loop-weights) only needs $1.04^3(3/4)<1$, $1.04(3/5)<1$, and $2q^2/3<\rho$. In particular the larger allowance stays confined to vertices having at least six incident strand ends.

For a word of length $n$ let $m$ count repeat visits within the word and let $h$ count distinct vertices shared with later words. Use the same single-use edge classes $k$ and the same private-edge lower bound $p(h)$ as in [the earlier construction](WILSON_SHARED_SITES.md#2-a-single-weight-valid-for-all-choices-of-marks). Set $F_p=1+3c^p$. At $h\ge1$ use $g(h)=\rho^h F_{p(h)}$ except that at $n=4,h=1$ use $1.15\rho$. Put $T(h)=\max_{j\ge h}g(j)$ over possible overlaps for $h\ge1$. Use the following prices when $h=0$.

| Class | $T(0)$ |
|---|---:|
| Elementary square | $Q=1.10359$ |
| $0$ | $4$ |
| $1$ | $\max(F_1,4\rho^2)$ |
| $-2$ | $\max(1.10661,4\rho^3)$ |
| $2$ | $1.10661$ |
| $3$ | $1.02997$ |

At $h=0$ the remaining squared traces ignore every link touching a vertex of this word. Hence the [weighted magnetic estimates](WILSON_EXTERIOR_MOMENTS.md) apply. At $h=1$ on a square the remaining words still avoid the four edges, which suffices for the conditional $1.15$ bound. The integer replay checks $T(0)\ge T(1)$ for all classes used.

Use the minimum over integration orders of the product of $u^n\rho^mT(h)$, with the same tail convention above length 180. This choice bounds each integrated strand term whichever support indicators will later be used. In particular every factor for words above length 180 is paid first using the unconditional bound. Delete the empty collection, and on a lone elementary square subtract $4u^6$ per square for centering. As in the earlier proof the change from $x$ to $u$ for the scaled transfer follows from
$$
 4-\frac{8u^2}{Q-4u^2}-9000u^6-12\cdot246000u^{12}>0.
$$
The support comparison and the angular base price can therefore use the same endpoint weights.

## 3. Counting and magnetic estimates

Use the [translation and tail recursion](WILSON_SHARED_SITES.md#3-the-average-cost-of-one-more-word). In its affine envelope at length $n\ge13$, replace the independent class-three coefficient by $1.02997$ and use the table above in every other class. Each attainable repeat count is tested. For log mass $\ell$ and long-word tail $t$, round $\exp(\ell+t)$ up to an integer by interval arithmetic for the long-word allowance. The series through 20 words has remainder at most $72176\cdot10^{-18}$. The allowance for collections with a word over length 180 is at most $5304738975267\cdot10^{-18}$.

Use [the new two-arc bounds](WILSON_QUADRATIC_VISITS.md) before taking the one-mark or two-mark convolutions, including in the independent angular series. The quadratic table alone improves 153557 entries after the other tables. The following entries are in units of $10^{-8}$ per sector with $r$ odd axes. The first two columns of counts need the separate long-word allowance. The root column includes it and the centering correction.

| $r$ | $Z(0)$ | $Z(4)$ | $y_r$ |
|---:|---:|---:|---:|
| 0 | 364524571 | 356565840 | 10253783 |
| 1 | 62002828 | 57441020 | 5976886 |
| 2 | 35503319 | 31983258 | 4318038 |
| 3 | 27140042 | 24039371 | 3674211 |

The [square certificate](data/wilson_exterior_squares.json) uses [the magnetic face calculation](WILSON_SHARED_TRANSFER.md#2-a-magnetic-square-inequality) with
$$
 C=0.206006,\qquad \mu=0.735,\qquad\alpha=0.510.
$$
The pair field grid extends through $4B$ and the exterior grid in steps of $130/1024$ extends through $3B$. All 8855 sorted boxes are bounded by one of 49 rational dual tests. The resulting operator inequality is
$$
 H_p^2\succeq\mu H_p+\alpha\sum_{i\ne j\in p} A_{ij}.
$$
The [integer cut packets](data/wilson_exterior_packets.json) provide 521 templates, with transverse permutations available separately. The heat credit is $0.6767290133$ so that $4\mu-3+0.6767290133\ge\gamma=0.616$ on the centered invariant space. Here $H$ denotes the sum of single-link conditional centering projections.

For clarity, apply [the signed square and tree inequalities](WILSON_SHARED_TRANSFER.md#4-pay-for-a-face-and-its-cuts-together) with corner targets $0.80,0.77$ for one and two odd axes respectively. Use $h=\min(c_{\rm corner},o_{\rm opposite})$ for zero and three odd axes. The neutral upper endpoints on the corner and opposite coefficients from disjoint words are $0.92011558,0.93555704$. The replay checks the vertex inequalities at both shifts for all 92 vertices, using exact budgets. It gives
$$
 0\preceq D_f\preceq y_r(I+J_0H^{-1}),\qquad
 D_f\preceq y_r((1-s_r)I+J_1H^{-1}),\qquad
 \|D_f\|\le v_r=y_r(1+J_0/\gamma).
$$

| $r$ | $s_r$ | $J_0$ up | $J_1$ up | $10^8 v_r$ up | $10^8 a_0$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 0.680 | 0.353224 | 0.886515 | 16133456 | 4128747 |
| 1 | 0.609 | 0.452398 | 0.913277 | 10366385 | 4603127 |
| 2 | 0.612 | 0.547443 | 1.050022 | 8155503 | 4133998 |
| 3 | 0.595 | 0.429236 | 0.924188 | 6234444 | 5333512 |

The last two columns use the full rational $J$ values. The [inverse-eigenvalue calculation](WILSON_820_REPLAY.md#2-work-on-the-inverse-eigenvalue-axis) checks 172, 150, 169 and 147 supporting lines. For $w(h)=(1-h/4)_+^2$ the resulting estimate is
$$
 \operatorname{Tr}D_f^4\le v_r^3\left(a_0\operatorname{Tr}D_f+
     \frac{1-a_0}{(1-\gamma/4)^2}\operatorname{Tr}(D_fw(H))\right).
$$

## 4. Angular trace and volume propagation

Use [the deleted-face angular argument](WILSON_ANGULAR_TRANSFER.md#2-delete-the-four-faces-at-one-link) with coefficients $0.105680$ and $0.110841$ for the upper and lower radial functions, respectively. Use $0.510665,0.191348$ as upper bounds on $c_1(3B),c_2(3B)$ and $0.535$ for the projected variance lower bound. The coefficient and tail test on $[0,12]$ passes for cap $0.795350$. For the fundamental mode the 4096 pattern prices range from $0.298840$ to $0.795303$. Use $0.385689$ for the higher modes.

In the [support-price inequality](WILSON_ANGULAR_TRANSFER.md#3-two-conditional-averages-and-the-spectral-weight), take $\gamma=0.616$ throughout. In particular for a shift $q/100$ at support size $m$ the square factor is
$$
 \frac{(4000-616)^2}{16(10(100-q)m-616)^2}.
$$
This adjustment matters because the earlier auxiliary value $0.630$ exceeds the present magnetic bound. Keep [the same split base price](WILSON_SHARED_TRANSFER.md#sharing-the-base-cost-between-two-positive-comparisons) $0.093+0.00095n$ through degree 120, with the recalculated shared-site and independent sums. The short angular enumeration has 230791 cases. All charges for degree above 120 use the cap.

For a lone square the earlier [centered residual calculation](WILSON_VISIT_BOUND.md) uses the unweighted field iteration. The single-link angular cell test on the three intervals with endpoints $0.835,0.838,0.841,0.842$ needs 7060, 7084 and 6806 cells respectively. The three-staple mean squared field is at most $3.08324906$, the full normalizer at least $0.94401782$ and the raw pair residual at most $0.14141218$. The one- and two-link residual bounds are $0.19327674,0.06876719$, so the combination with coefficients $(1+3C)/4,3(1-C)/4$ is at most $0.11913187$. This enters the neutral angular trace with multiplier $375u^4$.

The following upper bounds use units $10^{-8}$. The parenthesis in the last trace inequality in §3 is called the effective trace. Its entries use the enclosures before the displayed rounding of the two traces.

| $r$ | Multiplicity | Trace | Angular trace | Effective trace |
|---:|---:|---:|---:|---:|
| 0 | 1 | 253539517 | 54064095 | 82887687 |
| 1 | 3 | 62003359 | 16663036 | 25064041 |
| 2 | 3 | 35503850 | 11076052 | 16303456 |
| 3 | 1 | 27140573 | 9168656 | 13574764 |

With the upper $v_r$ and the common lower $V$ this gives
$$
 U(4;5,5,5)\ \le\
 \frac{82887687\cdot16133456^3+3\cdot25064041\cdot10366385^3+
  3\cdot16303456\cdot8155503^3+13574764\cdot6234444^3}{111117531^4}
 \le 0.00302825 .
$$
This upper also covers the earlier coupling interval. Apply [integer period propagation](WILSON_SWARM_BRIDGE.md) with the [earlier-trace credits](WILSON_820_REPLAY.md). The replay uses ratio $155/100$, offset $110$, 134 credit steps and 74 clipping checks. It gives negative log excited trace at least $93.06742357$ at time 1800 and side 3600. The terminal induction applies since
$$
 \frac{93.06742357}{1800}-\frac{3.003}{1799}\ge0.05003486,\qquad
 1800\cdot0.05003486>15 .
$$
The same [passage to periodic vacuum limits](WILSON_SHARED_TRANSFER.md#6-summation-propagation-and-checks) uses the uniform transfer bound and local connected correlators. All numerical lengths are in lattice units.

## 5. Reproduction and scope of verification

Run from the repository root with Python, python-flint, the sibling calculation tree and a C++17 compiler.

```sh
python3 -B scripts/wilson_exterior_transfer.py --both
```

The program generates the arc counts, verifies the two integer witness files, reconstructs both traces and runs the propagation inequalities. It checks the entire JSON result against the saved record. The two Arb precisions use the same generated integer tables and do not constitute independent proofs. The old 0.835 verifier was also rerun after generalizing the common routines. The [Lean file](UnifiedTheory/Audit/WilsonQuadraticVisits.lean) handles specified algebraic steps given their hypotheses. The transfer representation, conditional integration, analytic estimates, compiled enumeration, and induction on periods remain mathematical or executable inputs outside that formalization.

