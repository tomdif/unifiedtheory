# Counting repeated visits in the Wilson transfer estimate

23 December 2026 · Research proof for review · [Integer recurrence](scripts/wilson_visit_bound.cpp) · [Counts](data/wilson_visit_counts.txt) · [Interval calculation](scripts/wilson_visit_bound.py) · [Record](data/wilson_visit_bound.json)

The [two-mark argument](WILSON_MARKED_PAIRS.md) now replaces the remaining sector determinant inputs and extends the interval through $0.82165$. The calculation below is retained as a comparison and for its walk and derivative lemmas.

## 1. Conditional lattice theorem

Consider periodic four-dimensional isotropic $SU(2)$ with plaquette factor $\exp(b\operatorname{Tr}U_p/2)$. Let $K$ be its time transfer, $U(t;\mathbf M)=\sum_{j>0}(\lambda_j/\lambda_0)^t$ on spatial sides $\mathbf M$, in all electric sectors. Write $U_b=U(4;5,5,5)$.

**Assumptions.** Keep the [sector operator inequalities, heat gap, normalization and local feature estimates through $B=0.820$](WILSON_820_REPLAY.md#1-what-is-checked), including the [numerical qualifications](WILSON_SWARM_820.md#4-what-the-optional-path-replay-changes). In particular we still require the operator bounds obtained from the old edge, pair and cut calculations in each sector. The new trace calculation does not use their mixed-precision determinants, but this theorem still depends on those calculations through the operator bounds. We use the [support multipliers](WILSON_MK_STRONG.md#5-an-improved-support-bound), [one- and two-link bounds](WILSON_WINDOW_THERMAL.md#6-the-starting-trace-and-the-clocks-used-here) and the previous bound $U_b\le0.00225415$ below $0.813$. The general fixed-volume transfer, character, reflection and rectangle arguments are analytic inputs throughout.

Under these assumptions the bounds below hold uniformly from zero through each upper endpoint on **every periodic spatial rectangle with sides at least five**. The gap is in lattice ticks.

| Upper $b$ | Upper $U_b$ | Lower $z_{1800}$ | Lower gap |
|---:|---:|---:|---:|
| 0.82000 | 0.00242358 | 389.99200057 | 0.21499296 |
| 0.82050 | 0.00270293 | 271.91207264 | 0.14939300 |
| 0.82090 | 0.00296692 | 136.43788393 | 0.07412956 |
| 0.82100 | 0.00303813 | 84.62338119 | 0.04534372 |
| **0.82105** | **0.00307457** | **39.75309233** | **0.02041579** |

At $B$ alone we obtain $U_B\le0.00241515$. This improves the [previous conditional estimate](WILSON_WINDOW_THERMAL.md#7-uniform-lattice-gaps-from-the-five-trace-bounds). A fixed interval of bare couplings cannot establish a gap along a continuum trajectory with $b\to\infty$.

## 2. Positive loop weights

Use the [Haar projection and pairing formula](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md) on the spatial $5^3$ torus, with 375 links and 375 magnetic faces. The convolution has eigenvalues $\kappa_k=\prod_e c_{k_e}(b)$, $c_j(z)=I_{j+1}(z)/I_1(z)$, on invariant Haar features of link degrees $k_e$. The magnetic law is $\nu_a\propto e^{aS}$ with $S=\sum_p\operatorname{Tr} U_p/2$. We allow a different upper magnetic endpoint $a_*$ and upper kinetic endpoint $D$. Write $u=c_1(D)$.

For each sector, we bound the sum of $\kappa_k$ times squared Haar features integrated against $\nu_a$. The positive pairing bound routes labeled strands into cyclically nonbacktracking closed walks. Total strand degree $N=\sum k_e$ adds over walks. The seam parity $f\in(\mathbb Z/2)^3$ adds by XOR. Sum the upper activities on rooted, oriented walks of length $n$ with divisor $2n$, then exponentiate in this group algebra. The exponential counts unordered collections with the strand factorials and the correct symmetry for multiple traversals. This construction also bounds traces with any nonnegative multiplier depending on $(N,f)$ if applied before summing degrees.

For clarity, here are the precise local weights. Set $\rho=17/25$, $q=1.009$. For multiplicity $k=2$ the edge factor $(k+1)!c_k(b)/(2c_1(b))^k$ is at most $q^k$. The checker uses the three normalized Bessel series on 256 subintervals as in [the repeated-edge calculation](WILSON_STRONG_EXTENSION.md#2-lower-activity-for-repeated-traversals). At $k\ge3$ use $(D/(4u))^k\le(1.02q)^k$ and distribute the extra factor equally to the two endpoints. At a vertex with $2m$ incident ends this costs at most $1.02^m$, and only when $m\ge3$, because equal incident links cannot be paired. The vertex factor still satisfies
$$
  1.02^m\,2^m/(m+1)!\le (2/3)^{m-1}\qquad(m\ge3)
$$
by the first case and ratios. At $m=1,2$ the original factor suffices.

Order the loops. For a loop let $M=n-\#\{\text{distinct vertices}\}$, and let $H$ count distinct vertices also visited by later loops. Charge $q^2$ to each traversal with later use in another loop, $q$ to each traversal on a last multiply used edge, and one otherwise. The product pays the edge factors. At a vertex visited $j$ times here, the available exponent of $2/3$ is $j$ with a later loop and $j-1$ otherwise. In the second case the outgoing edge charges cost at most $q^{2(j-1)}$, since a repeated edge forces $j\ge2$. This gives $\rho^{M+H}$ since $2q^2/3\le\rho$. See also [the visit argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/memory/loops.md#1-visits-and-private-traversals).

Let $A$ be the single-use edges in this loop and let $k$ be the maximum number of those with no pair in a common plaquette, capped at three. Put $c=c_2(4a_*)$, $f_1=1+3c$, $R=1+3c^2$, $P=1+3c^3$. Apart from squares use the weight $u^n\rho^M F_k$.

| class | $0$ | $1$ | $2,\ |A|=2$ | $2,\ |A|>2$ | $3$ |
|---|---:|---:|---:|---:|---:|
| $F_k$ | $4$ | $\max(f_1,4\rho^2)$ | $\max(R,4\rho^3)$ | $R$ | $P$ |
| upper $|A|$ | 0 | 4 | 2 | 8 | unrestricted |

Indeed $p$ private noncofacial links integrate independently with a conditional squared fundamental trace bounded by $1+3c^p$. Losing one, two or three chosen links to later loops costs at least two, three or four shared vertices respectively. The graph has no triangles. If a private edge survives in class two after a loss, $\rho^2 f_1\le R$. If every single-use edge is lost and there were more than two, $4\rho^4<1$. Class three uses $\rho^2R,\rho^3 f_1,4\rho^4<1$. A square uses $Qu^4$. With any shared edge the factor after the sharing charge is below $1.1$. With four private edges use the previous $Q=1.12980$ at $B$ or the upper bound from [equation (6)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#4-integrating-private-edges) at the tilted endpoints.

**Nine-link lemma.** Any nine different edges in the spatial torus contain three pairwise noncofacial edges. In the graph of common plaquettes, fix a root link. Its 12 neighbors contain no clique of four, by direct enumeration, so every clique has size at most four by transitivity. In a counterexample the nonneighbors of the root must form a clique. Thus there are $4\le s\le8$ neighbors $T$ in the set. The checker exhausts these choices and discards every one containing an independent triple. None remaining is a clique, since adjoining the root would give a five-clique. Each outside link must meet some member of $T$ in the graph, or it makes an independent triple with two nonadjacent members. Enumerate their union of neighbors, exclude the root and its neighbors, and drop any link giving a triple with $T$. No clique of size $8-s$ remains. This proves the last finite entry of the table.

Every traversal of a repeated link starts at a repeated vertex and $j\le2(j-1)$ for $j\ge2$. Hence $|A|\ge n-2M$. For $13\le n\le180$ let
$$
  t_k=\rho^{\lceil(n-A_{\max,k})/2\rceil},\qquad
  d_n=\max_{k\ne3}\frac{(F_k-P)t_k}{1-t_k}.
$$
The script checks $0<d_n<P$. Then, in **every** class,
$$
              F_k\rho^M\le (P-d_n)\rho^M+d_n.                     \tag{1}
$$
This follows by moving $P\rho^M$ to the left and using $\rho^M\le t_k$ in each exceptional class. We therefore need two counts, weighted and unweighted, without classifying long walks individually.

## 3. Counting with a set of visited vertices

At each length through 12 enumerate the words literally, introducing new axes in positive canonical order. Restore factors $6,24,48$ for one, two or three used axes and 125 translations. This gives 321,295,500 rooted directed cycles. The parity on each axis equals its step count modulo two since the spatial period is odd. A second, unweighted integer recurrence on the $10^3$ cover checks the counts by length and number of odd axes. On this cover displacement $5f$ fixes the winding parity.

For the longer walks use the nonreversing random walk on directed arcs, with five equally probable successors. Prescribe the final arc ending at $0$ with direction $+e_1$. Start at the translate of that arc by $5f$. After $n$ transitions the event of ending at the prescribed arc gives the required cycle including the closing restriction. Count visits on the $5^3$ projection. Mark the endpoints of the initial arc seen, and charge $\rho$ for each repeated arrival during the first $n-2$ steps. On return, the last two arrivals are the tail and head already counted at the beginning. The charge is exactly $\rho^M$.

The state is a current lifted arc $x$ and seen set $S$ of size $r$ containing $D_x$, the projected endpoints of both current and prescribed arcs. For $t$ remaining charged steps followed by two ordinary transitions, bound the expected charge times the closing indicator by
$$
     A_{t,x,r}+\sum_{i\in S} B_{t,x,r,i},\qquad B_{t,x,r,i}=0\quad(i\in D_x).
$$
At $t=0$ take the exact two-transition closing probability. For one possible step to $x'$ with projected new head $v$, apply the following upper recursion.

* If $v\in D_x$ or $r=125$, take $\rho$ times the previous plane at $(x',r)$ on $S$.
* Otherwise take the previous plane at $(x',r+1)$ on $S\cup\{v\}$ as a formal affine expression. The coefficient of $v$ there vanishes. If $r>|D_x|$, add to the coefficient of $v$ the maximum, over sets containing $D_x\cup\{v\}$ of size $r$, of the hit expression minus the formal expression. This is a fixed part plus the $r-|D_x|-1$ largest free differences. If $r=|D_x|$ the hit branch is impossible.

This is an upper bound on both branches even when the adjustment is negative. Average the five expressions, moving mandatory contributions into the constant. A common shift of the free coefficients by $-m$ is exact when the constant increases by $(r-|D_x|)m$. Use the integer mean for this shift and take **ceilings** of all coefficients, including negative ones. The scale is $10^{15}$ and the final divisor at a step is $5\cdot25$. The eight signed transverse permutations fixing the terminal arc reduce the 6000 states to 1020. A successor plane is pulled back by the actual permutation of its vertices.

Two alternative constant upper bounds are available. First, multiply the unweighted return bound by $\rho^{(r+t-125)_+}$ since at most $125-r$ visits can be new. Second, the expectation with only $D_x$ seen bounds the expectation on every larger set by pointwise comparison. Use either constant instead of a plane when advantageous. Only the first bound is multiplied by the pigeonhole factor. At the initial state $r=|D_x|=2$ the output is a scalar. The script checks dominance against exact short weights separately for every winding parity, with equality through length seven.

### Rotating the starting point

Fix $2\le j\le n$ and $s=n-j+2$. Let $M_s$ count repeats within a window of $s$ cyclic vertices. Averaging over all $n$ starting positions gives
$$
               \overline{M_s}\le sM/n.
$$
Each distinct vertex occurs in at least $s$ windows. Choose the smallest $\tau\in\{3/25,\ldots,17/25\}$ with $\tau^s\ge\rho^n$. Convexity and monotonicity give
$$
            \rho^M\le\tau^{sM/n}\le\tau^{\overline{M_s}}
                         \le\overline{\tau^{M_s}}.                   \tag{2}
$$
Apply this after summing over all roots and directions of cycles in a winding class. Rotation preserves this family including multiplicities. For a particular window the first arc supplies two vertices and $s-2$ further transitions supply the others. Apply the same affine recursion with terminal value one, only the current arc mandatory and repeat factor $\tau$. Translation and rotation reduce the computation to one arc. Bound the last $j$ transitions by the maximum unweighted probability of ending on a prescribed arc in the lift, times the number of sectors in the class, or by the maximum on the original torus ignoring flux. The two maxima use respectively a rounded recurrence and folded exact integer counts. Take the least of these bounds over $j$ and the original closed-walk estimate.

Multiply probabilities by $750\cdot5^n$ before dividing by the class multiplicities $1,3,3,1$ to get per-sector bounds. This division uses signed coordinate symmetry of the exact summed quantities. Equation (2) need not hold for a single preferred root without the average.

## 4. Degree, trace, and the centered compression

For $n>180$ use $M\ge n-125$ and the squared trace bound four. In each sector an upper bound on the degree-weighted sum of omitted log activities is
$$
        T=\frac{1500(5u\rho)^{181}}{(1-5u\rho)\rho^{125}}.
$$
The mass is at most $T/181$. For later tests $(N-h)_+$, $0\le h\le13$, assign that upper mass degree 194. Indeed in a collection with a tail walk, the test is linear. With all other degrees fixed at $d$, the omitted integral is at most $T+(d-h)_+ T/181$, covered by $(194+d-h)T/181$. Replace tail factors one at a time. For a plain first moment the same convention overestimates harmlessly.

Let $Z_f$ be the exponential of the loop series in the group algebra at the chosen endpoints, and let $J_f$ be its degree-weighted version. For a sign transform of the log activities $\widehat L$ and log degrees $\widehat D$, the transforms are $e^{\widehat L}$ and $e^{\widehat L}\widehat D$. The implementation uses eight signs, with the factor $1/8$ in the inverse. Compute coefficients $z_{f,k}$ through degree 12 by direct convolution of the small log activities. The required upper sums are
$$
       E_{f,h}=J_f-hZ_f+\sum_{k<h}(h-k)z_{f,k}.                  \tag{3}
$$
All subtractions operate on the same positive majorant. In particular this is not a subtraction of a trace upper bound from an independent upper estimate.

For the compression at $B$, remove the empty feature and the fundamental-square mean discount $1500u^6$ from the neutral sector. Denote these four per-sector trace bounds by $X_r$, $r=$ number of odd axes. Reflection gives the vacuum lower bound $V=1.09551078\le L(u)=1+1500u^6+246000u^{12}$. For smaller $b$, the compression is scaled by $L(u)/\lambda_0(K_b)$. The [normalization argument](WILSON_SWARM_SECTORS.md#2-interpreting-the-path-input) applies since $x^N/L(x)$ for $N\ge4$ and $x^4(Q-4x^2)/L(x)$ increase up to $u$. We use $x=c_1(b)$ before passing to the endpoint.

The residual and operator estimates can use different positive loop bounds. For the residual the [allocated terms](WILSON_820_REPLAY.md#3-sector-arithmetic) all come from individual simple loops or collections of simple loops of total degree at most 12. Their weights $Q,R,P$ are unchanged in this enumeration and $M=0$ within each such loop. The centering discount is assigned only to the single square. Replace just the complementary mass by the new remainder at multiplier $0.53773$. The operator comparison is an independent inequality on the same centered compression, taken as input. With the tangent coefficients $c_0,c_1$ from that comparison, the effective trace bound is
$$
     C_r=c_0X_r+c_1\left[0.53773X_r-
                       \sum_i T_i(0.53773-R_i)_+\right],
$$
where $T_i,R_i$ are the allocated terms and residual multipliers. For $b=B$ the four rows give

| $r$ | $10^8 X_r$ up | $10^8 C_r$ up | $10^8 v_r$ up, operator input |
|---:|---:|---:|---:|
| 0 | 209671676 | 123849859 | 13041699 |
| 1 | 42593264 | 32447095 | 8413935 |
| 2 | 22379449 | 17197226 | 6309856 |
| 3 | 16970474 | 13048211 | 5521002 |

The sum $\sum_r m_r C_r v_r^3/V^4$ with multiplicities $m_r$ bounds $U_B$ by interlacing. On $[0.813,B]$ the neutral $10^8 C_0$ becomes 124397216. The elementary residual used here is proved next.

## 5. A self-consistent field estimate

For the ordinary magnetic law at $z\le d$, or that law with one face removed, let $\kappa$ be the maximum over links of the expected squared norm of the single-link conditional mean. It is at most $c_1(4d)^2$. In any link's field its up to four opposite parallel links are pairwise noncofacial. Condition on all other links, including the central link. The opposites are then independent, each appears by an isometry in just one staple, and the norms of their conditional means have squared expectations at most $\kappa$. Cauchy bounds each expected cross term above by $\kappa$. For field length $r$ this gives
$$
 \mathbb E r^2\le d^2(4+12\kappa).
$$
By the Bessel recurrence, for $0\le r\le4d$,
$$
 c_1(r)^2\le\frac{r^2}{(4+r^2/(6+r^2/8))^2}
       \le\frac{r^2}{16+\alpha r^2},\qquad \alpha=\frac8{6+2d^2}.
$$
The last function is increasing and concave in $r^2$. Thus if $k$ bounds $\kappa$ then so does
$$
   \min\{k,x/(16+\alpha x)\},\qquad x=d^2(4+12k).
$$
Iterate this 20 times with upper rounding. For the three staples remaining after omitting a face, their squared field has expectation at most $X=d^2(3+6k)$ in the deleted **or restored** law. At $d=B$ this gives $k\le0.21146041$, $X\le2.87031586$.

In the [magnetic pressure estimate](WILSON_MK_STRONG.md#magnetic-pressure) substitute this $X$ in each of 128 cells, retaining the previous derivative and denominator checks. This bounds the per-face pressure increments. In the [elementary residual estimate](WILSON_WINDOW_THERMAL.md#6-the-starting-trace-and-the-clocks-used-here) substitute $X$ in the restored exterior average only. With $a=3B$, $H(y)=y/(4+y/(6+y/8))^4$, the resulting bounds are
$$
 D_1\le \frac{0.001+\frac{X}{1+X/l}\left(0.008+w(1+3c_2(a)^3)/4\right)}{0.94913291},
 \qquad D_2\le0.12549976\frac{X H(a^2)}{c_1(a)^4}.
$$
Use $(l,w)=(16,0.218)$ at $B$ and $(14,0.25)$ over the interval. The single-link bounds are $0.16392829$ and $0.18091702$, the pair bound $0.05985671$. With $C=0.2008$ the combination $((1+3C)D_1+3(1-C)D_2)/4$ is bounded by $0.10154779$ and $0.10835347$ respectively, rounding after combination. This is the numerator of the elementary residual multiplier in §4.

## 6. Continuing beyond the operator endpoint

Use $K=M^{1/2}C M^{1/2}$ on invariant Haar space, $M=e^{bS}/Z_s(b)$ and convolution $C$ at $b$. For an orthonormal positive-eigenvalue basis $f_j$ set $\psi_j=C^{1/2}M^{1/2}f_j/\sqrt{\lambda_j}$. The [trace derivative and reflection argument](WILSON_MK_STRONG.md#2-a-differential-estimate-on-the-original-transfer) gives
$$
  (\log\lambda_j)'=\langle S\rangle_{f_j}-(\log Z_s)' +\langle C^{-1}C'\rangle_{\psi_j},
  \qquad \langle S\rangle_{f_0}\ge375c_1(B)
$$
for $B\le b\le D$, with $0\le C^{-1}C'\le N/b$ on the degree basis. Multiplicity is handled by the trace derivative and the top eigenvalue inequality almost everywhere. The factorial bound justifies the degree-weighted traces. The sum over all eigenvectors below uses that $C^{1/2}M^{1/2}$ has dense range at $b>0$.

Set $w=0.132$. Write $P_s,P_t$ for per-face upper pressure increments on $[D,D+w]$ and $[D,2D]$ respectively. Convexity of $\log Z_s$ bounds the increments on $[b,b+w]$ and $[b,2b]$ by these, using also its nonnegative derivative. Write $Y_r$ for the **uncentered** sector trace bound in §4 at kinetic endpoint $D$ and magnetic endpoint $D+w$, and $Y_2^{\rm tot}$ for the full ordinary [determinant bound](WILSON_MK_STRONG.md#convolution-traces) at $D,2D$ with constants $2.58,1.83$. This last determinant is a product of 125 explicit scalar modes, evaluated in Arb.

Let $a_r=v_r/V$. For an excited eigenvalue with $\lambda_j/\lambda_0\ge a_r$, Jensen and the two tilted traces bound its log-ratio derivative by
$$
 R_r=\frac{\log(Y_r/(Va_r))+375P_s}{w}-375c_1(B)
    +\frac{\log Y_2^{\rm tot}+375(P_t-\log Z_1(B))-2\log(Va_r)}
                {B\log(1/c_1(D))},\qquad Z_1(B)=2I_1(B)/B .
$$
Indeed $\lambda_0\ge V$ by the two-square reflection estimate for every $b\ge B$. The temporal term uses $C^{-1}C'\le-\log C/(B\log(1/c_1(D)))$ and $\langle C^{-1}\rangle_{\psi_j}=\langle M\rangle_{f_j}/\lambda_j$. At $B$ the sector ratios are at most $a_r$ by interlacing. Taking the last crossing of $a_r$ gives the bound $q_r=a_r\exp(R_r(D-B))$ in the whole interval.

Now take the excited mixture $p_j=\lambda_j^4/(\lambda_0^4 U_b)$ when $U_b\ge F>0$, and set $G_r=m_r q_r^3/(VF)$. By Jensen applied once to this mixture, its spatial contribution after ground subtraction is at most
$$
         A=\frac{375P_s+\log\sum_r G_rY_r}{w}-375c_1(B).
$$
For the temporal term we can use the linear degree cost directly. In each sector
$$
  \sum_{j\ {\rm in\ sector}}\lambda_j\langle(N-h)_+\rangle_{\psi_j}
   =\operatorname{Tr}_{\rm sector}(M C (N-h)_+).
$$
Include the vacuum here for an upper bound. Since $N\le h+(N-h)_+$ and the mixture weights sum to one, the corresponding contribution is at most
$$
             T_*=\min_{h=0,\ldots,13}\frac{h+\sum_r G_r E_{r,h}}{B},       \tag{4}
$$
where (3) now uses endpoints $D,D$. The ground temporal term is nonnegative. Thus $(\log U_b)'\le4(A+T_*)$ wherever $U_b\ge F$.

Start with $F=0.00241515$ at $B$. On each interval of length $25/10^6$ ending at $D$, increase the previous cap $F$ to $F\exp(4(A+T_*)25/10^6)$, rounding upward in units of $10^{-8}$. A dip below $F$ is harmless by the last-crossing argument. The sector ratios are recomputed from $B$ at each step. In the last of 42 steps the input is $0.00305628$, the degree cutoff is 10 and the two contributions are bounded by $27.16445890$ and $32.47445210$. The resulting cap is $0.00307457$. No monotonicity of the gap in $b$ is assumed.

For each displayed row apply the [short rectangle calculation](WILSON_820_REPLAY.md#4-independent-clock-calculation) with ratio 1.55, offset 110, terminal side 3600 and time 1800. The reserve $3.003/1799$ leaves the rates in §1, with $1800g>15$ checked in each case. This yields $U(t;\mathbf M)\le e^{-gt}$ for $t\ge1800$, $5\le M_i\le2t$. Send $t$ to infinity at fixed spatial sides.

## 7. Reproduction

Run in the repository root with assertions enabled and python-flint installed.

~~~sh
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all scripts/wilson_visit_bound.cpp -o "$work/visits"
"$work/visits" > "$work/counts"
cmp "$work/counts" data/wilson_visit_counts.txt
python3 -B scripts/wilson_visit_bound.py --bits 160 > "$work/160"
python3 -B scripts/wilson_visit_bound.py --bits 256 > "$work/256"
cmp "$work/160" data/wilson_visit_bound.json
cmp "$work/256" data/wilson_visit_bound.json
~~~

The overflow-checked build and a separate optimized build produced identical counts. Both Arb runs gave the same rounded record. This checks the stated arithmetic. The transfer inequalities and the older operator inputs have the status in §1.
