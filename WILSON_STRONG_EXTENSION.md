# A lattice gap of one third through $b=0.81$

The [two-link calculation](WILSON_ENTROPY_EXTENSION.md) improves these bounds. The [shifted operator comparison](WILSON_SHIFTED_RESOLVENT.md) gives $12/25$ through $b=0.810$, $21/100$ through $b=0.813$ and $1/25$ through $b=0.814$.

21 December 2026 · [Verifier](scripts/wilson_strong_extension.py) · [Witnesses](data/wilson_strong_extension.json) · [Lean comparison](scripts/CheckWilsonStrongExtension.lean)

**Claim under the analytic inputs below.** For ordinary four-dimensional periodic SU(2) with Wilson weight $\exp(b\sum_p\operatorname{Tr} U_p/2)$ and a single coupling $0\le b\le81/100$, every spatial rectangle of periods at least five satisfies
$$
\sup_{i>0}\lambda_i/\lambda_0\le0.716 < e^{-1/3}.
$$
The result includes all eight electric center sectors. The periodic infinite-volume state has a site-reflection gap at least **$1/3$ in lattice units**, using the periodic limit argument specified below. The [previous bound](WILSON_ISOTROPIC_BOUND.md) was $1/4$ through $0.805$.

The main gain comes from using a lower bound for the vacuum eigenvalue **and** subtracting the mean of an elementary Wilson loop before estimating the operator norm. Both follow from a single spatial reflection. Two other improvements are a better weight for repeated traversals and cuts that extend several links from their root. At $b=0.81$ the normalized fourth moment is bounded by $0.00175269$ before the final plaquette estimate and by $0.00162988$ after it.

## Scope of the proof

We use the analytic Wilson inputs of the [previous note](WILSON_ISOTROPIC_BOUND.md#scope-and-inputs). Relative paths in the discussion of those inputs refer to the sibling checkout `yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/`. The principal inputs are the projected character expansion and pairing inequality in `fourlink/path.md`, loop enumeration in `memory/loops.md`, the local Gram bounds and projection comparison in `sharp/local.md` and `star/`, and the residual identity in `sharp/moment.md`. All endpoint-dependent numerical hypotheses are rechecked. The result here does not use the previous $0.805$ theorem as a premise.

The Wilson identities, comparison arguments on the magnetic slice and periodic limit use analytic proofs. The verifier checks finite inequalities by rational and interval arithmetic. Lean starts with the fourth-moment bound and the abstract periodic spectrum assumptions in the sibling rectangle lemmas. A gap uniform on a continuum scaling trajectory $b\to\infty$ remains open.

## 1. A lower bound from a spatial reflection

Use the $5^3$ periodic magnetic slice with measure $d\nu_b\propto\exp(b\sum_{p\ {\rm spatial}}\tau(U_p))\,dU$, where $\tau=\operatorname{Tr}/2$ and Haar measures are probabilities. Write $\chi_j$ for the character of the $(j+1)$-dimensional irrep and $c_j(b)=I_{j+1}(b)/I_1(b)$ with the continuous values at zero. Set
$$
B=0.81,\qquad x=c_1(b),\qquad u=c_1(B),\qquad L(x)=1+1500x^6.
$$

Fix one plaquette $p$. Denote by $\nu^{\setminus p}$ the measure obtained by removing just its interaction. Then
$$
\mathbb E_{\nu^{\setminus p}}\chi_j(U_p)\ge0\qquad(j\ge0).
\tag{1}
$$
Indeed choose a direction along $p$ and number the layers modulo five so that $p$ runs from layer zero to layer one. Reflect by $s\mapsto1-s$. Layer three is fixed. Set every crossing link from zero to one equal to the identity by a gauge transformation. These links form a matching. For each fixed set of their original values, changing the remaining link variables by the corresponding gauges preserves product Haar, and the integrands are gauge invariant.

Condition on the tangential links in layer three. The two halves, on layers $0,4$ and $1,2$ with their links to layer three, now have identical weights after reflection. Reversal of a normal link preserves Haar and $\tau$ is unchanged under inversion. Each plaquette crossing from zero to one contributes a kernel $e^{b\tau(VW^{-1})}$ between tangential links related by reflection. This kernel is positive definite by the nonnegative character expansion. For the removed plaquette with the insertion use the positive definite kernel $\chi_j(VW^{-1})$ instead. The product is positive definite by tensoring the representations, or by multiplying positive definite kernels. Integrating against identical half weights gives a nonnegative quadratic form for every fixed boundary. This proves (1), including the effect of the odd spatial period.

Restore $p$ with variable coupling $t$ while holding all other couplings fixed. Its relative partition function is
$$
\mathbb E_{\nu^{\setminus p}} e^{t\tau(U_p)}
 = Z(t)\sum_{j\ge0}(j+1)c_j(t)\mathbb E_{\nu^{\setminus p}}\chi_j(U_p),
\qquad Z(t)=\int e^{t\tau(V)}dV.
$$
The sum is positive and nondecreasing by (1) and monotonicity of the multipliers. It is smooth as the ratio of two smooth positive functions. Taking a logarithmic derivative at $t=b$ and using $Z'/Z=c_1$ gives
$$
\mathbb E_{\nu_b}\chi_1(U_p)\ge2x.
\tag{2}
$$

Use the transfer $K$ on $L^2(\nu_b)$ normalized as in `fourlink/path.md` (1). The constant feature has coefficient one. Each of the 375 elementary plaquettes has the single Haar-normalized feature $\phi_p=\chi_1(U_p)$ with coefficient $x^4$. Retaining these positive terms in the constant Rayleigh quotient gives
$$
\lambda_0(K)\ge \langle1,K1\rangle\ge1+375x^4(2x)^2=L(x).
\tag{3}
$$
With $\Pi$ subtracting the $\nu_b$-mean, the same estimate gives $\|\Pi\phi_p\|^2\le Q-4x^2$, where $Q$ is the endpoint second-moment bound in `fourlink/path.md` (6).

## 2. Lower activity for repeated traversals

Use $x$ in the path estimate before passing to the endpoint. In `fourlink/path.md` (5) the factor attached to an edge of multiplicity $k\ge2$ can be taken as
$$
\frac{(k+1)!\, c_k(b)}{(2x)^k}.
$$
Take $q_*=1.008$. For $k=2$ this expression is at most $1.01408699 < q_*^2$. To verify uniformly, put $S_j(t)=(j+1)!\, I_{j+1}(t)/(t/2)^{j+1}$ with value one at zero. The ratio is $S_0 S_2/S_1^2$. Each $S_j$ increases by its power series. On 256 equal subintervals of $[0,B]$ the verifier uses the upper endpoint for the numerator and the lower for the denominator.

For $k\ge3$ the factorial bound gives $(b/(4x))^k\le(1.02q_*)^k$. Here $b/(4x)=S_0/S_1$ increases because the ratios of corresponding series coefficients increase with the power. The inequality at $B$ is rechecked. Split $1.02^k$ equally between the two endpoints of the edge. At a vertex with $2m$ incident strand ends this costs at most $1.02^m$. If any edge there has multiplicity at least three, then $m\ge3$ since a pairing never matches two ends of the same edge.

Write $A_m=2^m/(m+1)!$. For all $m\ge3$,
$$
1.02^m A_m\le(2/3)^{m-1+\lfloor m/4\rfloor}.
\tag{4}
$$
The ratio of left to right at $m=3$ is $1.02^3(3/4)<1$. Each step to a new $m\ge4$ multiplies it by at most $1.02(3/5)(3/2)<1$. Vertices with $m=1,2$ have no extra cost, and $A_0=1$. Equation (4) keeps the extra reservations required in `memory/loops.md` §2 for groups of at least four visits. Thus we may replace the edge factor in (5) by $q_*^k$ throughout the charge argument, retaining all the square-return penalties. At $b=0$ the nonempty feature weights vanish directly.

Set $\rho=2q_*^2/3=0.677376$. The verifier rechecks the scalar restrictions for the private-edge table (R2) and the tail (R3). Specifically it uses the exact visit counts and capped independent edge counts through length 12. Longer paths get activity
$$
P x^n\rho^a+3(x\sqrt{\rho})^n,
\qquad P=1+3c_2(4B)^3,
$$
where $a$ counts cyclic four-step returns. Elementary loops still use $Qx^4$. All activities are nonnegative, with constants independent of $b$.

## 3. Normalization and centering over the entire interval

For each flux sector $f$, let $D_f$ be the compression of $K$ to the centered gauge-invariant functions in that sector. Work with
$$
\widehat D_f=\frac{L(u)}{\lambda_0(K)}D_f .
$$
The operator is scaled so the path calculation can be performed once at $B$. Each nonempty label vector has total degree $N\ge4$. All its path majorants in §2 are homogeneous of degree $N$ in $x$. By (3) we can replace $L(u)x^N/\lambda_0(K)$ by $u^N$, because $x^N/L(x)$ increases on $[0,u]$.

For the **individual elementary feature** we can in addition replace $Q$ by $Q_c=Q-4u^2$. In fact $x^4(Q-4x^2)/L(x)$ also increases there. Its logarithmic derivative times $x$ for $x>0$ is
$$
4-\frac{8x^2}{Q-4x^2}-\frac{9000x^6}{1+1500x^6}>0
$$
using $Q>1$, $4u^2<0.16$ and $1500u^6<0.1$. This also proves the monotonicity for $x^N/L(x)$. In particular $L(u)>1.08816379$ is the scaling factor at the endpoint. It is only $L(x)$ that lower bounds the vacuum eigenvalue at a general $b$.

Apply the discount **after** exponentiating the loop logarithm and projecting onto the flux sectors. It affects just the single-plaquette label vectors in the neutral sector. For the path sum avoiding a deletion set $S$ of zero, one or two distinct links the amount to subtract is
$$
4u^6\left(375-4|S|+\mathbf1_{\{|S|=2\text{ and cofacial}\}}\right).
\tag{5}
$$
Indeed the parentheses count surviving plaquettes. Applying this discount before exponentiation would make an unproved assumption about products of loops. The estimates for the other label vectors keep their original bounds.

## 4. Larger tree cuts and the heat bath

We use the definitions $P_i=I-E_i$, $H=\sum_iP_i$ and $A_{ij}$ from [the local and cut estimates](WILSON_ISOTROPIC_BOUND.md#1-local-inequalities-at-the-new-endpoint). The pair bound is $C=0.199$, and the local inequality for $h_p=\sum_{i\in p}P_i$ is
$$
h_p^2\succeq0.735h_p+0.5\sum_{i\ne j\in p}A_{ij}.
$$
All pairs in the sum are ordered. At $B$ the two-link calculation over 52 intervals gives an upper bound $0.19862303$. Five rational dual witnesses cover 3,060 four-spin boxes. The grid and outward conventions are the ones in the previous note.

For a fixed edge $i$ from the origin to $e_1$, each separating set now uses an induced tree $T$ of up to six vertices, including the origin and excluding $e_1$. A branch may continue beyond a nearest neighbor. The verifier checks connectivity and counts every internal link in the actual torus to exclude cycles. For $J=\partial T\setminus\{i\}$ use `star/cuts.md` (S3)–(S5). The matrix with diagonal $(1-\lambda/w_j)(1-c_{ij}^2)$ and off-diagonal $-c_{jk}-c_{ij}c_{ik}$ has positive rational pivots, where $c_{ij}=C$ for cofacial pairs and zero otherwise. This certifies
$$
\sum_{j\in J} w_j\|A_{ij}g\|^2\ge\lambda\|P_i g\|^2
$$
for gauge-invariant $g$. As before the gauge transformation at the root extends throughout the tree while preserving internal links.

The calculation now includes all 44 orbits of the second edge under the stabilizer of the unoriented first edge, excluding the first edge itself. It computes pair deletions by the same short-word counts and reciprocal determinant minors as `memory/loops.md`. The weight order uses `memory/lattice.py`'s `boundary` function. Each tree is averaged over the stabilizer and all allocations are summed per orbit as in [the previous equation (3)](WILSON_ISOTROPIC_BOUND.md#2-averaging-trees-around-a-fixed-link). For the first packet the available capacities are $0.5$ on cofacial pairs and one elsewhere. The sum of the $\lambda$'s is at least $0.69331599$. Summing over first edges yields
$$
H^2\succeq(4\cdot0.735-3+0.69331599)H\succeq\gamma H,
\qquad \gamma=0.633 .
$$
The heat bath has only constants in the kernel on the magnetic slice.

For the four further packets apply [the sector estimate](WILSON_ISOTROPIC_BOUND.md#3-keeping-the-joint-projections-in-all-eight-sectors) to $\widehat D_f$ using the adjusted support sums of (5). For completeness let $X$ be the nonempty weight, $y$ the largest one-edge hit weight, $W_{ij}$ the weight hitting both links and $d_{ij}=1-W_{ij}/y$. Minima and maxima of $d$ for each orbit run over all sectors of fixed Hamming weight $r$. With $c,o$ denoting corner and opposite orbits, set $\eta=\underline d_c\le\underline d_o$. Allocate $\underline d_O$ on commuting pairs and $0.5\eta+(1+C)(\underline d_O-\eta)$ on cofacial pairs. With $\Lambda_r$ the packet's sum of $\lambda$'s, the previous proof gives
$$
J=4(1-0.735)\eta+4C(2\overline d_c+\overline d_o-3\eta)-\Lambda_r,
\qquad
0\preceq\widehat D_f\preceq A_f=y(I+JH^{-1})\preceq v I,\qquad
v=y(1+J/\gamma).
$$
The estimates below are per sector. They refer to the scaled compression.

| $r$ | Count | $X$ upper | $y$ upper | $\Lambda_r$ lower | $J$ upper | $v$ upper |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1.95826453 | 0.07248967 | 0.55350999 | 0.26336401 | 0.10264950 |
| 1 | 3 | 0.41682728 | 0.04049657 | 0.55191999 | 0.31529366 | 0.06066768 |
| 2 | 3 | 0.22883964 | 0.02917786 | 0.53356799 | 0.28684641 | 0.04239991 |
| 3 | 1 | 0.17329817 | 0.02514887 | 0.52590499 | 0.26252207 | 0.03557878 |

## 5. Fourth moment and growth

Write $U(t)=\sum_{i>0}(\lambda_i/\lambda_0)^t$. Interlacing and the scalar Jensen argument of `sharp/moment.md` (M2) give
$$
U(4)\le L(u)^{-4}\sum_f\operatorname{Tr}\widehat D_f^4
\le L(u)^{-4}\sum_f\operatorname{Tr}(\widehat D_f A_f^3).
$$
For the neutral sector $y/v<0.708$. The 8,192 interval comparison gives, for $h\ge\gamma$,
$$
(0.708+0.292\gamma/h)^3\le0.432+0.805(1-h/4)^2 .
$$
The residual estimate (M4)–(M5) uses $0.03+1.07t^2$ and 6,421 interval boxes at the new endpoint. Thus $\|(I-H/4)\Pi\phi_p\|^2\le D_*<0.34485164$. The bound on each elementary feature in this last trace divided by $u^4v^3$ is
$$
P_*=0.432Q_c+0.805D_*<0.70233242 .
$$
Indeed apply §3 separately to the centered norm term and to $x^4 D_*/L(x)$. The resulting replacement of $Q_c$ by $P_*$ uses the discount in (5) exactly once. With $v_0$ the neutral value,
$$
\boxed{U_{5,5,5}(4)\le
\frac{\sum_f X_f v_f^3-375u^4v_0^3(Q_c-P_*)}{L(u)^4}
<0.00162988<0.001635.}
$$

For the subsequent comparison use equality of the raw Wilson traces under axis exchange, including their vacuum factors, and positivity of the transfer in each direction. The [Lean proof](scripts/CheckWilsonStrongExtension.lean) applies the sibling `RectThermal` lemmas. Starting with $U(4)\le0.001635$ at side five, 21 rows of three rational spatial enlargements give $U(80)\le1/1600$ and $81U(80)\le0.716^{80}$ at side 160. Each spatial length can be clipped to a prescribed target at least five. Each step from period $l$ to $k$ at time $t$ checks $(1+s)^k(1+r^l)^t<(1+r^t)^l$ to advance an upper bound $s$ to $r^t$. The dyadic tail and time interpolation give
$$
\sup_{i>0}\lambda_i/\lambda_0\le0.716<(299/300)^{100}\le e^{-1/3},
\qquad 9U_{L_1,L_2,L_3}(m)\le0.716^m
\quad (m\ge80,\ 5\le L_j\le2m).
$$
The thermal estimate gives summable errors when shortening a longest period. Applying `fourlink/growth.md` §12 passes the centered site-reflection correlation bounds from the cylinders to the periodic limit.

## Reproduction and limits

~~~sh
python3 -B scripts/wilson_strong_extension.py --lean
~~~

Use `python-flint` and the sibling Wilson proof. The `--source` option accepts an alternate path to its `physical/` directory. The proof data include all five local dual witnesses, the tree vertices and weights, and the 63 rational enlargement ratios. No numerical optimizer is needed to replay them. The Lean check builds the sibling modules in a temporary directory.

The previous proof's corner and opposite pair treatment and use of ordered pairs carry through unchanged. Extending the cuts requires additional deletion orbits. Extending the coupling interval requires fresh pair and four-spin certificates. The path calculation still uses $5c_1(B)<1$ for absolute convergence, and the fourth moment can fail the growth threshold even before that sufficient criterion fails. These restrictions concern the proof method. The result gives no continuum mass scale.
