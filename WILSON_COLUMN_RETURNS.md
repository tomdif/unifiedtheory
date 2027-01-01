# A volume-independent Wilson gap from successive one-spin responses

22 December 2026 · [Earlier open column](WILSON_MK_COLUMN.md) · [Local star](WILSON_STAR_GAP.md) · [Arb replay](scripts/wilson_column_returns.py) · [Record](data/wilson_column_returns.json) · [Single-star obstruction](WILSON_STAR_OBSTRUCTION.md)

## 1. What the new estimate covers

Use the isotropic four-dimensional $SU(2)$ Wilson measure with probability Haar and face weight $\exp(b\,\operatorname{Tr}(U_p)/2)$. Let $K$ denote the transfer divided by its Perron eigenvalue, in all sectors, on any periodic spatial rectangle of side lengths at least five. Put $z_s=\operatorname{Tr}K^s$ and let $V$ be the number of spatial vertices. For each row and every $0\le b\le B$, the argument below gives
$$
  \boxed{\displaystyle
    -\log\|K|_{\psi_0^\perp}\|\ge\alpha,\qquad
    \log z_s\le192 b s V e^{-\alpha(\lfloor s/2\rfloor-130)}
     \quad(s\ge262).}                                                    \tag{1}
$$
Here $\psi_0$ is the unit Perron vector and time is in fine lattice ticks.

| $B$ | Gap $\alpha$ | Depth | Upper bound on the spatial row including the ends |
|---:|---:|---:|---:|
| 0.4000 | 0.870 | 5 | 0.9973784296 |
| 0.4200 | 0.620 | 6 | 0.9989867764 |
| 0.4220 | 0.590 | 6 | 0.9992832655 |
| 0.4238 | 0.560 | 6 | 0.9989172717 |
| 0.4310 | 0.430 | 6 | 0.9998786981 |
| 0.4348 | 0.340 | 6 | 0.9996392336 |
| 0.4358 | 0.310 | 6 | 0.9991541570 |
| 0.4400 | 0.150 | 6 | 0.9995044704 |
| 0.4410 | 0.078 | 6 | 0.9998854584 |
| 0.4413 | 0.050 | 7 | 0.9998493460 |
| 0.4414 | 0.045 | 8 | 0.9999851356 |
| 0.4415 | 0.023 | 9 | 0.9999526642 |

The improvement over the earlier $0.4358$ column estimate comes from using a different star for each one-spin marginal after conditioning on a new spin. The remaining walks are summed exactly in the comparison. The proof uses the local analytic variance inequality in [the star proof, §§2–3](WILSON_STAR_GAP.md#2-a-variance-bound-for-the-linear-tilt). It needs no determinant budgets for gauge-invariant paths, simulated exteriors or comparison between two lattice actions. The bare coefficient remains bounded. Equation (1) leaves the physical gap along a continuum refinement open.

## 2. A recursion for a perturbed spin

Consider an induced subgraph $U$ of the column leg graph in §3. Each spin $X_i$ is on the quaternion unit sphere. Each pair has interaction $b\langle X_i,O_{ij}X_j\rangle$ with an orthogonal map. A removed neighbor contributes an external field vector of length at most one before multiplication by $b$. All degrees before deletion are six. Fields may be interpolated along chords.

For a test with coordinate chord constants at most $c_i\ge0$ we seek an upper bound on the derivative of its expectation when changing an external field at $i$ at unit speed. Write
$$
  g=B/4,\quad T=10B^2/(8+26B^2),\quad
  d=\frac{25B^4}{12(8+26B^2)}
        \left(1+\frac{T}{3(1-T)}\right),\qquad C=g^2-d/4.
$$
Put $R_U=(I-gA_U)^{-1}$ for the adjacency $A_U$. It is positive entrywise on each component by the walk series, since $6g<1$.

**One-spin test.** Choose $q\le4$ mutually nonadjacent neighbors of $i$ in $U$. For a test depending only on $X_i$ with chord constant one the derivative is at most
$$
        m_i(U)=\frac{gR_U(i,i)}{1+q C R_U(i,i)}.                           \tag{2}
$$
In fact take this one induced star centered at $i$ and singletons everywhere else in the [star response comparison](WILSON_STAR_GAP.md#4-the-response-at-a-fixed-deletion). Before eliminating the leaves the center coefficient is $E_q g$ on its direct input and $E_q g^2$ on each leaf input, $E_q=(1-qd/4)^{-1}$. Each leaf costs $g$ times its other input plus $g$ times the center response. These follow by integrating the independent leaves at the given center, subtracting the tangent of each log normalizer and bounding both variances in the derivative covariance. The center tilt estimate there requires $25B^2<8$, $T<1$, $4d<1$. In the bound on the integral one may take $T<3/20$ since $1/(1+Tsv)\le1+Tv/(1-T)$ for $|s|\le1$, $0\le v\le1$. For all rows the replay checks these conditions and
$$
 E_q[(6-q)g+5qg^2]<1,\qquad 5g+g E_q[(6-q)g+5qg^2]<1.
$$
Thus the random block comparison converges. After eliminating the leaves the response column solves
$(I-gA_U+qC e_i e_i^\top)x=g e_i$.
Multiplying by $R_U$ gives (2) at $i$. All replacements by upper bounds at $B$ occur before elimination. In particular no monotonicity of $C$ is needed.

**General test.** For depth $D\ge0$ define nonnegative linear functionals of $c$ by
$$
 \begin{aligned}
  P_0(U,i;c)&=g(R_Uc)_i,\\
  P_{D+1}(U,i;c)&=m_i(U)\left(c_i+
           \sum_{j\sim i,\ j\in U}P_D(U\setminus\{i\},j;c)\right).
 \end{aligned}                                                          \tag{3}
$$
The restriction of $c$ to each smaller domain is implicit. The depth-zero inequality is the singleton heat-bath comparison. For the induction, first condition the test on $X_i=x$. The conditional law of the other variables is independent of the varied field at $i$. Changing $x$ to $x'$ costs $c_i|x-x'|$ directly. On the smaller graph each neighbor acquires a field change $O_{ji}(x'-x)$, and these fields can be interpolated one at a time, with every pinned contribution still of norm at most one. The induction hypothesis bounds the remaining change by $|x-x'|$ times the sum in (3). Apply (2) to this function of $x$. This proves (3) for arbitrary tests and arbitrary admissible background pins. In particular the stars used on different branches need not be disjoint. Each one bounds a single marginal in a separate conditional law.

**Walk interpretation.** At $q=0$ throughout, (3) returns $gR_Uc$ at every depth. Decompose a walk from $i$ at its last visit to $i$. Its initial part contributes $R_U(i,i)$, then the walk either stops or takes one step into $U\setminus\{i\}$. With the stars retained each walk is multiplied by
$$
           \prod_{\text{first at most }D\text{ sources }(U',j)}
                 (1+q_j C R_{U'}(j,j))^{-1}.                            \tag{4}
$$
The sources follow the successive last-exit decomposition, so each new source is adjacent to the previous one. In particular (3) is bounded coefficientwise by the ordinary walk response and the depth cutoff leaves no omitted tail.

## 3. The spatial comparison in a long column

On an open time interval $[0,L]$, at every spatial vertex update all links incident to its vertical line at times $1,\ldots,L-1$. The [tree change of frames](WILSON_MK_COLUMN.md#3-the-open-column) sets the internal time links and one chosen leg $l$ to identity in the reduced integral. The original frames are independent Haar. This makes their contribution to the response of the block zero, even for tests depending on the original tree links. The remaining chord constants can only decrease under the frame average.

There are six spatial legs per level forming $K_{2,2,2}$, with vertical edges joining identical signed directions on successive levels. At each end an additional time leg is joined to the six legs of the end level. Every exterior link touching a block face enters just one such face. For each change of an exterior link choose $l$ on its face and the partner $i$ as source. Then the change is a field displacement at $i$ with precisely the exterior chord size. Apply (3) after deleting $l$. This choice can depend on the exterior coordinate because the averaged block operator is the same. On a transverse face the two legs are perpendicular. At interior sources take the two available vertical neighbors and the largest remaining same-axis set of transverse neighbors, omitting any missing legs. These form an independent set. Near an end one may use $q=0$ when the local graph is different. At the end faces delete the outward time leg.

Each spatial target is in two blocks. At a fixed level there are 12 transverse faces, each with two exterior spatial links. Average the bounds over the signed permutations of the three spatial axes. The response to a representative transverse pair is summed on the six target legs and divided by six, multiplied by 24, and repeated twice for the two containing blocks. Dividing by the update multiplicity two gives a factor **four** on the sum over the six legs. The counting is local and holds for unequal periods. The exterior links between successive levels are internal time links of other columns. They receive arbitrarily small positive weights in §5. The outward time legs and pins at the two ends are accounted for in §4.

First extend the comparison graph to all integer levels, write $0,\ldots,5$ for the signed directions at level zero, take source $0$ and delete $2$. In the weighted row for a fixed target at level $t$ the spatial source levels $s$ are weighted by $\exp(\pm\alpha(s-t))$. Translation and reflection of this graph convert each sum into the source calculation with $c_j=\cosh(\alpha t_j)$ where $t_j$ is the level of $j$. Hence the infinite spatial row is
$$
       4P_D(G\setminus\{2\},0;c).                                        \tag{5}
$$
No infinite spin Gibbs law is used. Only the nonnegative walk sums are taken on the infinite graph.

The resolvent is explicit. On the six directions the adjacency eigenvalues $4,0,-2$ have projectors $J/6$, $I-H/2$, $H/2-J/6$ where $J$ is all ones and $H$ indicates equality of unsigned axes. For eigenvalue $a$ the kernel at level distance $n$ is
$$
 s=1-ga,\qquad p=\sqrt{s^2-4g^2},\qquad
         r_a(n)=p^{-1}\left(\frac{2g}{s+p}\right)^n .
$$
Substitution into the one-dimensional difference equation gives a unit source at zero. On the intact graph $(R_G c)_i=c_i/(1-g(4+2\cosh\alpha))$. The denominator is positive. Deleting $j$ changes a resolvent entry by $-R(i,j)R(j,k)/R(j,j)$ and changes the right side $y=Rc$ by $-R(i,j)y_j/R(j,j)$, by eliminating the prescribed zero coordinate. These identities also follow by separating walks at the first hit. The replay uses successive symmetric elimination with positive pivots. At depth nine it visits 521,216 terminal prefixes for the single representative source.

## 4. Explicit comparison of finite and infinite columns

Take a spatial target at level $t$ at least 128 levels from the end planes $1,L-1$. For any two legs at levels $i,j$, counting the extra time legs at the corresponding end planes, the ordinary undeleted finite resolvent entry is at most
$$
                 800 e^{-1.4|i-j|}.                                     \tag{6}
$$
For different levels separate a walk at the last visit to the starting plane before the first arrival in the final plane. Bound the prefix ending at each of at most seven legs by $(1-6g)^{-1}$ and the suffix after the arrival by the same number. The intervening walk stays on spatial legs. Its first and last steps are vertical, so neither can use an extra end leg. Its sum over arrival positions is bounded by the infinite exponential sum with parameter $1.4$ in the direction of travel. Thus the prefactor is at most $7/[(1-6g)^2(1-g(4+2\cosh 1.4))]<800$. For identical levels the geometric bound suffices.

For $|s-t|<64$, compare walks from the source at $s$ to the target. Those that touch an end plane have total resolvent weight at most $14\cdot800^2 e^{-1.4(128+64)}$ by splitting at a hit. A walk avoiding both planes exists also on the infinite graph with the same last exits. At each of the first nine sources the star sizes agree, since their distances from either end are at least 55. The corresponding finite diagonal is at least the infinite diagonal minus
$\delta=0.663^{55}/(1-0.663)$, by keeping the identical walks of length below 55 after the same deletions. Thus the finite product in (4) is at most $(1+4\delta/80)^9$ times the infinite product, using $0<C<1/80$. Infinite terms are nonnegative, so all the common paths together can be charged against (5).

Use (6) directly for farther sources. The end faces have six exterior time links per end plus six boundary spatial links per end. When the time links at the ends are priced at the same level as their end plane, this gives 24 exterior occurrences in total. For safety the end term below uses 24. With $\rho=1.4$, $a=0.87$, an upper bound on the increase in (5), provided (5) is at most one, is
$$
 \begin{aligned}
 &(1+4\delta/80)^9-1
   +127\cdot24g\cdot14\cdot800^2 e^{-192\rho+64a}\\
 &\quad+48g\cdot800\frac{e^{-64(\rho-a)}}{1-e^{-(\rho-a)}}
        +24g\cdot800 e^{-128(\rho-a)} <10^{-8}.
 \end{aligned}                                                          \tag{7}
$$
The factors 24 per transverse level already bound a single fixed target without the symmetry saving. These estimates compare coefficientwise walk sums for each spatial row. If a source is within nine steps of an end the raw bound alone suffices in the far sum.

## 5. From column updates to the transfer

Compare two finite laws invariant under all these column resamplings, with arbitrary data at or beyond the two fixed cuts. Put $l=129$, $r=L-129$. Price a spatial link at level $t$ by
$$
         v(t)=2(e^{-\alpha(t-l)}+e^{-\alpha(r-t)}).
$$
Use the adjoining end-plane price on either outward time link and at least two everywhere outside the free interval. The two boundary spatial cuts may be priced at the end-plane values as well. Interior time links from level $j$ to $j+1$ take price $\epsilon v(j)$, $1\le j<L-1$. All such links are included in the core along with spatial links at $l\le t\le r$. Each internal time link belongs to one block and has zero response as a target. For every core spatial row (5)–(7) give strict slack on each exponential. All remaining coefficients are finite, so at fixed volume one sufficiently small positive $\epsilon$ handles every remaining internal time source. It can be made smaller still, for example to bound the price of central time links by the adjacent spatial price. No volume-uniform lower bound on $\epsilon$ is needed.

For precision let $D_*$ be the supremum of the expectation discrepancy over core tests with $\sum v_i c_i\le1$. All prices are strictly positive, so it is finite. Any test on the full free interval and the boundary coordinates has discrepancy at most $\max(1,D_*)\sum v_i c_i$. Indeed take its supremum over the noncore variables. This gives a core test with no larger constants, and the range of the residual is contained in $[-2\sum_{\rm outside}c_i,0]$, where each outside price is at least two. Now apply this estimate to a uniform average of the column updates of a core test. For each core input link its own constant is removed in each block containing it and the total weighted response costs strictly less than this removal. There are finitely many rows, so the resulting seminorm is at most $\theta<1$ times the original one. Invariance implies $D_*\le\theta\max(1,D_*)$ and hence $D_*\le1$.

On a ring of time $2m$ pin one spatial cut and observe a Lipschitz reading $F$ at distance $m$. The two-pinning comparison bounds the oscillation of its conditional mean by $4 e^{-\alpha(m-129)}\sum_i c_i(F)$. The covariance with its reflected translate is therefore $O_{F,V}(e^{-\alpha m})$. For a positive excited eigenvalue $\lambda$ choose $F=\psi/\psi_0$ with $\psi$ a real normalized eigenvector. The positive smooth transfer kernel gives a strictly positive Perron function and Lipschitz ratios at fixed volume. The Wilson character expansion gives nonnegative spectrum. The spectral sum for the centered reading contains the Perron-to-$\psi$ term $\lambda^m/z_{2m}$, with unit matrix element unaffected by centering. All other contributions are nonnegative and $z_{2m}\to1$. Taking roots gives the first part of (1).

For the second part open common intervals of length $s$ in rings of periods $s$ and $2s$. Put the central step at $\lfloor s/2\rfloor$. Its six plaquettes per spatial site with the spatial terms split half on either side have sum of coordinate constants at most $24V$. The bound on the difference of their means is $96 V e^{-\alpha(\lfloor s/2\rfloor-130)}$. The derivative of $2\log Z_s-\log Z_{2s}$ at any intermediate bare coefficient is $2s$ times this difference. The expression vanishes at zero and is at least $\log z_s$ by positivity and Perron normalization. Integrating gives (1).

Run `python3 -B scripts/wilson_column_returns.py` and repeat with `--bits 256`. Both outputs match the record. The interval calculation checks (2)'s scalar conditions, the finite recursion, (5) and (7). The analytic comparison and the transfer argument are written proofs.
