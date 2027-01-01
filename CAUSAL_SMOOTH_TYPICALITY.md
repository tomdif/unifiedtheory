# Does the selected harmonic law make a round spacetime typical?

18 December 2026 · Adversarial test of [the proposed growth kernel](CAUSAL_SMOOTH_SELECTION.md)

**Verdict.** The proposed kernel fails a probability test for the same reference spacetime it was designed to admit. There are families of ordinary four-dimensional causal orders which independent volume sampling produces with probability tending to one and the kernel produces with probability tending to zero. The distinction survives a small number of changed causal comparisons per event.

At 65,536 events there is an explicit, checkable family with total Born probability at most $2^{-385064}$. Three separately generated round controls belonged to the family. Their chronological histories also passed every birth check. This number bounds a specified family, not the total probability of every possible four-dimensional order. The asymptotic statement is a separate analytic result.

## 1 · The law being tested

Write $Q_N$ for the law of the terminal unlabeled order at rank $N$ under [CausalSmoothSelection.law](UnifiedTheory/Audit/CausalSmoothSelection.lean), for either chirality. This is the recorded path measure. The calculation does not take a coherent sum over paths. Write $P_{N,T}$ for the order of $N$ independent uniform spacetime points on the [Einstein static universe](https://preprints.ihes.fr/storage/solodukhin.pdf#page=4) restricted to a slab of duration $T$ in spatial-radius units. Take $0<T\le\pi$ fixed. The strict order is $x\prec y$ when $t_y-t_x>d_{S^3}(x,y)$.

The proof has three parts.

* A parent with many admissible alternatives and one substantially larger precursor gives each specified small child very little probability. This is a statement about the **actual affine correction** applied by the harmonic law.
* Typical spherical orders force these competitors to exist through a positive fraction of late births, whatever the order of spacelike events.
* There are too few geometric orders to make up the loss. We count all possible birth labelings, not just chronological ones.

The word “small” here refers to the number of ancestors. Even the smaller alternatives may contain a positive fraction of the universe.

## 2 · A finite probability bound insensitive to the radial offset

At rank $n$ let $j_c$ be the size of a precursor producing unlabeled child $c$, $d_c$ its number of maximal elements and $m_c$ the number of precursor sets in that fiber. The [signature theorem](UnifiedTheory/Audit/KFCausalTransitionFiberSignature.lean) makes $j_c,d_c$ constant on the fiber. Thus the raw aggregate has the form

$$
 f_c=m_c\,(\pm i)^{d_c}\lambda_n^{j_c(j_c-1)},\qquad
 1\le m_c\le2^n,\qquad \lambda_n=1+\frac{H_n}{2(n-1)}
$$

for a physical child at $n\ge2$. $H_n$ is the harmonic number. In particular the large competitor cannot disappear through a cancellation of labelings. The common partition division and [radial correction](UnifiedTheory/Audit/KFCausalBornShellGeneralLaw.lean) together give $b_c=\alpha f_c+\beta$ on the physical support. After the two tests the probability is $|b_c|^2$ divided by the sum over retained children.

**Finite lemma.** Let $x$ be a target and $z$ a retained competitor. Suppose a set of $K\ge1$ distinct retained children $y$ satisfies

$$
4K|f_x|\le |f_z|,\qquad 4K|f_y|\le |f_z|.
$$

Then the target has probability at most $10/K$. A rejected target has probability zero automatically. For a retained target the triangle inequality gives
$K|b_x|\le 2K|b_y|+|b_z|$. For example, $K|b_x-b_y|\le|\alpha f_z|/2$ and $|\alpha f_z|\le |b_z|+|b_y|+|\alpha f_z|/(4K)$. Squaring and summing over $y$ gives the bound after division by the retained mass. The estimate works even near exact cancellation of the offset or the large branch.

The [new Lean module](UnifiedTheory/Audit/CausalSmoothTypicality.lean) identifies the common affine map inside the actual kernel and proves the finite lemma, the suffix probability bound and the finite family inequality. If at least $r$ specified final steps have $K=2^k$ competitors and at most $2^H$ paths are in the family, its probability is bounded by $2^{H+(4-k)r}$. In §4 we also use the elementary variant for $r$ steps whose locations depend on the path, since every other factor is at most one.

### Distinguishing the unlabeled outcomes

For a vertex $v$ take a signature $\sigma(v)$ depending only on its strict past, for example the histogram of past sizes of all its ancestors. Use the child invariant
$$
 R_s=\sum_{v:\sigma(v)=s}|F(v)|,
$$
where $F(v)$ is the strict future. A maximal birth preserves all old signatures, increases $R_s$ by the number of selected ancestors with signature $s$, and contributes zero itself. Begin with a common downset and toggle any subset of $k$ mutually incomparable extra vertices whose predecessors are already in the downset. If their signatures are distinct, the increment vector recovers the subset. This gives $2^k$ **unlabeled** children. Arbitrary multiplicities from other precursors mapping to the same child were already covered by $m_c\le2^n$.

## 3 · A finite test at 65,536 events

Here is the complete definition of the tested family. Its members are strict round-slab orders with no lightlike ties, $T\le\pi$, possessing two nested downsets $U\subset H$ with the following properties. All counts are strict.

| Condition | Required value |
|---|---:|
| Total events $N$ | 65,536 |
| Sizes of $U$ and $H$ | 15,360 and 30,802 |
| Largest past in the full order | at most 19,006 |
| Smallest full future of any member of $H$ | at least 1,966 |
| Minimal vertices of $H\setminus U$ with different past histograms | at least 3,600 |
| Largest past in $H$ times largest future within $H$ | at most 4,791,696 |

During the last 1,966 births, $H$ must already be present. Omitting any of its vertices would also omit all its successors. The large competitor uses precursor $H$. The smaller ones use $U$ plus arbitrary subsets of 3,600 of the identified vertices. The size cap accepts all of them since $2|H|\le N-1966$.

For the jump test the product of the two counts on its left is at most the last table entry. Its right side is at least $4(|U|-2)(L_{N-1966}+1)=4,791,696$, where $L_n=1+\lfloor\log_2(8192(n+1)^4)\rfloor$. The lower estimates are at most their respective counts. Thus the entire set of competitors passes simultaneously, in every natural labeling.

At each of these ranks $H_n\ge\log(n+1)>11$ so $\log\lambda_n\ge11/(2N+11)$. With $J=19006$ and $h=30802$, even the worst allowed multiplicity gives
$$
 \log_2\frac{|f_H|}{|f_x|}
 \ge\frac{11[h(h-1)-J(J-1)]}{(2N+11)\log 2}-N >3602 .
$$
The same holds for all the smaller alternatives. The [checker](scripts/causal_smooth_typicality.py) uses rational bounds for these logarithms.

**Counting every geometric history.** For each birth label $i$ introduce the six coordinates $(w_i,\cos t_i,\sin t_i)$ with $w_i\in S^3$. For $i<j$, the sign of $w_i\cdot w_j-\cos t_i\cos t_j-\sin t_i\sin t_j$ determines comparability. Its direction must be forward in a natural labeling. We may drop the coordinate constraints for an upper bound. Each sign pattern determines every prefix and hence at most one unlabeled growth path. The [strict sign-pattern bound of Warren](https://www.tau.ac.il/~nogaa/PDFS/warren4.pdf#page=3) for degree 2, $6N$ variables and $N(N-1)/2$ tests gives at most $(2N)^{6N}=2^{102N}$ paths. This already counts all natural labelings, so there is no extra $N!$.

$$
 Q_N(\text{tested family})\le 2^{102N}(10/2^{3600})^{1966}
 \le \boxed{2^{-385064}} .
$$

### Numerical attempts to break the finite bound

The controls use $T=2.1$, with $U,H$ the first events in time order of the indicated sizes. Spatial points come from normalized four-dimensional Gaussian vectors. The implementation rounds stereographic coordinates to a dyadic grid before projecting to the spheres. The theorem itself has no rounding assumption.

| Seed | Maximum past | Minimum future in $H$ | Distinct eligible signatures | Product bound used | All chronological steps pass |
|---:|---:|---:|---:|---:|:---:|
| 20261218 | 18,403 | 2,005 | 4,355 | 2,311,710 | Yes |
| 20261219 | 18,481 | 2,102 | 4,451 | 2,091,306 | Yes |
| 20261220 | 18,363 | 2,031 | 4,439 | 2,216,221 | Yes |

For the separate chronological reachability check, every triple ending at a birth $j$ has $a+b\le m$, where $m$ is its number of ancestors minus two. Also $ab$ is at most the largest product of a vertex's past size and its future size through the end of the time bin containing $j$. The smaller of those two bounds, using $m^2/4$ for the first, never exceeded 0.623 of the guaranteed right side. The cap was checked separately at every birth. By the earlier support theorem, all three histories therefore have positive probability.

The [C++ counter](scripts/causal_typicality_counts.cpp) streams pair signs, with no full relation matrix at this size. A dense independent calculation checks all four count vectors and a time bin at size 600. The smallest absolute pair margin across the large controls exceeded $5.9\times10^{-11}$, above the $10^{-12}$ stop threshold. These are floating-point checks with a margin guard, not an interval-arithmetic proof of the sample memberships. The [saved output](data/causal_smooth_typicality.json) records all tests, seeds and hashes. Three samples alone cannot establish a prevalence estimate.

## 4 · Which orders carry the reference probability?

**Analytic result.** Fix $0<T\le\pi$. There are sets $G_N$ of unlabeled orders with
$$
 P_{N,T}(G_N)\longrightarrow1,\qquad
 Q_N(G_N)\le\exp[-c_T N^{4/3}]
$$
for some $c_T>0$ and all sufficiently large $N$. In particular the total variation distance tends to one. We can include in $G_N$ every partial order obtained from a good reference sample by changing comparisons at at most $\lfloor(\log N)/100\rfloor$ other vertices per vertex, after matching vertices. A reversed comparison counts at both endpoints. All logs in the limit proof are natural unless indicated. This is a sparse error model. It does not cover a general $o(N^2)$ edit budget.

Here are the details. Define the good samples by the simultaneous high-probability estimates established below and take $G_N$ to be their indicated edit neighborhoods. All claims of typicality in the construction concern the independent reference sample.

### 4.1 · Forced early regions and late weak targets

Rescale coordinate time to $u=t/T\in[0,1]$ and write $v(u)$ for the spacetime fraction strictly before a point at time $u$. The normalized spatial ball volume at radius $r$ is $(r-\sin r\cos r)/\pi$. Integration yields
$$
 v(u)=\frac{(Tu)^2-\sin^2(Tu)}{2\pi T}\le u^2/2.
$$
The future fraction is $v(1-u)$. All sampled past and future counts divided by $N$ differ from these values by $o(1)$ uniformly with probability tending to one, by conditional binomial concentration and a union bound. The permitted edits change this by $o(1)$.

Choose $\varepsilon=\min(1/8,v(1/2)/4)>0$. Throughout the last $\lfloor\varepsilon N\rfloor$ steps of **every** natural labeling all events with $u\le1/2$ are present. Their future counts alone exceed the remaining length. Among those late steps, at least $\varepsilon N/5$ have $u\le 1-3\varepsilon/4$ since the total number of later-time points is $(3\varepsilon/4+o(1))N$. Call these the targets. Each has ancestor fraction at most $(1-3\varepsilon/4)^2/2+o(1)$, with denominator $N$.

The strong alternative at each target is the entire early cut at $u_H=1/2-5\varepsilon/8$. Its size is $(u_H+o(1))N$. It beats every target by a fixed positive fraction of $N$ but lies strictly below half the current parent size. The smaller alternatives start at $u_0=1/4$ and use vertices in the band $(u_0,u_0+w]$, $w=N^{-2/3}$. They too are below the cap, and their sizes are separated from the strong alternative by a fixed fraction of $N$.

### 4.2 · Robustness of the early cuts

Let $r_N=\lfloor(\log N)/100\rfloor$ and $L_*=3\log N$. For a region defined by two fixed sample points, count the other $N-2$ points in it. If the count is $X$ and its conditional mean is $\mu$, the binomial Chernoff bound gives
$$
 |\sqrt X-\sqrt\mu|\le\sqrt{L_*}
$$
except with probability at most $2e^{-L_*}$. The exponent follows from $j\log(j/\mu)-j+\mu\ge(\sqrt j-\sqrt\mu)^2$. A union bound handles all ordered pairs and the fixed finite list of regions used here. The pair regions are the two past differences, the future of the later probe truncated at the cut or band end, and the difference of the two futures truncated at the cut. These comparisons of volumes make sense even for a spacelike pair. No independence between answers is required.

If $x\prec y$ in the edited order, the original count in $P(x)\setminus P(y)$, excluding both endpoints, is at most $2r_N$ by transitivity. Its original volume fraction $R$ therefore satisfies
$$
 (N-2)R\le(\sqrt{2r_N}+\sqrt{L_*})^2<3.6\log N.
$$

This also protects the cuts against new back edges. Suppose an edited edge runs from time $u_x\ge u_0$ back to $u_y\le u_x$. The past-volume difference bounds $u_x-u_y$ by $O(\log N/N)$, since $v$ is strictly increasing and has positive derivative bounded below away from time zero. The past symmetric difference is at most $2R$. The vector integral of the spatial unit vector over a past cone is $c(u)w_x$ with $c(u)=2\int_0^{Tu}\sin^3 r\,dr/(3\pi T)>0$ at positive times, by polar integration. The difference of these vector integrals is bounded by the symmetric difference. Since both coefficients stay bounded away from zero, the spatial separation is $O(\log N/N)$ too.

For two band vertices with an edited relation in either direction, the same argument uses $2R+O(w)$ for the symmetric difference and gives spatial separation $O(w)$. With high probability there is no pair this close in both time and space. The expected number is $O(N^2 w^4)=o(1)$ for any fixed multiple of $w$. Consequently the two complete cuts are downsets, band vertices are mutually incomparable, and all their predecessors lie in the base. This applies to all allowed edits simultaneously.

### 4.3 · Many separate coordinates

The band has $(1+o(1))N^{1/3}$ points with high probability. We can retain at least $\lfloor N^{1/3}/2\rfloor$ of them with past sizes still distinct under the edits. Here is a collision estimate to justify that claim.

Conditional on two band times, their directions are independent uniform points of $S^3$. The chance of separation below $N^{-1/6}$ is $O(N^{-1/2})$. At larger separation the first-moment argument above bounds the volume of the symmetric difference below by a constant times $N^{-1/6}$. The two sides differ in volume by only $O(w)$. Among the remaining points, the number falling into the difference is at least a constant times $N^{5/6}$ except with exponentially small probability. Conditional on that number, the side count is binomial with parameter in $[1/3,2/3]$ for large $N$. The largest point probability is $O(N^{-5/12})$ by Stirling's bounds at the mode. Thus the chance of past counts within $2r_N$ is $O(N^{-1/2}+(1+\log N)N^{-5/12})$, allowing a unit endpoint adjustment. Multiplying by the expected number of band pairs gives $o(N^{1/3})$ collisions. Markov's inequality followed by deletion of one endpoint per conflicting pair proves the claim. All these past counts are frozen at the late ranks.

### 4.4 · Every subset passes the jump test

Write $\tau$ for either cut fraction, set $w=0$ for the high cut, and use the coordinate times $u_x,u_y$ of any edited comparable pair in the proposed precursor. If $y$ is in the toggle band, there is no successor of $y$ in that precursor, so the test passes. Otherwise both probes lie in the complete cut. Write $A$ for the reference volume of $P(y)\setminus P(x)$, $B$ for the future of $y$ up to $\tau$, $D$ for the future of $x$ minus the future of $y$ up to $\tau$, and $B_+$ for the future of $y$ up to $\tau+w$. Set $s=(u_y-u_x)_+$.

We have $A\le s+R$, $B\le\tau$ and $sB\le\tau D$. For the last inequality use $B=v(\tau-u_y)$, and for $s>0$ bound $D$ below by $v(\tau-u_y+s)-v(\tau-u_y)$, using convexity of $v$. Hence
$$
 AB\le\tau(D+R),\qquad B_+\le 1.5 B+O(w^4).
$$
The second estimate follows from decrease of $v(u)/u^4$ when $\tau-u_y\ge 10w$, and the small-cone bound otherwise.

Let $m$ denote the size of the proposed past minus two, and $a,b,d$ the discrete counts in [the rule](CAUSAL_SMOOTH_SELECTION.md). Let $\ell$ and $U$ denote its outward-rounded lower and upper counts. At all the relevant parent ranks $L_n\ge5.7\log N$ eventually. The uniform square-root bounds above still apply with budget $L_n$ after the edits, since changing at most $2r_N$ counts costs at most $\sqrt{2r_N}$ in square-root units. The complete cut lies inside every candidate, and the band end contains every candidate. With $q=N-2$,
$$
 \ell(a)\le qA,\quad \ell(b)\le qB_+,\quad U(d)\ge\max(qD,L_n).
$$
The extra vertices cannot reduce the interval loss measured on the complete cut. Consequently
$$
 \ell(a)\ell(b)\le 1.5\tau q(qD+qR)+O(q^2w^4)
 < 4m U(d)
$$
for large $N$, using $qR<3.6\log N$, $m\ge0.8\tau q$ and $q^2w^4=o(1)$. This is a simultaneous certificate. No union bound over the exponentially many subsets was used.

### 4.5 · Closing the probability estimate

Put $k=\lfloor N^{1/3}/2\rfloor$. There are at least $2^k$ distinct weak alternatives. The quadratic ancestor exponents differ from the strong exponent by at least $c N^2$ for some $c>0$ depending on $T$, and $\log\lambda_n$ is of order $\log N/N$ at the late ranks. Even subtracting $N\log 2$ for the worst multiplicity, the log amplitude gap exceeds $\log(4\cdot2^k)$ eventually. At least $\varepsilon N/5$ probability factors on each candidate path are bounded by $10/2^k$.

For the unedited samples the sign count gives $\exp[O(N\log N)]$ possible paths. For edited samples use the same six-coordinate sign encoding in the **edited** birth labeling. Unchanged pairs point forward if comparable. Specify additionally at most $Nr_N$ exceptional pairs and their edited status. This costs $O(N\log^2 N)$ extra bits. Thus
$$
 Q_N(G_N)\le \exp[O(N\log^2 N)]\,(10/2^k)^{\varepsilon N/5}
 \le \exp[-c_T N^{4/3}].
$$

The events used above all have reference probability tending to one. Typical unedited chronological paths also pass the original tests with probability tending to one. For fixed early ranks the first few time coordinates approach zero, so the probability of a comparable pair there tends to zero. Beyond any fixed rank the original summable false-rejection bound has arbitrarily small tail. This makes the distinction between support and probability particularly sharp.

For $T>\pi$ the separate half-past cap already excludes typical samples, since $V(T)/T>1/2$ near the terminal tip. For $T\le\pi$ the same competing alternatives remain available if the cap alone is removed and the pre-filter amplitudes are unchanged. Replacing the cap therefore cannot repair this probability obstruction by itself.

## 5 · How big a repair would be needed?

Suppose a replacement kernel multiplies any specified late conditional probability by at most a common factor $A$, on every prefix, including prefixes the original law never reaches. It must preserve zeros for this comparison. Let all earlier transitions change arbitrarily. Each target path still has a suffix probability at most $(10A/2^{3600})^{1966}$. Repeating the same count gives
$$
 \widetilde Q_N(\text{tested family})\le A^{1966}\,2^{-385064}.
$$
Reaching probability $1/2$ at that size needs $\log_2 A\ge385063/1966=195.8611\ldots$, or $A\ge9.12\times10^{58}$. Alternatively a late transition with zero reference probability can receive mass. This is a lower bound on the largest amplification, with no guarantee of sufficiency. The family need not have exactly 50% probability under the reference experiment. One half is a proposed recovery target.

The asymptotic estimate excludes any uniformly bounded per-step likelihood-ratio repair. More generally, a new path law assigning mass $q$ to the tested set needs relative entropy at least $q\log(1/Q_N(G_N))-\log 2$ from the old law, by grouping histories into the event and its complement. In the limit, nonvanishing mass therefore costs at least order $N^{4/3}$ in this comparison.

**What to change.** The large rival was allowed to take an entire early spatial slab as its past. The weak rivals could then add an arbitrary subset of the exposed frontier. The local jump test lacks a requirement that a past have the shape of the causal past of **one point**. An informative next model would constrain that shape before applying the harmonic weights. A finite reference kernel can be defined from relative volumes of the point configurations realizing each prefix, with a specified duration and terminal size. It recovers the reference by construction and imports the target geometry. It is a benchmark for a microscopic derivation, not a solution to that derivation.

**Scope.** Reject the selected harmonic kernel as a direct generator of the independent round-slab order ensemble. Retain the jump test as a possible diagnostic. The conclusion does not identify a typical alternative phase, exclude correlated discretizations with different fine structure, rule out a coarse four-dimensional regime, decide general Lorentzian geometries or by itself refute the conditional prefix-clock theorem. No exotic manifold was simulated. The negative probability result does not depend on the exotic-sphere preprints being correct.

## Verification

The [Lean audit](scripts/CheckCausalSmoothTypicality.lean) checks 13 statements using the current project. They include the bound for the actual selected child, propagation through the recorded path measure, the family bound with explicit hypotheses, the numerical exponent, and auxiliary finite inequalities. Only standard Lean axioms were reported. The geometric witness construction, Warren count, concentration, passage to the limit and interpretation of the numerical samples remain analytic or computational. No new law was installed in the simulator.

~~~sh
python3 scripts/causal_smooth_typicality.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/CausalSmoothTypicality.olean UnifiedTheory/Audit/CausalSmoothTypicality.lean
lake env lean scripts/CheckCausalSmoothTypicality.lean
~~~

The Python run requires NumPy, a C++17 compiler and the adjacent scripts. It recomputes the samples from the seeds. The Lean commands assume the existing project and compiled imports, including [CausalSmoothSelection](UnifiedTheory/Audit/CausalSmoothSelection.lean).
