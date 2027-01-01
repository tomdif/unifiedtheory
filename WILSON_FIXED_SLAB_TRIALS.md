# A fixed number of layers cannot solve the full Wilson heat-bath trial problem

24 December 2026 AST · Proof for review · [Poisson test](WILSON_SEAM_POISSON.md) · [Averaged readings](WILSON_FIXED_SLAB_READINGS.md) · [Gemini Route D Wave 54](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE54_FULL4D_LEAKAGE_AND_BLOCK_TILINGS.md)

## 1. The obstruction

Take the ordinary periodic $SU(2)$ Wilson law of [the two-seam test](WILSON_SEAM_POISSON.md#1-single-box) on time $2L$ and spatial side $4L$. Write $V=(4L)^3$. The plaquette coefficient is $b>0$ except for the two temporal steps immediately before slices $0,L$, where the crossing faces have coefficient $g=bs$, $0\le s\le1$. Let $Y$ be the sum of the $6V$ crossing readings with coefficient **$b$**. Put $X=Y-\mathbb E Y$. The model keeps the temporal links. All heat baths here update **one link** at a time.

Let $E_i$ be the conditional mean integrating link $i$, $Q_i=I-E_i$, $H=\sum_i Q_i$ and $\mathcal D(f)=\sum_i\|Q_i f\|^2$. The norms use the actual Wilson law. For an integer $w\ge0$ the allowed slab at a seam consists of the two incident spatial slices, $w$ more spatial slices on either side, and all temporal links joining consecutive slices in this interval. Take the union of both slabs and let $\mathscr S_w$ be all square-integrable functions of these variables, with unrestricted spatial dependence. The two slabs need not enter additively.

**Claim.** For each fixed $w$ and $0<b_- \le b\le b_+<\infty$ there is a $c>0$ independent of $b,s,L$ such that, on sufficiently large boxes,
$$
 \boxed{\quad
 \|H f-aX\|^2\ \ge\ c\,[\mathcal D(f)+a^2\|X\|^2]
 \quad(f\in\mathscr S_w\text{ gauge invariant},\ a\in\mathbb R).
 \quad}                                                               \tag{1}
$$
In particular $\inf_{f\in\mathscr S_w}\|H f-X\|^2\ge c' V$ with $c'>0$, even without gauge invariance of $f$. Indeed averaging over all vertex gauges commutes with each $Q_i$, preserves the support restriction, fixes $X$ and is an orthogonal projection. The source variance is bounded below in §2.

This estimate excludes a whole class of proposed trial functions. In the [variational identity (5)](WILSON_SEAM_POISSON.md#2-proof-and-exact-variational-identity) the unshifted residual at a trial $h$ is $X-H(H+2\eta)h$. If $h\in\mathscr S_w$, use $f=(H+2\eta)h\in\mathscr S_{w+1}$. Its squared residual alone costs at least a positive constant times $V$, uniformly in $s$, even if the choice of trial varies with $s,L,\eta$. Thus the absolute tolerance of the test cannot hold at fixed $b,w$ and arbitrarily large $L$. Likewise $\|X-(H+\eta)f\|+\eta\|f\|\ge\|X-Hf\|$ in the direct shifted test.

The constants in (1) may deteriorate with $w$ and $b_+$. The proof gives no obstruction to increasing the trial depth, changing the dynamics or estimating the signed covariance directly. In particular it is consistent with a positive physical lattice gap.

### Correction to the boundary expansion

In Wave 54 §1.1 let $H_1$ act on seam temporal links, $H_2$ on the remaining links and $H_\partial$ just on the four boundary spatial slices. For $h\in\mathscr S_0$ one has $H_2 h=H_\partial h$ and $H_2H_1 h=H_\partial H_1h$. However the term $H_2^2 h$ equals $H_2 H_\partial h$. In general the term
$$
                    (H_2-H_\partial)H_\partial h                         \tag{2}
$$
is missing from (1.1) there. A first conditional expectation can use the next spatial link in time. For a test depending on one boundary spatial link, the update at its outward copy sees that new dependence. The injectivity proof in §3 implies that (2) is nonzero for a nonconstant single-link test, by taking its inner product with $H_\partial h$ and using positivity. One can also take a boundary spatial plaquette for a gauge-invariant example. At $s=0$ the endpoint estimate based on $(2I+H_2)$ acting on a fixed bilinear seam mode can still use positivity of **$H_2$** in the square. The proof below works at all seam strengths and treats every trial of the stated support.

## 2. A source condition

It suffices to prove (1) for any centered, gauge-invariant reading $X$ of the central pair of slices at each seam and their joining links with the following properties. For a real scale $A>0$ independent of the configuration require
$$
 \|X\|^2\ge c_0 A^2 V,\qquad
           \sup_i\|Q_i X\|_\infty\le C_0 A .                            \tag{3}
$$
Here $A$ can depend on parameters. Also require that, varying any one link $i$ alone, the family $A^{-1}Q_i X$ is uniformly equicontinuous in $i$'s coordinate over the remaining data and volumes. This restriction only concerns the single coordinate being varied. Smoothness and a uniform first derivative bound there suffice.

For the original $X$ use $A=b$. At most six terms use one link. The derivative in that link of $E_iY$ is zero. For the variance, one can select at least $c_1 V$ crossing plaquettes such that no plaquette touches links of two selected ones. For instance select one orientation on one seam, with starting spatial positions separated by four along the sublattice of step four. Condition on all links except the four links in each selected square. The squares are then independent, with conditional densities bounded below relative to product Haar by $e^{-48 b_+}$ per square, since there are at most 24 incident plaquettes. The reading is additive in the blocks. On one block the Haar component with every link active is exactly $b\operatorname{Re}U_p$, with squared norm $b^2/4$. The other plaquettes omit at least one of these links. Comparing the variance infimum over constants with Haar proves (3).

## 3. Transmission to an outward link

Let $i$ be a spatial link and $j$ its translate one step outwards in time, across an ordinary step of coefficient $b$. Conditional on every other link, with probability Haar on $x=U_i,y=U_j$, the pair density is proportional to
$$
              \exp(v\cdot x+v'\cdot y+b\,x^\top O y),                    \tag{4}
$$
with bounded fields and $O$ orthogonal. The common face is unique. The field lengths are at most $5b_+$. All one- and two-link conditional measures are uniformly equivalent to the corresponding product Haar measures. Write $P_i$ for **Haar** averaging in $i$, $T_i=I-P_i$. Its $L^2$ operator norm is uniformly bounded, and $\|T_i f\|\le C\|Q_i f\|$ because $T_i E_i=0$. Let $\Pi_{i,m}$ be the Haar projection onto the nonconstant spherical harmonics of degrees at most $m$ at link $i$.

Suppose $f$ omits $j$. The action of $E_i$ on its dependence on $x$ is the normalized kernel
$$
 (K u)(y)=\frac{\int e^{v\cdot x+b x^\top O y}u(x)\,d\sigma(x)}
                        {\int e^{v\cdot x+b x^\top O y}\,d\sigma(x)} .
$$
If $Ku$ is constant, subtract this constant from $u$. The unnormalized transform of $e^{v\cdot x}u(x)$ after that subtraction vanishes. The kernel $e^{b x\cdot y}$ is injective on $L^2$ of the sphere for $b>0$. Indeed its quadratic form is the sum of $b^n/n!$ times squared tensor moments over all $n\ge0$. Vanishing forces orthogonality to all polynomials, dense by Stone–Weierstrass. An orthogonal change of output variable preserves injectivity. Therefore $(I-P_j)K$ is injective on Haar-mean-zero input.

For every finite $m$ and $\varepsilon>0$ this gives a uniform constant $C_{m,\varepsilon}$ such that for $f$ omitting $j$,
$$
     \|\Pi_{i,m}T_i f\|^2\le
                 \varepsilon\|T_i f\|^2+C_{m,\varepsilon}\|Q_j E_i f\|^2.       \tag{5}
$$
In the Haar pair norm, failure would give unit mean-zero inputs, with low projection bounded away from zero but $(I-P_j)K$ output tending to zero. Take a weakly convergent subsequence and convergent parameters in the compact set of (4). The kernels converge in Hilbert–Schmidt norm. The limit is in the kernel and hence zero, contradicting convergence of the finite-dimensional projections. Passing to conditional norms costs fixed constants, absorbed by choosing the original $\varepsilon$ smaller. Use $\|T_j E_i f\|\le C\|Q_j E_i f\|$ on the output, where the constant input part is killed. Integrate over the exterior. No bounded inverse on the whole space has been used.

## 4. A normalized contradiction

If (1) fails along boxes with $L\to\infty$, choose real trials and scalars normalized so that
$$
       X'=aX,\qquad \mathcal D(f)+\|X'\|^2=1,\qquad
                     e=Hf-X',\quad\|e\|\longrightarrow0 .              \tag{6}
$$
The result for complex functions follows by separating real and imaginary parts. Write $u_i=Q_i f$. We have $\|Hf\|\le1+o(1)$, $\sum_i\|u_i\|^2\le1$ and $|a|A=O(V^{-1/2})$ by (3). Thus $\mathcal D(X')=O(1)$. All asymptotics in the proof use only this normalization.

Let $N(i)$ be the other links sharing a face with $i$, $N[i]=N(i)\cup\{i\}$. The degree is at most 18. For $k\notin N[i]$ the conditional projections commute, so
$$
 \langle u_i,u_k\rangle=\|Q_k u_i\|^2,\qquad
 \sum_i\sum_{k\notin N[i]}\|Q_k u_i\|^2=O(1),\qquad
 \sum_i\sum_k\|Q_k u_i\|^2=O(1).                                     \tag{7}
$$
The middle assertion follows by expanding $\|Hf\|^2$ and bounding the sum of absolute neighboring products by $18\mathcal D(f)$. The last follows by the degree bound. In particular $\|\sum_{i\in I}u_i\|=O(1)$ for every subset $I$.

Say that a set $I$ is controlled along the sequence if $\sum_{i\in I}\|u_i\|^2=o(1)$. On every controlled set we also have
$$
             \sum_{i\in I}\sum_{k\notin N[i]}\|Q_k u_i\|^2=o(1).        \tag{8}
$$
Indeed pair $\sum_{i\in I}u_i$ with $Hf=X'+e$. The $e$ term tends to zero by (7) and the $X'$ term tends to zero by Cauchy on $\sum_{i\in I}\langle u_i,Q_i X'\rangle$. The diagonal and neighboring terms are $o(1)$ by Cauchy and bounded degree, leaving exactly the left side.


## 5. Moving the estimate through one layer

Start outside the slabs, where $u_j=0$. Work inwards towards each seam. Let $I$ be the current spatial layer and $J$ its outward spatial translates, with $i=i(j)$ the matching inner link. Assume $J$ and all links in $N[j]\setminus\{i\}$, for $j\in J$, form a controlled set. This is true at the first step, and we will verify it at subsequent steps. We always have $Q_j X'=0$ on $J$.

### A single inward contribution

Set $t_j=Q_j u_{i(j)}$. We have
$$
              \sum_j\|t_j\|^2=O(1),\qquad \Big\|\sum_j t_j\Big\|=O(1) .        \tag{9}
$$
Here and below $j$ ranges over $J$. For the second bound the near pairs cost a bounded multiple of the first sum. For $k\in J\setminus N[j]$,
$$
 \langle t_j,t_k\rangle=\langle Q_k t_j,Q_j t_k\rangle,\qquad
                   \|Q_k t_j\|\le\|Q_k u_{i(j)}\|.
$$
Apply the two-square inequality, injectivity of $j\mapsto i(j)$, and (7).

Pair $\sum_j t_j$ with $Hf$. This tends to zero by (6), (9) and $Q_jX'=0$. Its part with $k\in N[j]\setminus\{i(j)\}$ costs $o(1)$ by the assumed control. For $k\notin N[j]$ use
$$
         \langle t_j,u_k\rangle=\langle Q_k t_j,Q_k u_j\rangle .
$$
Cauchy, (7) and (8) show that this part is $o(1)$ too. The remaining part is $\sum_j\langle t_j,u_{i(j)}\rangle=\sum_j\|t_j\|^2$. Consequently
$$
         \sum_j\|Q_j E_{i(j)} f\|^2
           =\sum_j\|u_j-t_j\|^2=o(1).                                 \tag{10}
$$
This step avoids summing the errors $\|Q_j e\|^2$ directly. Their sum could be large for an error involving many coordinates.

For each pair replace $f$ by $P_j f$ when using (5). The total squared change in these separate functions is bounded by $C^2\sum_j\|u_j\|^2=o(1)$. Uniform bounds on the projections transfer (10) and the conclusion of (5) through this replacement. Since $\sum_i\|T_i f\|^2=O(1)$, first take the limit at fixed $m,\varepsilon$, then send $\varepsilon$ to zero. We get
$$
                \sum_{i\in I}\|\Pi_{i,m} T_i f\|^2=o(1)
                        \qquad\text{for every fixed }m.               \tag{11}
$$

### What high degrees can contribute

Put $v_i=T_i f$ for $i\in I$. We use (11) three times. In each use, replace a uniformly bounded and equicontinuous family on $S^3$ by bounded-degree polynomials with uniform error $\varepsilon$. This is possible by compactness of the family closure and density of polynomials. The low part paired with $v_i$ costs a constant times $\|\Pi_{i,m} v_i\|$ in its Haar coordinate norm because the Haar mean of $v_i$ vanishes. The other part costs $\varepsilon$ times the full norm. Haar coordinate norms may be integrated over the actual law of the other links and compared to the full norm by uniform density bounds.

1. Conditional densities in $i$ form such a family with bounded fields. It follows that $\sum_{i\in I}\|E_i v_i\|^2=o(1)$.
2. The same argument applies to the density times $(Q_i X)/A$. Using $u_i=Q_i v_i$, $|a|A=O(V^{-1/2})$, and $|I|=O(V)$ gives
$$
                \sum_{i\in I}|\langle u_i,X'\rangle|=o(1).             \tag{12}
$$
3. For $k\in N(i)$ put $r_{ik}=T_k P_i f$. This omits $i$ and $\|r_{ik}\|\le C'\|u_k\|$ since the Haar projections commute. We claim
$$
              \sum_{i\in I,\,k\in N(i)}
                      |\langle v_i,E_k r_{ik}\rangle|=o(1).           \tag{13}
$$
Indeed condition on all links except $i,k$. The joint density is of the form (4) with the common coefficient now allowed to lie in $[0,b_+]$. The function $E_k r_{ik}$ as a function of $x=U_i$ is smooth with its value and first derivatives bounded by a constant times the Haar $L^2$ norm of $r_{ik}$ in $U_k$. This follows by differentiating the conditional density with uniformly bounded parameters. The same bounds hold after multiplying by the joint density with $U_k$ fixed. Divide by that Haar norm when nonzero, use the approximation just described in $x$, and integrate in $U_k$ and the exterior. Cauchy and uniform equivalence give a bound
$$
 C_m\|\Pi_{i,m}v_i\|\|r_{ik}\|+C\varepsilon\|v_i\|\|r_{ik}\|
$$
per pair. Sum by Cauchy and bounded degree, use (11) and send $\varepsilon$ to zero.

For a neighboring pair one now has the exact identity
$$
 \langle u_i,u_k\rangle=
     \|Q_k v_i\|^2-\langle E_i v_i,Q_k v_i\rangle
                          -\langle u_i,E_k r_{ik}\rangle .           \tag{14}
$$
Indeed $Q_k f=Q_k v_i+Q_k r_{ik}$ and $r_{ik}$ omits $i$. The sum of the absolute values of the last two terms is $o(1)$ by 1, 3 and $u_i=v_i-E_i v_i$. Hence the neighboring products with first index in $I$ have total at least $-o(1)$. All remote products are nonnegative.

Finally $\langle\sum_{i\in I}u_i,Hf\rangle=o(1)$ by (6), (7), (12). Its diagonal is $\sum_{i\in I}\|u_i\|^2$, and the other terms cost at worst $-o(1)$. Thus the current spatial layer is controlled. This argument needs no uniform inverse for the compact one-link transform on high degrees.

### The temporal links

At a vertex on this layer there is only one inward temporal link. All other incident links are now controlled. For gauge-invariant $f$ the squared conditional residual at this inward link is bounded by a constant times the sum of squared conditional residuals at the other incident links, in the integrated norm. To prove it, fix the rest and first use product Haar on the eight incident links. Averaging over the other seven leaves a function of one link invariant under all multiplications at this vertex. It is constant. Product variance in those seven coordinates therefore bounds the full variance on the eight, which bounds the conditional variance at the remaining one. Compare both sides with Wilson variance by the variational infimum over constants or over functions omitting one coordinate. The density ratio on this fixed star is uniformly bounded in terms of $b_+$. Summing over the layer costs only a fixed multiplicity.

Consequently the inward temporal links are controlled as well. On moving one step inwards, the only uncontrolled neighbor of each previous spatial link is its matching spatial translate. This follows by listing the purely spatial faces and the two temporal faces at the link. This verifies the induction hypothesis. At the central two slices one uses the same argument from both sides, including the temporal links of the seam.

## 6. Consequence

There are a fixed number of layers. At the end $\mathcal D(f)=o(1)$. But by (6)
$$
 \|X'\|^2=\langle X',Hf\rangle+o(1)
          \le\sqrt{\mathcal D(X')\mathcal D(f)}+o(1)=o(1),
$$
contradicting normalization. This proves (1).

The [averaged-reading application](WILSON_FIXED_SLAB_READINGS.md) verifies (3) also after taking the conditional mean of $Y$ on the two seams on an explicit nonzero interval. In that application the **generator still acts on the original four-dimensional variables**. Integrating out variables in the generator changes its neighboring pairs. The proof above uses finite interaction range and does not silently extend to that case.

