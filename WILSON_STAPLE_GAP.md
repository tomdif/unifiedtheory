# Using the exterior of a square in the four-dimensional Wilson gap estimate

24 December 2026 AST · Proof for review · [Local argument](WILSON_FOUR_LINKS.md) · [Local verifier](scripts/wilson_staple_gap.py) · [Integer witnesses](data/wilson_staple_gap.json) · [Geometry and scalar verifier](scripts/wilson_staple_geometry.py) · [Exact constants](data/wilson_staple_geometry.json) · [Lean deductions](UnifiedTheory/Audit/WilsonStapleGap.lean)

## 1. Result

For the four-dimensional $SU(2)$ Wilson measure with probability Haar and weight
$$
           \prod_p\exp(b_p\operatorname{Re} U_{\partial p}),\qquad
                 0\le b_p\le B=0.700,\qquad \operatorname{Re}U=\operatorname{Tr}U/2 ,
$$
the conditional heat bath with rate one per link has gap at least **$0.021$ on all centered functions** on every torus with periods at least 16, and on every finite free box. In the same volumes bounded local observables cluster in each coordinate at every lattice rate up to **$0.2835$**. Thus with homogeneous weights the physical transfer gap on spatial tori of sides at least 16 is at least $0.2835$ per tick. The reflected infinite-volume cyclic spaces obtained from periodic or free local limits also have this lattice gap. These conclusions do not assume a unique infinite-volume Gibbs state at these couplings. Arbitrary fixed boundaries are outside this result. The [preceding $0.660$ proof](WILSON_FOUR_LINKS.md) does allow them on vertex rectangles.

The new step is to let a local four-link estimate deteriorate when the surrounding staples align. We bound the cost of that alignment using positive terms from links that do **not** share a plaquette, by averaging over sets of five and six simultaneous conditional updates. This is a fixed-spacing result. It leaves open the weak-coupling and continuum problems.

## 2. Local estimate with unequal fields

Use the notation, kernel estimates and nine matrix tests of [the four-link proof §§2–3](WILSON_FOUR_LINKS.md#2-four-links-and-the-extra-tests). At the four links $i$ of a face $p$, let $H_{p,i}$ be the exterior field, the sum of the five other three-edge paths (staples) with the corresponding plaquette coefficients and orientation. Its value represents a linear form on the real unit three-sphere. Put
$$
 q_{p,i}=|H_{p,i}|^2/(5B)^2,\qquad
 Z_p=\min_{i\in p}\frac13\sum_{j\in p,\ j\ne i}q_{p,j}.
$$
For every fixed exterior the following estimates hold, with $E_i$ conditional expectation integrating only link $i$ and $Q_i=I-E_i$:
$$
 \boxed{\quad h_p^2\ge \mu_p h_p,\qquad
 h_p=\sum_{i\in p}Q_i,\qquad \mu_p=0.863-0.060 Z_p .\quad}           \tag{1}
$$
The cosine between conditional centered single-link spaces on a cofacial pair is at most $c_*=0.173$.

### Local certificate and the four unequal singleton norms

[The replay](scripts/wilson_staple_gap.py) bisects the four field lengths in units $1/1024$ from $[0,3584/1024]^4$. It raises the local target to the value from the three smallest **lower** endpoints of each box, rounded upward to a multiple of $10^{-8}$. This stays below 1. For each cofacial pair, the two actual tilted field lengths lie in the enclosing intervals in [the companion proof §6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/proof.md#6-centering-the-kernel-and-bounding-its-second-singular-value), clipped to $[0,6B]$. Cover those intervals by tiles of width $64/1024$, clipped at the last tile. The [radial argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/pair.md) as in the preceding proof gives $C_{ij}$ individually, taking the smaller of this and the direct tensor estimate. The largest radial bound over all 2,346 unordered tile pairs is at most $0.17228688$. All numerical maximum correlations and squared projection bounds are rounded up on the $10^{-8}$ grid.

In (L1) and the additional matrices use uniform $C,T,R$ as before. Retain separately the six symmetric $R_{ij}$ and the four values of each of
$$
 d_i=\frac13\sum_{j\ne i}D_{ij},\qquad q_i=Q^{\rm corr}_i .
$$
These last numbers bound squared norms of projections of singleton functions and are distinct from the geometric quantities $q_{p,i}$. In the hypothetical limiting slow mode of the local argument, write $x_i=\|F_i\|$ **before** the permutation average. Thus $a=x^\top x/4\le1$. Replace the three entries $Sa,Da,Qa$ in (L1), wherever used, by
$$
 \frac14x^\top(R_{ij}/3)x,\quad
 \frac14\sum_i d_i x_i^2,\quad
 \frac14\sum_i q_i x_i^2 ,                                         \tag{2}
$$
with zero diagonal in $(R_{ij})$. The first estimate bounds the averaged cross product of the singletons directly. The other two integrate the projection bounds row by row. All three are upper bounds in the same diagonal entries as before. The extra conditional test uses $R^2$ independently and is unchanged.

For each box use the stored integer vectors and add their quadratic forms, first setting the three expressions (2) to zero. Denote the result by $\ell_0+\ell_a a+\sum_z\ell_z z$, where $z$ runs through $b,r,s,d,e$ of the proof of (L1). Let $w_R,w_D,w_Q$ be the nonnegative coefficients of the three omitted expressions. In particular $w_D$ includes the term with $1-C$ from the fourth test. Set
$$
 L=\ell_0+\sum_z|\ell_z|,\qquad M=\ell_a I+
       w_R(R_{ij}/3)+\operatorname{diag}(w_D d_i+w_Qq_i).
$$
The replay verifies $L<0$ and $-(L I+M)>0$ by all four leading minors, using rational arithmetic. The original sum of quadratic forms is bounded above by
$$
  L+\tfrac14x^\top Mx=L(1-a)+\tfrac14 x^\top (L I+M)x<0
$$
including $x=0$. This contradicts positivity. Every internal vertex of the stored tree calls the full symmetric subdivision rule from the companion calculation. There are 5,437 boxes and 5,006 leaves. The new argument permits the field maximizing a two-site contribution to differ from the one maximizing a single-site projection bound, without paying both maxima independently. As before the local gap follows by continuity in the central plaquette coefficient.

## 3. The positive terms from other links

Work on a torus. On $\mathcal K=\bigoplus_i\operatorname{ran}Q_i$ let $df=(Q_i f)_i$ and
$$
 (B_1 v)_{ij}=P_{ij}(v_i-v_j)\quad (i<j),\qquad
 A=dd^*+B_1^*B_1 ,
$$
where $P_{ij}$ projects onto the intersection of the two ranges. Denote by $K_i$ the set containing $i$ and the 18 other links on its six plaquettes. For $e\notin K_i$, the two update projections commute and $P_{ie}v_i=Q_e v_i$. Write
$$
 E_i'= \|v_i\|_2^2,\qquad S_i=\sum_{e\notin K_i}\|Q_e v_i\|_2^2,\qquad
 Y_i=\frac1{18}\sum_{p\ni i}\sum_{j\in p\setminus\{i\}}
                 \mathbb E[q_{p,j}|v_i|^2] .
$$
The [local link-space argument](WILSON_FOUR_LINKS.md#4-summation-and-a-direct-decay-estimate) applies conditionally, since on the complement of local gradients $2(1-3c_*)/(1-c_*)>0.863$. Thus $A_p\ge\mu_p I$ on all four components. Summing, each diagonal identity was counted six times, and the noncofacial diagonal terms remain in full. The minimum defining $Z_p$ is no larger than the average excluding any chosen $i$. Hence
$$
       \langle v,A v\rangle
       \ge\sum_i\left(0.178 E_i'-0.360Y_i+S_i\right).                \tag{3}
$$
The task is to control $Y_i$ even for $v_i$ highly concentrated on unfavorable exteriors.

## 4. The one-link estimates

Write $m(r)$ for the magnitude of the mean on $S^3$ with density proportional to $e^{r x_0}$. By [the character formula](../yang_mills_mass_gap/circle/plaquette_gap_20261211/proof.md#5-the-two-variable-kernel), $m=I_2/I_1$ and $m$ increases by the variance identity. For $r\le4.2$ we use
$$
 \|\operatorname{Cov}(X)\|\le1/4,\qquad
 m(r)^2\le 0.452,\qquad
 m(r)^2\le 0.103+0.44(r/4.2)^2 .                                  \tag{4}
$$
Here $X$ is the full real quaternion. The transverse variances are $m(r)/r$ and the axial one is $1-3m(r)/r-m(r)^2$ by the radial Hessian and the trace. Use the continuous limits at zero. From the power series for $I_\nu$, $I_{\nu+1}/I_\nu=r/(2(\nu+1)+r I_{\nu+2}/I_{\nu+1})$. Consequently $r/(4+r^2/6)\le m(r)\le r/4$. The lower bound gives axial variance at most $1/4$ since, for $x=r^2$,
$$
  3(4+x/6)+x-\tfrac34(4+x/6)^2=x(24-x)/48\ge0.
$$
For the other two estimates use the positive upper convergent
$$
      m(r)\le r\Big/\Big(4+\frac{x}{6+x/(8+x/(10+x/12))}\Big) .
$$
Substitute $r=4.2$ for the constant bound, using monotonicity of the true mean. For the linear bound clear the positive denominator and set $t=x/(4.2)^2$. The [exact verifier](scripts/wilson_staple_geometry.py) expands the resulting polynomial in the Bernstein basis on each of 16 equal subintervals of $[0,1]$. All coefficients are positive. This suffices since the basis is nonnegative and sums to one.

## 5. A simultaneous update

Take $n=5$ or $6$ paths of length three bypassing a fixed edge. Select one link on each path, all outside $K_i$, no two on a common face. Condition on all other links. Each plaquette uses at most one selected link, so the selected links are independent. The paths at that edge are disjoint in their links. The signed staple vectors $X_a$, including the ratio of their plaquette coefficient to $B$, are therefore independent under this conditioning. Each is a fixed orthogonal transform of its selected link times a scalar of magnitude at most one. Put
$$
 q=\left|\frac1n\sum_a X_a\right|^2,\qquad
 u_e=|\mathbb E_e U_e|^2 ,
$$
where $\mathbb E_e$ integrates the one link conditionally. With $e_a$ the selected links, the squared lengths of the conditional means $m_a$ of $X_a$ are at most $u_{e_a}$, each measurable outside the selected set. With a bar for the simultaneous conditional expectation,
$$
   \bar q\le\frac1n+\frac{n-1}{n}\frac1n\sum_a u_{e_a},\qquad
   \operatorname{Var}(q\mid\mathrm{rest})\le
           V_n=\frac{n-1}{n^3}\big((n-1)0.452+1/2\big).             \tag{5}
$$
For the mean, bound twice a cross product by the sum of the squared norms. For the variance put $z_a=X_a-m_a$. The individual squared lengths of the $X_a$ are constant under conditioning. Consequently
$$
  q-\bar q=\frac2{n^2}\left[
    \sum_a z_a\cdot\sum_{b\ne a}m_b+\sum_{a<b} z_a\cdot z_b\right].
$$
The terms indexed by singletons and unordered pairs are mutually orthogonal by independence and centering. The first kind has second moment at most $(n-1)^2(0.452)/4$ by (4). The second has second moment at most $1/4$ by conditioning on one variable and using $\mathbb E|z_b|^2\le1$. This proves (5).

In the next inequalities fix $i$ and abbreviate $v=v_i$, $E=E_i'$, $S=S_i$. For one selected set let $D=\|v-\bar v\|_2^2$. Decomposing $v$ into its conditional mean and the difference, using (5) for the mixed term and $q-\bar q\le1$ for the squared difference, gives
$$
    \mathbb E[q|v|^2]\le\mathbb E[\bar q |v|^2]+2\sqrt{V_n E D}+D .
$$
Independence under conditioning gives $D\le\sum_a\|Q_{e_a} v\|^2$ by the product variance inequality, or by simultaneously diagonalizing the commuting mean projections. Average over any list of $N$ such sets, with repetitions allowed. If any one link appears at most $pN$ times, then the average of $D$ is at most $p S$. Cauchy–Schwarz gives the resulting bound
$$
       \frac{E}{n}+\frac{n-1}{n}U+2\sqrt{V_n p}\sqrt{ES}+pS,          \tag{6}
$$
where $U$ is the mean of $\mathbb E[u_{e_a}|v|^2]$ over the $nN$ occurrences. No assumption about $v$ being typically distributed is used.

## 6. Three further rounds and the geometry

The initial list contains the 18 marked pairs $p\ni i$, $j\in p\setminus\{i\}$. Use the five paths at $j$ other than the one in $p$, choosing the opposite link parallel to $j$ on each. The left side is $Y_i$. For any resulting occurrence of an edge $f$, its one-link field has length $6B\sqrt{q}$, where $q$ now uses all six paths at $f$. Thus by (4),
$$
                         u_f\le0.103+0.44 q.
$$
Repeat (6) with $n=6$ for this next list. Do so at three levels after the first five-path level. Every time the forbidden set is the **original** $K_i$.

Here are exact counts with multiplicities. The last column is the maximum occurrence count divided by the number of updates, before multiplying by the number of paths.

| Paths per update | Updates | Link occurrences | Distinct selected links | Maximum count | $p$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 18 | 90 | 78 | 2 | $1/9$ |
| 6 | 90 | 540 | 256 | 6 | $1/15$ |
| 6 | 540 | 3240 | 662 | 18 | $1/30$ |
| 6 | 3240 | 19440 | 1356 | 90 | $1/36$ |

For reproducibility, fix the positive link at the origin in axis 0. List the paths around $(x,a)$ in increasing perpendicular axis $b$, then signs $-1,+1$. In each path first try the parallel link shifted by the signed perpendicular step, then the arm at $x$, then the arm at $x+\hat a$. Choose the lexicographically first list of indices avoiding $K_i$ and avoiding any common face between selected links. The verifier checks existence, the incidence of each square, and all exclusions on every update. The lifted vertices lie in $[-5,6]^4$, so periods at least 16 introduce no new coincidences or cofacial pairs. Symmetry covers all choices of the original link.

Start at the bottom with $U_3\le0.452 E$. For $j=2,1,0$ let $U_j$ denote the mean over the edges fed into the corresponding six-path round. With $p_0=1/15,p_1=1/30,p_2=1/36$, apply
$$
 U_j\le0.103 E+0.44\left(E/6+(5/6)U_{j+1}+
                       2\sqrt{V_6 p_j}\sqrt{ES}+p_j S\right).
$$
The initial round gives
$$
 Y_i\le E/5+(4/5)U_0+2\sqrt{V_5/9}\sqrt{ES}+S/9
     \le 0.43 E+0.25\sqrt{ES}+0.15 S .
$$
All roundings are upwards. For example $V_5<0.074$, $V_6<0.064$, and the four mixed coefficients before the outer factors are at most $0.182,0.131,0.093,0.085$. Substituting into (3) and minimizing the quadratic in $\sqrt S$ gives
$$
 \langle v,Av\rangle\ge
 \left(0.178-0.36\cdot0.43-\frac{0.09^2}{4(1-0.36\cdot0.15)}\right)
 \sum_i E_i'=\frac{99611}{4730000}\|v\|^2>0.021\|v\|^2
$$
for $v\ne0$.

## 7. Physical decay and replay

Since $Ad=dH$ and $d^*d=H$, the last bound implies $H^2\ge0.021 H$. The full finite-volume density is strictly positive, so constants are the only zero modes. By the [weighted inverse argument](WILSON_FOUR_LINKS.md#4-summation-and-a-direct-decay-estimate) the decay threshold is at least
$$
              \operatorname{arcosh}(1+0.021/(3\cdot0.173))>0.2835 .
$$
Use the distance to one support in the signed coordinate or the wrapped coordinate on a cycle. A free box is realized by deleting all other plaquettes in a sufficiently large torus, giving a product with spectator Haar variables. For finite spatial tori let the time period grow. The positive compact transfer has strictly positive kernel after one-step Haar gauge averaging, so its simple top eigenvalue gives the limit of slice correlations. In particular a bounded excited eigenfunction divided by the strictly positive top eigenfunction gives a centered reading with correlation $(\lambda/\lambda_0)^n$ for its positive eigenvalue $\lambda$. The uniform correlation estimate implies the claimed spectral upper bound on this ratio. Equivalently use the reflected cyclic space as in the preceding proof. For infinite-volume local limits the estimate passes to fixed continuous local readings by weak convergence. Use reflection-symmetric exhausting volumes for the reflection forms and the usual translation-invariant periodic limits. The spectral argument applies whenever those limits give a translation-invariant reflected space.

~~~sh
python3 -B scripts/wilson_staple_gap.py --bits 192
python3 -B scripts/wilson_staple_gap.py --bits 320
python3 -B scripts/wilson_staple_geometry.py
~~~

Both precisions replay the same 5,006 witnesses. The script requires python-flint and the four hashed files of the sibling project used by [the preceding verifier](scripts/wilson_four_links.py). It needs no optimization software. The [geometry and scalar checks](scripts/wilson_staple_geometry.py) use integers and rationals. [WilsonStapleGap.lean](UnifiedTheory/Audit/WilsonStapleGap.lean) checks 16 deductions including the recurrence and final square completion. The [axiom queries](scripts/CheckWilsonStapleGap.lean) only audit the Lean statements. The finite certificate and analytic argument are separate parts of this proof.
