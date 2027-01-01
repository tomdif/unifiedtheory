# The fourth trace of a Wilson plaquette overlap kernel

31 December 2026 (New York) · Conditional proof for review · [Slice comparison](WILSON_SLICE_MIXTURES.md) · [Two layers](WILSON_SEAM_FLUCTUATIONS.md) · [Larger exponents](WILSON_REPLICA_EXTENSION.md) · [Pair stability](WILSON_REPLICA_BALANCE.md) · [Checks](scripts/check_wilson_replica_moments.py) · [Record](data/wilson_replica_moments.json) · [Lean](UnifiedTheory/Audit/WilsonReplicaMoments.lean)

## 1. Statement and inputs

Use the ordinary periodic isotropic $SU(2)$ Wilson integral with time $N$, spatial sides $2N$, $128\mid N$, $S=(2N)^3$, $b\asymp\log N$, all electric sectors and half-traces $W_f$. Draw independent copies $x_i$ of the ordinary spatial slice $\mu=\mu_N$. Sum over the $3S$ positively oriented spatial plaquettes on the cut,
$$
 X_f=W_f-w,\quad
 Z_{ij}=S^{-1/2}\sum_f X_f(x_i)X_f(x_j),\quad
 M(t)=\mathbb E e^{tZ_{12}},\qquad K_t(x_1,x_2)=e^{tZ_{12}}/M(t).
$$
Kernels act on $L^2(\mu)$, with $\Pi$ the projection onto constants. Each $K_t$ is self-adjoint and Hilbert–Schmidt at fixed mesh. For $t\ge0$ it is positive in operator order by the expansion in tensor powers of $X$.

Use the [inputs of the two-layer proof](WILSON_SEAM_FLUCTUATIONS.md#1-part-of-the-signed-integral-can-be-evaluated) at $\gamma=0$. These include the ordinary and diagonal transfer and strip properties, central short pressure and quantitative [opposite-slab inequality S1](WILSON_LAYER_CONCENTRATION.md#1-the-estimate-and-the-extra-input) on the actual even reference cube of side $N\le n_0\le C_{\rm ref}N$. Hold the reference fixed through refinement and keep the same coefficient. Require $\log\mathbb E e^{\sum c_f X_f}\le C+C\sum c_f^2$ for $\max |c_f|\le c_0$ on the test torus and boxes of side $o(N)$ on the reference, with common deterministic reference mean $w\in[-1,1]$.

Uniformly for $|t|\le N^\beta$ we obtain in either row
$$
 \boxed{\begin{aligned}
 \log M(t)&=\tfrac12 t^2\mathbb E Z_{12}^2+O(N^{-\alpha+o(1)}),\qquad \mathbb E Z_{12}^2=O(1),\\
 0\le\operatorname{Tr}K_t^4-1&=O(N^{-\alpha+o(1)}),\qquad
 \|K_t-\Pi\|_{\rm op}=O(N^{-\alpha/4+o(1)}).
 \end{aligned}}                                                     \tag{1}
$$

| Spatial distances in the expansion | $\beta$ | $\alpha$ |
|---|---|---|
| Original spatial circles, using the earlier separation and layer estimates | $1/80$ | $.001$ |
| Distances modulo $N$, using the extra comparisons in §5 | $.019$ | $.00075$ |

## 2. Independent copies

For a fixed number $m\le8$ of copies, the simultaneous translation uses the tensor product transfer and tensor product closing translation. Short trace and partition ratio bounds are raised to the $m$th power. An insertion depending jointly on the copies still has the absolute kernel bound by the product of the unmarked strip kernels times its sup norm. Thus the [holomorphic displacement bound (4)](WILSON_SEPARATED_INSERTIONS.md#2-a-clock-with-two-free-gaps) and its proof apply with a fixed change of constants. Reflection positivity for real readings, [separation](WILSON_SEPARATED_INSERTIONS.md#3-six-translations-to-separate-the-time-coordinates) and [strip comparison](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) apply with the same exponents.

For S1 let $p$ be the independent law of two slabs and $q$ their joint law on one reference. At $l\ge1$ the hypothesis is $p(E)\le L q(E)+e^{-l}$ on all events with $L=\exp[C(1+l)^{1.02}]$. Removing the positive part of $p-Lq$ from $p$ leaves a submeasure of mass at least $1-e^{-l}$ dominated by $Lq$. Taking its product gives $p^{\otimes m}(E)\le L^m q^{\otimes m}(E)+m e^{-l}$ for joint tests on all replicas. Increasing $l$ by $\log m$ recovers the original form. This verifies the product inputs to [the layer concentration estimate](WILSON_LAYER_CONCENTRATION.md).

Let $G$ be a single edge or the simple cycle $12,23,34,41$. Define
$$
 F_x=\sum_{f\text{ rooted at }x}\ \sum_{ij\in G}X_f(x_i)X_f(x_j),
 \qquad Z_G=S^{-1/2}\sum_x F_x=\sum_{ij\in G}Z_{ij}.
$$
At each spatial root $x$ use all three orientations. Translate the whole reading simultaneously in time. Condition on one color class of the bipartite graph. The exponent below is then linear in the remaining independent copies with coefficients of magnitude at most $4|c_{s,x}|$ since the degree is at most two and $|X_f|\le2$. Applying the source estimate conditionally gives
$$
 \log\mathbb E\exp\Big(\sum_{s,x} c_{s,x}\tau_sF_x\Big)
        \le C+C\sum_{s,x}c_{s,x}^2                                  \tag{2}
$$
on the stated supports for $\max|c_{s,x}|\le c_0/4$. In particular $\mathbb E Z_G^2=O(1)$ by the two signs at unit strength.

## 3. Exponential moments

We prove for both graphs
$$
       \log\mathbb E e^{tZ_G}=\tfrac12t^2\mathbb E Z_G^2+
                              O(N^{-\alpha+o(1)}).                  \tag{3}
$$
Take $p$ the largest even integer at most $N^a$, the [reproducing filter](WILSON_SEPARATED_INSERTIONS.md#5-a-time-average-that-reproduces-polynomials) of stride one, nearest odd $D$ to $N^d$, $q=200000p$, $P=1-A$. Write $B_x=P F_x$, $Y=P Z_G$, $U=A Z_G$, $R=\lceil N^r\rceil$.

| Geometry | $a$ | $d$ | $h=a+d$ | $r$ | Moment power $c$ | Tail power $l$ | Deviation power $\theta$ |
|---|---|---|---|---|---|---|---|
| Original | $.026$ | $.052$ | $.078$ | $.190$ | $.028$ | $.027$ | $.040$ |
| Modulo $N$ | $.03825$ | $.0775$ | $.11575$ | $.197$ | $.0394$ | $.0385$ | $.039$ |

Supports lie within $O(N^h)$ of the cut, $\|B_x\|_\infty=O(\log N)$. For tuples with at most $p$ labels join distinct labels at distance at most $R$ in all spatial coordinates in the indicated geometry. Repeated sites are joined. We need two facts.

* Products with an isolated label have expectation at most $N^{-19p}$ in modulus. On original circles this is [the separation estimate](WILSON_SEPARATED_INSERTIONS.md#1-what-the-estimate-controls) at $(a,h,v,u,r)=(.026,.078,.107,.161,.190)$. The other filtered readings are whole marks.
* With $\mathcal N[x]$ the closed neighborhood,
$$
   C_G=S^{-1}\sum_x B_x\sum_{y\in\mathcal N[x]} B_y,\qquad
   \Pr\{|C_G-\mathbb E C_G|>C N^{-\theta}\}\le C\exp(-c_*N^l).
                                                                    \tag{4}
$$
Section 4 verifies (4) on the original circles. Section 5 verifies both facts for the second row.

For $|s|\le N^{.1}$, (2) and the squared sums of filter coefficients give $\log\mathbb E e^{sY}\le C+C s^2$ and $\log\mathbb E e^{sU}\le C+C s^2/D$. The individual coefficients are small due to $S^{-1/2}$, with distinct time shifts. In particular $\mathbb E U^2=O(D^{-1})$. Comparing second moments and dropping nonneighbors by separation gives
$$
    \mathbb E C_G=\mathbb E Y^2+O(SN^{-19p})
                       =\mathbb E Z_G^2+O(N^{-d/2}).               \tag{5}
$$
Use the [finite component expansion (7)](WILSON_SEAM_FLUCTUATIONS.md#4-summing-the-configurations-with-no-isolated-label) at the $S$ sites with weights $u_x=tB_x/\sqrt S$. The maximum neighborhood has at most $8(2R+1)^3$ sites. Since $R^3\max|u_x|=o(1)$, for $|t|\le2N^\beta$, complex $|z|\le2$ the series $J(z)$ retaining tuples with no isolated label including the empty tuple satisfies
$$
       \log J(z)=z^2 t^2 C_G/2+O(N^{-3/2+6r+3\beta+o(1)}).
$$
Indeed the error is $O(SR^6\max|u_x|^3)$ with exponent $-.3225$ or $-.261$.

Truncate $e^{ztY}$ at degree $p$ and evaluate at one. The absolute tail in expectation is at most $2^{-p}\mathbb E e^{2|tY|}\le e^{-c_*p}$ since $2\beta<a$. Separation permits replacing the expected polynomial by that for $J$ at cost at most $N^{-15p}$ by counting at most $S^j$ tuples in degree $j$. Everywhere the truncated $J$ costs at most $\exp(Cp\log N)$, so (4) with $l>a$ controls its exceptional contribution. On the good set (5) gives $C_G=O(1)$. Cauchy's bound at radius two restores the full $J(1)$ there with error $O(2^{-p}e^{C(1+N^{2\beta})})$. There $J(1)>0$ by the zero-free disk, and its log differs from $t^2\mathbb E Z_G^2/2$ by
$$
       O(N^{2\beta-\theta}+N^{2\beta-d/2}+N^{-3/2+6r+3\beta+o(1)}).
$$
Since the leading exponential is at least one, the same error applies to $\log\mathbb E e^{tY}$. Restore $U$ by [two-sided Hölder (11)](WILSON_SEAM_FLUCTUATIONS.md#6-restoring-the-original-readings-and-the-physical-test) with $\eta=N^{-d/2}$. For $|t|\le N^\beta$ this uses $|s|\le2N^{\beta+d/2}<N^{.1}$ on $U$ and costs $O(\eta(1+t^2)+t^2/(D\eta))$. This proves (3) subject to the two facts.

## 4. Local moments for the quadratic coefficient

Smooth the root over $I=\{0,\ldots,R-1\}^3$ in the original spatial coordinates. The local reading is
$$
    F=R^{-3}\sum_{x\in I} B_x\sum_{|z|_\infty\le R}B'_{x+z}.
$$
Here $B'=B$ or it uses a separate independent set of copies. Layer averaging is unchanged. The support radius is $O(N^r)$, the sup norm $O(R^3\log^2 N)=o(N^2)$. On the reference take $p_c$ the largest even integer at most $N^c$.

Expand the cube indicator on a periodic Fourier grid of side $8R$, extending the first array by zero off $I$ and the second off its $R$-neighborhood. There is no wrap error. The absolute coefficient sum is $O(\log^3(2R))$ by geometric sums on the three axes. Each term is a product of two sums with phases divided separately by $R^{3/2}$. For each real and imaginary part the squared source norm in (2) is $O(1)$ by the squared filter bound and the largest coefficient is $O(R^{-3/2})$ up to a logarithm. At both signs of $\sqrt{2p_c}$ the coefficients tend to zero since $c<3r$. Expanding the hyperbolic cosine gives a $2p_c$-norm $O(\sqrt{p_c})$. Hölder on the products and summing Fourier coefficients prove $\|F\|_{p_c}\le N^{c+o(1)}$. Thus the original geometry satisfies all assumptions of [the layer bound (2)](WILSON_LAYER_CONCENTRATION.md#1-the-estimate-and-the-extra-input) by §2, proving (4). The first row requires no modification of the earlier separation geometry.

## 5. A second geometry for the larger range

**Three diagonal moves.** All centers of our filtered products have the same initial time. Project each spatial coordinate modulo $N$ on the test box, or use the full length $n_0$ on the reference. These are the respective periods of the diagonal heights $t+x_j$ in the [diagonal clock argument](WILSON_SEPARATED_INSERTIONS.md#2-a-clock-with-two-free-gaps). Suppose every other center differs from the target by at least $N^r$ in one of the three circular heights. If
$$
              v-a-h\ge .002,\qquad r-a-v\ge .002,
$$
three translations suffice. Here $h$ bounds the support exponent including the distinguished filter.

For each height choose a radius between $N^r/4$ and $N^r/2$ with clearance at least $c_*N^r/p$ from every listed distance to the target in that height. Move the group inside this radius along $e_t+e_j$. Use displacements in $[N^v,2N^v]$. The groups are fixed in advance. Earlier motions change heights by $O(N^v)=o(N^r/p)$, so both gaps remain of order $N^r/p$ accounting for the $O(N^h)$ supports. A group containing everyone moves by invariance. Every other center lies outside at least one group. At its **last** such move exclude displacements leaving its time within $c_*N^v/p$ of the target. There are at most $p$ exclusions at a stage, each excluding one short interval, since later moves carry that center with the target. With small $c_*$ choose $q=200000p$ integer nodes separated by $N^v/(10q)$ as in [the node construction](WILSON_SEPARATED_INSERTIONS.md#3-six-translations-to-separate-the-time-coordinates).

The distinguished mark now has time gaps of order $N^v/p$. The [Taylor interpolation proof](WILSON_SEPARATED_INSERTIONS.md#4-restoring-the-translations) uses ratios $O(N^{v+a-r})$ for the three moves and $O(N^{h+a-v})$ for its final filter, both $O(N^{-.002})$. Even with the product transfer constants its error is at most $N^{-20p}$ before harmless logarithmic losses. In §3 take $(a,h,v,r)=(.03825,.11575,.15625,.197)$.

**Layer concentration on the reference.** In the [high moment and reflection proof](WILSON_LAYER_CONCENTRATION.md#2-high-moments-of-a-filtered-average) take $H$ a sufficiently large constant times $N^{.197}$ rounded up, $p_c$ as in §4, stride $8H$, filter width parameter nearest odd to $N^{.040}$ and order $200000p_c$. Its filtered support exponent is $.197+.0394+.040=.2764$. Use the three moves now at
$$
          (a,h,v,r)=(.0394,.2764,.318,.3595).
$$
On the reference all four periods agree. Keep the other filtered markings whole with centers at the original common time, scaling down by $O(\log N)$ if necessary. This verifies separation for the layer argument.

For a reading supported within $2H$ with sup norm at most $N^2$ and $p_c$-norm at most $N^{.0394+o(1)}$, denote its spatial average over side $N/16$ by $Y_0$. Write $P_c=1-A_c$ for the new filter. The fraction of $p_c$-tuples with no isolated label at radius $2\lceil N^{.3595}\rceil$ is at most $p_c^{p_c}(C N^{3(.3595-1)})^{p_c/2}$ by assigning one rooted tree per component. Hölder on these tuples and separation on the others give
$$
   \|P_cY_0\|_{p_c}\le N^{2(.0394)-1.5(1-.3595)+o(1)}.
$$
For an odd mark under time reflection, [the reflection inequality (4)](WILSON_LAYER_CONCENTRATION.md#3-recovering-a-first-difference-by-reflection) bounds $\|Y_0\|_{p_c}$ by $2p_c\|P_cY_0\|_{p_c}$ plus $C p_c\log(2p_c)N^{-.040}\|Y_0\|_{p_c}$, which is absorbed. Apply this to the odd part of $F$ in §4 and to the difference of the shifts by $\pm H$ of its even part. A shift by $2H$ of the spatial average thus costs at most $N^{3(.0394)-1.5(1-.3595)+o(1)}$ in $p_c$-norm. Summing to the nearest multiple of $2H$ to half the reference period gives exponent
$$
       1-.197+3(.0394)-1.5(1-.3595)=-.03955.
$$
The probability of a difference exceeding $N^{-.039}$ is at most $\exp(-c_*N^{.0394}\log N)$ by Markov. Apply product S1 from §2 at $N^{.0385}$ since $.0385\cdot1.02=.03927<.0394$. The supports fit the opposite slabs. As in [the median argument](WILSON_LAYER_CONCENTRATION.md#4-from-motion-to-concentration), this gives concentration around a deterministic center, with exceptional probability $O(\exp(-c_*N^{.0385}))$. Strip comparison transfers each box event to the short torus. Integrating with the sup bound allows recentering at the expectation to within $O(N^{-.039})$. This handles the unshifted term of (4), and also a pair of independent arrays on the original periods.

**The seven translated terms.** The neighborhood modulo $N$ is the disjoint union of eight ordinary cubes about $x+\epsilon$ for $\epsilon\in\{0,N\}^3$, since $2R<N$. Tile the smoothed average by boxes of side $N/16$. For $\epsilon\ne0$ pick an axis with $\epsilon_j=N$. The two patches with all margins fit inside opposite strips of width $L=N/2$ along this axis. On two independent arrays the second patch can be aligned with the first by translation invariance. Its smoothed box average concentrates about zero by the preceding argument, since each filtered $B$ has mean zero.

To pass back to the same array use the product transfer $Q$ in Perron units along that spatial axis, $z(t)=\operatorname{Tr}Q^t$, $A=Q^L$. There are two observed strips and two free strips of length $L$ since $4L=2N$. For an event $E$ on the observed strips, its joint marked kernel satisfies $0\le J_E(x,y,u,v)\le A(x,y)A(u,v)$ pointwise with the four ends fixed. Hence
$$
 \begin{aligned}
    \|J_E\|_2^2
      &\le\int J_E(x,y,u,v)A(x,y)A(u,v)
          = z(2L)^2\,\Pr_{\rm separate}(E),\\
    \Pr_{\rm together}(E)
      &=z(4L)^{-1}\int J_E(x,y,u,v)A(y,u)A(v,x)\\
      &\le z(2L)^2 z(4L)^{-1}\Pr_{\rm separate}(E)^{1/2}.
 \end{aligned}                                                     \tag{6}
$$
Integrals use the common cut reference. The separate geometry has two independent rings of period $2L=N$ **in this spatial axis**. Transfer the local event directly from the independent product reference to the separate geometry via [the strip comparison](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration), changing each period by bounded ratios through intermediate sizes. The two patches have been aligned, and each fits width less than $N/4$ per direction. The product reference expectation is zero, so its deterministic center is $O(N^{-.039})$ by the same integrated tail bound. The ratios in (6) are bounded by the short pressure hypothesis. Thus each translated term concentrates about zero with the required stretched exponential tail. Take a union over a fixed number of boxes and translations, and recenter using the sup bound. This proves (4) in the second geometry.

## 6. Cancellation and the operator estimate

Write $m_f=\mathbb E_\mu X_f$, $R_{fh}=\mathbb E_\mu X_f X_h$. The source bound at a fixed small multiple of either sign of any Euclidean unit vector gives $\|R\|_{\rm op}\le C$ by the quadratic term of the hyperbolic cosine. Hence $\|m\|_2^2\le C$ as well. Put $A_2=\mathbb E Z_{12}^2$. Each pair of adjacent edges has product expectation $m^\top Rm/S=O(1/S)$ by independence of the three copies. Disjoint edges give $\|m\|^4/S=O(1/S)$. Thus for the four-cycle
$$
      \mathbb E Z_G^2=4 A_2+8m^\top Rm/S+4\|m\|^4/S .
$$
The common reference mean may therefore differ from the test mean. Integrating the four symmetric kernels along the cycle and applying (3) to both graphs gives
$$
       \log\operatorname{Tr}K_t^4
        =\log\mathbb E e^{tZ_G}-4\log M(t)
        =O(N^{-\alpha+o(1)}+t^2/S).
$$
The $t^2/S$ error is smaller than the order displayed in (1).

Finally put $u=(1-\Pi)K_t{\bf1}$ and $D=(1-\Pi)K_t(1-\Pi)$. In the splitting into the unit constant and its orthogonal complement, the constant entry of $K_t$ is one by normalization. Squaring the block matrix gives
$$
   \operatorname{Tr}K_t^4=\|K_t^2\|_{\rm HS}^2
     =(1+\|u\|^2)^2+2\|u+Du\|^2+\|D^2+uu^*\|_{\rm HS}^2
     \ge 1+2\|u\|^2+\|D\|_{\rm op}^4 .
$$
The mixed inner product in the last square is $\|Du\|^2\ge0$. Consequently if $\delta=\operatorname{Tr}K_t^4-1$, then $\|K_t-\Pi\|_{\rm op}\le\sqrt{\delta/2}+\delta^{1/4}$. This proves (1). The behavior at larger interaction strengths remains open.

## 7. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_replica_moments.py | diff -u data/wilson_replica_moments.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_replica_moments.py --lean
~~~

The script checks both exponent schedules and finite product comparisons in rational arithmetic. It enumerates neighborhood offsets, tests strip Cauchy–Schwarz bounds in finite matrices and compares cycle integration with the fourth trace and orthogonal block bound numerically. Lean checks fourteen finite deductions. The transfer, concentration and limiting arguments are separate proofs for review.
