# Positive loss of a translated bit at fixed physical distance

31 December 2026 · Proof for review · [Advancing cuts](WILSON_SHIFT_FLOW.md) · [Half shift](WILSON_ONE_SHIFT.md) · [Early window](WILSON_SHIFT_DROP_WINDOW.md) · [Checks](scripts/check_wilson_shift_distance.py) · [Record](data/wilson_shift_distance.json)

For the overlap and loss of the sign prediction on meshes without increasing dyadic divisibility, see the [nearby-shift extension](WILSON_SHIFT_MESH.md). It keeps the earlier trace premise and adjusts the translation by a bounded number of ticks at fixed physical size. The operator estimate of §6 here concerns the exact half shift.

## 1. Bounds on the actual periodic Wilson transfer

Take the four-dimensional isotropic $SU(2)$ Wilson measure at any $\beta>0$, including all electric sectors. The spatial cube has side $L$ in ticks, and $Q$ is its ordinary gauge-projected transfer divided by the Perron eigenvalue, acting on the spatial Haar space. The symmetric operator has a strictly positive kernel, spectrum in $[0,1]$, and a normalized positive top vector invariant under translations. Write $H$ for the unitary translating by $L/2$ along the first spatial axis, $P_-=(I-H)/2$ and
$$
 Z_s=\operatorname{Tr}Q^s,\quad B_s=\operatorname{Tr}(P_-Q^s),
 \quad F_s=\operatorname{Tr}(H Q^s),\quad \chi_s=F_s/Z_s.
$$
Thus $Z_s=F_s+2B_s$. The kernels
$$
 C_t=\min(Q^t,HQ^t),\qquad A_t=(Q^t-HQ^t)_+=Q^t-C_t
$$
use pointwise operations. $C_t$ is the common part from ordinary and translated initial data. $A_t$ is the remaining positive difference. Both are symmetric and nonnegative entrywise. Neither needs to be positive semidefinite.

Take a positive clock $t$ divisible by four and put $r=t/2$, $K=Z_r$ and $B=B_r$. Use the parameters and size bounds
$$
 m=\lceil 32768(1+B^2)\rceil,\qquad
 d=2^{v_2(L)},\qquad d>(3B+1)^2,\qquad t\ge16m.                     \tag{1}
$$
These size assumptions make the estimates useful on sufficiently fine meshes at fixed physical sizes when $B$ is bounded and the spatial periods have growing dyadic divisibility. The constants are deliberately loose. There is no weak-coupling assumption in the following finite estimates.

**Positive overlap and contraction.** One has
$$
 \boxed{\displaystyle
  \chi_t\ge\frac1{1+\max(32B,64B^2\,7^{4m})},\qquad
  \|A_t\|_{2\to2}\le1-\frac{1}{512K^3\,7^{4m}} .}                  \tag{2}
$$
In particular the first estimate is independent of the even thermal count. The second is a bound on an operator formed by taking the positive part **after** propagating on the original interacting lattice. It bounds all repeated blocks, since
$$
       A_{t+s}\le A_t A_s\quad\text{pointwise},\qquad
       \|A_{kt}\|\le\|A_t\|^k .                                    \tag{3}
$$
Indeed $HC_s=C_s=C_sH$ and $Q^s$ commutes with $H$. Applying $I-H$ to $Q^t Q^s$ leaves $(I-H)A_tA_s$, whose positive part is bounded by $A_tA_s$. Domination of nonnegative kernels implies domination of operator norms by testing absolute values.

**The same long ring at every distance.** Take the ordinary time period to be $L=PD=2n$. At integer lag $\ell$ from anchor $Y=X_0$ write
$$
 U_\ell=\left(1-\frac{Q^\ell(HY,X_\ell)}{Q^\ell(Y,X_\ell)}\right)_+,
                  \qquad m^{\rm cut}_\ell=\mathbb E_0 U_\ell^2.
$$
For $4\mid\ell$, $4\le\ell\le n$, put $b=\ell/2$ and $\vartheta=(\ell-b)/(L-\ell-b)$. Then
$$
 \boxed{\displaystyle
 1-m^{\rm cut}_\ell
   \ge \left(\frac{\chi_{2\ell}}{2}\right)^{1/\vartheta}
       \left(\frac{Z_{2\ell}}{Z_b}\right)^{(1-\vartheta)/\vartheta}.} \tag{4}
$$
One may apply (2) at $t=2\ell$ here. The loss on the left includes only propagation on the original ring of length $L$. The shorter traces on the right use its exact coefficient and spatial sizes. At $\ell=n$ the [exact identity](WILSON_SHIFT_FLOW.md#2-moving-the-cut-on-the-actual-periodic-cube) is $1-m^{\rm cut}_n=\chi_L$.

Consequently, at **every fixed physical lag** $0<a\le P/2$ on a fixed physical cube, $1-m^{\rm cut}_{\lfloor aD\rfloor}$ has a strictly positive lower limit if $d\to\infty$ and the earlier trace $Z_{\ell/2}$ stays bounded for $\ell=4\lfloor aD/4\rfloor$. Use monotonicity from the advancing cuts to round down. The quantitative bound uses (1)–(4) directly with $1/\vartheta\to2P/a-3$. A mesh-independent trace estimate on compact positive ranges of size and aspect is available **under the separate analytical hypotheses** of [the earlier-clock argument](WILSON_WIDE_COUNT.md#3-arbitrarily-fine-cutoffs-at-fixed-physical-size). This note does not assume that estimate unconditionally on a chosen trajectory. It uses no continuum momentum labeling or field-reconstruction hypothesis in the finite result.

In combination with [the growing initial interval](WILSON_SHIFT_DROP_WINDOW.md#1-results-for-the-interacting-cube), under that note's scaling $\beta\asymp\log D$ the exact continuous likelihood dissipation between an increasing number of initial ticks and **any** such fixed physical lag has a positive lower limit. Indeed it is $\log(m^{\rm cut}_{\rm early}/m^{\rm cut}_{\ell})$, with the numerator tending to one. This leaves the distribution of that loss over the intermediate scales undetermined.

**What is missing.** The constants in (2) can shrink very rapidly as $P$ grows. A positive physical mass via the half shift requires a strictly positive rate of $-\log(1-\chi_L)$ per unit $P$ on cofinal cubes. No period-uniform estimate of that strength follows here.

## 2. Multiplying the angular frequency without losing multiplicity

Use the spatial translation by $L/d$ as generator. Let $\mathcal H_a$ denote the sector of label $a\in\mathbb Z/d$, with generator eigenvalue $\exp(2\pi i a/d)$. The odd labels are precisely the $H=-1$ sector. Work on the complex Hilbert space. Suppose $f_1,\ldots,f_p$ are orthonormal in $\mathcal H_a$, each with $\langle f_i,Q^r f_i\rangle\ge1-\epsilon$. Then for each positive integer $k$,
$$
            \operatorname{Tr}_{\mathcal H_{ka}} Q^r
                            \ge p(1-k^2\epsilon).                   \tag{5}
$$
In particular a single low odd state generates tests in many distinct sectors. The multiplicity factor in (5) will also be used.

Set $f(x)=(f_1(x),\ldots,f_p(x))$ and define
$$
         g(x)=|f(x)|\left(\frac{f(x)}{|f(x)|}\right)^{\otimes k}
$$
at nonzero values, with zero elsewhere. Each component of $g$ has frequency $ka$. For unit vectors $v,w$, telescoping gives $|v^{\otimes k}-w^{\otimes k}|\le k|v-w|$. Therefore, writing $R=\langle |f|,Q^r|f|\rangle\le p$ and summing the component inner products,
$$
      R-\langle g,Q^r g\rangle
                 \le k^2(R-\langle f,Q^r f\rangle).
$$
Indeed the integrals of the angular squared distances have the common nonnegative weight $Q^r(x,y)|f(x)||f(y)|/2$. This proves the required lower bound on the sum for $g$.

For any unit tensor $T$, contraction on one index followed by Cauchy–Schwarz on the other $k-1$ indices gives $|\langle T,g(x)\rangle|^2\le\|\operatorname{contr}_{f(x)}T\|^2$. The integral of the right side is one by orthonormality. Thus the synthesis map of the scalar components of $g$ is a contraction. Their summed quadratic form for the nonnegative operator $Q^r$ is at most its trace on their sector. This proves (5) even though the components need not be orthogonal.

## 3. A counting bound for the odd low spectrum

In a joint orthonormal eigenbasis of $Q$ and the translation generator, for every positive transfer eigenvalue $\lambda_i$ put $e_i=1-\lambda_i^r$. Count with multiplicity. Under $d>(3B+1)^2$,
$$
       \boxed{\displaystyle
    N(x)=\#\{i:H_i=-1,\ e_i\le x\}\le486 B^2 x
                      \qquad (0<x\le1/3).}                         \tag{6}
$$
Here $H_i$ is the translation eigenvalue. Null eigenvalues never enter this range. In particular the norm of $Q^r$ on the odd subspace is at most $1-\min(1/3,1/(486B^2))$ for $B>0$. This last bound alone does not imply the norm bound for the unsigned surviving kernel in (2).

Let $s$ count the positive odd integers through $1/\sqrt{3x}$. Each of these multipliers has $1-k^2 x\ge 2/3$. If $s\ge s_0=\lfloor3B/2\rfloor+1$, the first $s_0$ multiples of any one contributing label would be distinct modulo $d$ and odd, each carrying trace at least $2/3$ by (5). This contradicts the total $B$, since $2s_0-1\le3B+1<\sqrt d$. Otherwise $(2s-1)^2<d$.

We give the overlap count for this latter case. For a nonempty set $\mathcal A$ of $p$ odd labels put
$$
        S_a=\{ka\bmod d: k=1,3,\ldots,2s-1\}.
$$
All odd residues are units modulo $d$. For a given $a,b$, any two collisions $ka=l b$, $k'a=l'b$ imply $kl'=k'l$ as ordinary integers, since both products are below $d$. Thus all collisions for this pair have one reduced odd ratio. For fixed $a$ each ratio determines at most one $b$. If the greater term of the reduced ratio is $2j-1$, at most $s/j$ odd multiples occur, because
$(2j-1)(2h-1)\le2s-1$ implies $jh\le s$. At most $j^2$ ratios have both terms at most $2j-1$. Consequently for fixed $a$ the sum of intersection sizes over all $b$ is at most $s\sum_{h=1}^p h^{-1/2}\le2s\sqrt p$. Cauchy–Schwarz on the occupation counts gives
$$
                     \left|\bigcup_{a\in\mathcal A} S_a\right|
                                 \ge s\sqrt p/2.
$$
Now take $\mathcal A$ to consist of the labels with at least $h$ contributing eigenvalues. Every sector in the union has trace at least $2h/3$ by (5). Thus $p\le(3B/(sh))^2$. Sum over the multiplicity levels $h\ge1$, use $\sum h^{-2}\le2$ and $s\ge 1/(3\sqrt{3x})$ to obtain (6).

## 4. A polynomial supported on clocks close to the target

Take $h=2\lfloor t/(16m)\rfloor$ and $t_0=t-2(m-1)h$. By (1), $t/(16m)\le h\le t/(8m)$ and $3t/4\le t_0\le t$. Use the square of the normalized Fejér polynomial
$$
 p_m(x)=\left(\frac{1-T_m(2x-1)}{2m^2(1-x)}\right)^2
            =\sum_{j=0}^{2m-2}c_j x^j ,
$$
where $T_m(\cos v)=\cos(mv)$ and the quotient is extended at $x=1$. On $[0,1]$,
$$
  p_m(1)=1,\quad 0\le p_m(x)\le\min(1,[m^2(1-x)]^{-2}),\qquad
  \sum_j|c_j|\le7^{2m-2}.                                          \tag{7}
$$
Indeed the unsquared factor is the convex combination
$(m+2\sum_{l=1}^{m-1}(m-l)T_l(2x-1))/m^2$. Its absolute value is at most one and the sum of absolute coefficients of $T_l(2x-1)$ is at most $7^l$ by the recurrence. For $1-x\le1/(100m^2)$, every term of this convex combination is at least $1-2l^2(1-x)\ge.98$, by $|\sin(lv)|\le l|\sin v|$. Thus $p_m(x)\ge .96$ in this range.

For any choices $0\le x_i\le\lambda_i^h$ the following estimate controls all negative contributions in the two applications below.
$$
 \boxed{\displaystyle
 \sum_{i:H_i=-1}\lambda_i^{t_0}p_m(x_i)<1/4.}                       \tag{8}
$$
Indeed $1-x_i\ge (h/r)(1-\lambda_i^r)\ge e_i/(8m)$ by concavity of $1-e^{-u}$. For $e_i\le1/3$ bound $p_m(x_i)$ by $\min(1,(b/e_i)^2)$, $b=8/m$. Using (6), the sum in this range is at most
$$
          \int_b^\infty 2b^2 y^{-3} N(\min(y,1/3))\,dy
                   \le 972 B^2 b .
$$
For $e_i>1/3$ use $\sum_{H_i=-1}\lambda_i^{t_0}\le B$ and add $(24/m)^2 B$. The sum is less than $1/4$ for the choice in (1). The argument works for any convex mixture or subprobability mixture of the choices of $x_i$ separately for each $i$.

## 5. Interpolation and the shifted partition function

We use the [path interpolation inequality A1–A3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift). For nonnegative vectors $f,g$, even $0<u\le v$, it states
$$
       \langle f,Q^u g\rangle
       \le \langle f,Q^v g\rangle^{u/v}
                         (\|f\|\|g\|)^{1-u/v}.                     \tag{9}
$$
The same statement holds after averaging over a family of pairs, with the average of the products of norms, by Hölder. For completeness, normalize the $k$-step path with endpoint weights $f,g$ and edges $Q$, of mass $M_k=\langle f,Q^k g\rangle$. Its entropy relative to product Haar, with convention $-\int p\log p$, equals the sum of edge entropies minus the sum of interior vertex entropies by the Markov property. At edge $j$ insert a backward step with the reverse conditional and a forward step with the forward conditional. The endpoint marginals are unchanged. By the entropy variational inequality,
$$
 \log M_{k+2}-\log M_k
 \ge 2\mathbb E\log Q(X_{j-1},X_j)+2H_{j-1,j}-H_{j-1}-H_j
$$
where $H$ denotes the corresponding marginal entropies. Sum the right side over $j$. The result is at least $2\log(M_k/(\|f\|\|g\|))$, since $2\mathbb E\log f+H_0\le \log\|f\|^2$ and likewise for $g$. Take the best edge and iterate in steps of two. Approximation by bounded strictly positive endpoint weights proves (9) for general nonnegative $L^2$ vectors. At fixed Wilson cutoff the transfer kernel is continuous and strictly positive.

To prove the first assertion of (2), set $J=A_{r/2}$ and $C=C_{r/2}$. Then $P_-J=P_-Q^{r/2}$ and $\|J\|_{\rm HS}^2=2B$, by disjointness of the two positive parts exchanged by $H$. With $\phi$ the unit Perron vector,
$$
 F_t=\langle Q^{t/2},HQ^{t/2}\rangle_{\rm HS}
       \ge\|C Q^{(t-r)/2}\|_{\rm HS}^2
       \ge\langle\phi,C\phi\rangle^2 .
$$
The common kernel in the middle is dominated pointwise by each of the two factors on the left. Suppose $F_t\le1/16$. Then $\langle\phi,J\phi\rangle\ge3/4$. For $u=t_0+jh$, $0\le j\le 2m-2$, define
$$
                D(u)=\operatorname{Tr}(H J Q^{u-r} J).
$$
This is a nonnegative pairing of the columns of $J$ with their translates through $Q^{u-r}$. Its value at $t$ is at most $F_t$ by $J\le Q^{r/2}$ pointwise, and at most $2B$ by contraction. Applying (9) with exponent $(u-r)/(t-r)\ge1/2$ gives $D(u)\le\sqrt{2B F_t}$.

On the other hand $\sum_j c_j D(t_0+jh)$ has a spectral expansion with summands
$$
             H_i\|J\phi_i\|^2\lambda_i^{t_0-r}p_m(\lambda_i^h)
$$
in a joint orthonormal basis. Here $J$ commutes with $H$ and is symmetric. Even terms are nonnegative and the Perron term is at least $9/16$. On odd vectors $J\phi_i=\lambda_i^{r/2}\phi_i$, so the total absolute odd contribution is below $1/4$ by (8). Thus $1/4\le7^{2m-2}\sqrt{2B F_t}$. Combining this lower bound on $F_t$ with the case $F_t>1/16$, and using $Z_t=F_t+2B_t\le F_t+2B$, proves (2)'s first assertion. When $B=0$, $\chi_t=1$ directly.

## 6. Contraction of the surviving kernel

Let $a=\|A_t\|$ and $\varepsilon=1-a\ge0$. The inequality $a\le1$ follows by pointwise domination by $Q^t$. Put $x_0=1/(100m)$. We may assume $\varepsilon\le x_0/4096$ since otherwise the second assertion of (2) holds immediately. A nonnegative unit eigenvector $f$ with $A_t f=a f$ exists by compactness and the absolute-value Rayleigh bound for a symmetric kernel with nonnegative entries. Average with its translate and normalize so that $H f=f$. Consequently
$$
    \langle f,Q^t f\rangle\ge1-\varepsilon,\qquad
    \langle f,C_t f\rangle\le\varepsilon .
$$
Set $D(x)=Q^r(x,x)$ and let $S$ denote both the set and multiplication by its indicator
$$
           S=\{x:f(x)\ge \sqrt{D(x)}/(8\sqrt K)\}.
$$
It is $H$-invariant and $\langle f,Sf\rangle\ge1-1/64$ by $\int D=K$. At $u=t_0+jh$ consider
$$
          G(u)=\operatorname{Tr}(H Q^u S Q^u S)
               =\int_{S\times S}Q^u(x,y)Q^u(x,Hy)\,dx\,dy .
$$
For all $u\ge r$ the two kernels are bounded by $V(x,y)=\sqrt{D(x)D(y)}$ by splitting off $Q^{r/2}$ at both ends. On $S\times S$, $V\le64K f(x)f(y)$, so $G(t)\le64K\varepsilon$ by bounding the product by $V C_t$. Applied to the two column pairs of $Q^{r/2}$, (9) bounds each kernel at $u$ by its value at $t$ raised to $\gamma=(u-r)/(t-r)$ times $V^{1-\gamma}$. By Hölder and $\int V^2=K^2$,
$$
       G(u)\le G(t)^\gamma (K^2)^{1-\gamma}
                          \le8 K^{3/2}\sqrt\varepsilon .
$$
For the last inequality use $G(t)\le K^2$ and $\gamma\ge1/2$.

The filtered trace $\sum_j c_j G(t_0+jh)$ is exactly
$$
   \sum_{i,l:H_i=H_l} H_i\,|\langle\phi_i,S\phi_l\rangle|^2
              (\lambda_i\lambda_l)^{t_0} p_m((\lambda_i\lambda_l)^h).
$$
The off-parity entries vanish since $S$ commutes with $H$. The odd contribution has magnitude below $1/4$ by (8), using $\sum_l|\langle\phi_i,S\phi_l\rangle|^2\le1$.

Let $\Pi$ project onto the even spectrum with $e_i\le x_0$. We have $\|(1-\Pi)f\|^2\le\varepsilon/x_0$ since $1-\lambda_i^t\ge e_i$. Hence
$$
 \|\Pi S\Pi\|_{\rm HS}
 \ge\langle f,\Pi S\Pi f\rangle
 \ge 1-1/64-2\sqrt{\varepsilon/x_0}\ge61/64 .
$$
On this double spectral range $(\lambda_i\lambda_l)^{t_0}\ge(1-x_0)^4\ge.96$ and
$$
 1-(\lambda_i\lambda_l)^h
   \le 2(h/r)[-\log(1-x_0)]\le 1/(100m^2)
$$
because $h/r\le1/(4m)$. The polynomial is at least $.96$ by §4. The filtered sum is thus at least $.96^2(61/64)^2-1/4>1/2$. Its absolute value is at most $7^{2m-2}8K^{3/2}\sqrt\varepsilon$, proving the claimed bound with room.

## 7. The loss on the same ring

With $b,\vartheta$ as in §1, apply (9) to the columns of $Q^{b/2}$ at $x,y$ with intervening clocks $\ell-b,L-\ell-b$. This gives
$$
 Q^\ell(x,y)\le Q^{L-\ell}(x,y)^\vartheta
      [Q^b(x,x)Q^b(y,y)]^{(1-\vartheta)/2}.
$$
Both clocks are even. With $\langle\, ,\,\rangle$ the Hilbert–Schmidt pairing, Hölder yields
$$
  F_{2\ell}\le2\langle C_\ell,Q^\ell\rangle
   \le2\langle C_\ell,Q^{L-\ell}\rangle^\vartheta Z_b^{1-\vartheta}.
$$
The first inequality bounds the product of the two kernels by their minimum times their sum, then uses translation symmetry. For the last factor use $C_\ell\le Q^\ell$ and contraction against the vector $\sqrt{Q^b(x,x)}$. Finally $1-U_\ell^2\ge1-U_\ell$ gives
$$
      1-m^{\rm cut}_\ell\ge
             \langle C_\ell,Q^{L-\ell}\rangle/Z_L .
$$
Use $F_{2\ell}=\chi_{2\ell} Z_{2\ell}$ and $Z_{2\ell}\ge Z_L$ to obtain (4).

One more consequence of (3) is
$$
     m^{\rm cut}_{kt}\le\mathbb E_0 U_{kt}
              =\operatorname{Tr}(A_{kt}Q^{L-kt})/Z_L
              \le\|A_t\|^k Z_{L-kt}/Z_L,\qquad kt\le L/2 .
$$
Thus the cost of iterating this estimate includes both the deterioration of the single-block contraction and a ratio of traces. A bound sufficient at one fixed physical period need not work as the periods grow.

## 8. Finite checks

~~~sh
python3 -B -W error scripts/check_wilson_shift_distance.py | diff -u data/wilson_shift_distance.json -
~~~

These checks exercise the combinatorics, angular map, filters and the two trace comparisons on small examples. They do not establish a period-uniform Wilson estimate.
