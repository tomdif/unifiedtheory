# Entropy of time-separated binary readings on a Wilson circle

31 December 2026 · Finite proof for review · [Spatial records](WILSON_ALIGNMENT_MATCH.md) · [Schatten estimate](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups) · [Checks](scripts/check_wilson_alignment.py) · [Record](data/wilson_alignment.json)

The [interpolation argument](WILSON_ALIGNMENT_FILTER.md) strengthens the upper bound below to a stretched exponential while retaining each fixed positive band.

## 1. An upper bound at the actual coefficient

Use the ordinary periodic four-dimensional $SU(2)$ Wilson law. Let $P$ be the physical time period, $D$ the ticks per physical unit, $Q_r=K^{rD}$ the positive Perron-normalized transfer over physical time $r$, and $Z=\operatorname{Tr}Q_P$. The spatial size and the Wilson coefficient are arbitrary. Use the usual positive transfer with nonnegative kernels at integer ticks. For a bounded path reading $F$ of modulus at most one in a strip of width $w$, its insertion $B$ satisfies $|B|\le Q_w$ pointwise on kernels.

Choose positive integers $w,k,t$ and $W=w+k$. Place $M\ge2$ slots of width $W$ around the circle with at least $t$ physical units of unused time between successive slots, including across the seam. In each slot choose a real bounded reading $F_i$ of modulus at most one of width $w$. From its left edge take the normalized temporal difference
$$
      G_i=2^{-k}\sum_{r=0}^k(-1)^r\binom{k}{r}\tau_r F_i
$$
or reflect that whole prescription in the slot. Here $\tau_r$ moves a reading forward by $r$ physical units. The spatial supports need no separation. Given the field, independently output signs $\sigma_i$ with conditional means $G_i$. Write $\mathsf P$ for their joint law, $\mathsf U$ for the uniform law on $M$ bits and $H$ for Shannon entropy in nats.

There is a constant $C_{k,w}$, independent of $P,D,M$, the readings and the coupling, such that
$$
 \boxed{\displaystyle
       0\le \frac{D_{\rm KL}(\mathsf P\Vert\mathsf U)}{M}
           =\log 2-\frac{H(\mathsf P)}M
           \le C_{k,w}t^{-4k}.}                                   \tag{1}
$$
In particular, the mutual information between any complementary sublists divided by $M$ has the same upper bound, by the chain rule relative to the product uniform law. The finite upper bound uses no pressure hypothesis, no spectral detector and no continuum limit. The two interleaved lists in §4 have different geometry from the two simultaneous spatial arrays in [the spatial test](WILSON_ALIGNMENT_MATCH.md).

## 2. All mixed moments, with the number of slots allowed to grow

It suffices to treat $t\ge4w$. For each subset $S$ of the $M$ cyclic indices put $b_S=\mathbb E\prod_{i\in S}\sigma_i$. The conditional independence gives $b_S=\mathbb E\prod_{i\in S}G_i$. A singleton has mean zero by time translation. Write $d(i,j)$ for circular distance in the original $M$ indices. For $|S|\ge2$ put $d_i=\min_{j\in S\setminus\{i\}}d(i,j)$. We claim
$$
             |b_S|\le\prod_{i\in S}\frac{A}{d_i^k},
                    \qquad A=k!(4/t)^k.                             \tag{2}
$$

Keep just the chosen slots. Start with the undifferenced width-$w$ marks at arbitrary real displacements in $[0,k]$ within their slots. Interpolate real and complex displacements by changing the adjacent free powers, leaving each mark itself fixed. Only integer displacements will be needed for the path identity. A gap between successive selected slots $i,j$ spanning $h$ original index steps has at least $ht$ free time, and $h\ge d_i,d_j$. On complex discs of radii $td_i/8$ at all the selected displacements together, each real gap loses at most one quarter of its length.

Choose an even integer $q$ with $w<P/q\le2w$, possible since $P\ge2(W+t)$. Extend every insertion on its right to length $P/q$ using part of its outgoing gap. For the resulting norm use the [one-sided inequality](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups)
$$
 \| B Q_{P/q-w}\|_q^q
 \le \operatorname{Tr}\!\left[(B^* B)^{q/2} Q_{P-qw}\right]\le Z.
$$
For the last step take absolute values in the kernel integral. The copied insertions and final free gap have integer tick lengths. For each residual free gap $u$ with $\Re u>0$ use $\|Q_u\|_{P/\Re u}=Z^{\Re u/P}$. The reciprocals sum to one since translations telescope. Schatten Hölder bounds the normalized analytic trace by one on the whole polydisc. Holomorphy follows by spectral powers on strictly positive real gaps, for instance by trace ideal approximation on smaller discs. A kernel of the transfer, if present, contributes zero to all positive free powers.

Apply the mixed Cauchy derivative estimate of order $k$ in each mark, then integrate each $k$th difference over $[0,1]^k$. The normalized cost per mark is $2^{-k}k!(8/(td_i))^k$, proving (2). Reflected differences have the same derivative bound. No constant in this step grows separately with $|S|$.

## 3. Summing the squared coefficients

Parseval in the sign basis and Jensen under the joint law give
$$
 D_{\rm KL}(\mathsf P\Vert\mathsf U)
 \le \log\!\left(2^M\sum_\sigma \mathsf P(\sigma)^2\right)
 = \log\sum_S b_S^2 .                                               \tag{3}
$$
Set $R=2\sum_{h\ge1}h^{-2k}<\infty$ and $x=eRA^2$. A finite upper bound for the largest row sum of $d(i,j)^{-2k}$ off the diagonal also works in place of $R$.

For $|S|\ge2$ replace each $d_i^{-2k}$ by $\sum_{j\in S\setminus\{i\}}d(i,j)^{-2k}$ in (2) squared. Expand in maps sending each vertex to one other vertex. Each connected component in the underlying undirected graph has size at least two. Its weight includes a factor $A^2$ per vertex and a distance weight per arrow. The sum over sets of disjoint components is at most the exponential of the sum over single connected components. Indeed, expand this exponential and keep just mutually disjoint components, whose orderings cancel the factorial. The empty term contributes one.

For components of size $b$, order the vertices and divide by $b!$. There are at most $b^b$ maps on the ordered positions. For each connected map retain just one spanning tree, dropping weights at most one. Summing leaf indices first costs at most $R$ per edge, then $M$ for the root. Consequently, if $x<1$,
$$
 \log\sum_S b_S^2
    \le \sum_{b\ge2}\frac{b^b}{b!} (A^2)^b M R^{b-1}
    \le \frac{M x^2}{R(1-x)}.                                      \tag{4}
$$
Use $b!\ge (b/e)^b$. For fixed $k$ and large $t$ this is $O_k(Mt^{-4k})$. At smaller $t$ use $M\log 2$ for the entropy deficit and increase $C_{k,w}$. The starting power $x^2$ comes from the absence of singletons.

## 4. What would force a mass gap

Use $M=2n$ slots with $n=\lfloor P/(2(W+t))\rfloor\ge1$. Place the unused time at the seam between pairs. In each pair put the reflected slot first, then a gap $t$, then the unreflected slot, using exactly the same reading at the same spatial location. The latter insertion is
$$
       B_k=2^{-k}\sum_{r=0}^k(-1)^r\binom{k}{r}Q_r B Q_{k-r}.
$$
Marginalizing the other signs restores the ordinary free powers. With $E_i$ the physical energies, $\Delta_{ij}=E_i-E_j$ and $p_j=e^{-PE_j}/Z$, the common paired correlation is
$$
 \begin{aligned}
 c_k(t)&=Z^{-1}\operatorname{Tr}(B_k^*Q_t B_k Q_{P-2W-t})\\
       &=\sum_{i,j}p_j e^{2wE_j}|B_{ij}|^2
                  e^{-t\Delta_{ij}}
                  \left(\frac{1-e^{-\Delta_{ij}}}{2}\right)^{2k}.
 \end{aligned}                                                      \tag{5}
$$
Only the positive transfer spectrum enters. In the eigenbasis the right free length inside $B_k$ contributes $e^{-kE_j}$ to the matrix element after the binomial sum. Its square cancels the $2k$ added to the slot lengths. All contributions, including negative energy differences, are nonnegative.

Under $\mathsf U$ the $n$ products of paired signs are independent fair signs. Comparing $\mathsf P$ to the exponential tilt of $\mathsf U$ by $v$ times their sum gives
$$
 \frac{D_{\rm KL}(\mathsf P\Vert\mathsf U)}M
    \ge \tfrac12\big(v c_k(t)-\log\cosh v\big)
    \ge \frac{c_k(t)^2}{4}\quad\text{at }v=c_k(t).                  \tag{6}
$$
The last inequality uses $\log\cosh v\le v^2/2$. The reference here is uniform. To test only what the two records share, let $U,V$ be the first and second signs of each pair collected into two lists, $\mathsf Q=\mathsf P_U\otimes\mathsf P_V$ and $T=\sum_{i=1}^n U_iV_i$. For all sufficiently large $t$,
$$
                 c_k(t)^2/8\le I(U,V)/M
                    \le D_{\rm KL}(\mathsf P\Vert\mathsf U)/M .      \tag{7}
$$
Indeed, for $n\ge2$ expand
$$
 \mathbb E_{\mathsf Q}e^{vT}
    =(\cosh v)^n\sum_{S\subseteq\{1,\ldots,n\}}
        (\tanh v)^{|S|}\,
        \mathbb E\prod_{i\in S}U_i\,
        \mathbb E\prod_{i\in S}V_i .
$$
The two moments refer to separate marginals. Each has bound (2) with $A$ replaced by $A/2^k$ and distances on $n$ indices, since original index distances within either list are doubled. The singleton terms vanish. Use the same connected-component sum as in §3 with $y_0=eR A^2/2^{2k}$ and $y=y_0|\tanh v|$. If $y_0\le1/2$, then
$$
 \log\mathbb E_{\mathsf Q}e^{vT}
      \le n v^2/2+n y^2/(R(1-y))\le n v^2 ,
$$
using $R\ge1$. For $n=1$ the two marginals are fair, giving the same bound directly. The entropy inequality now gives $I(U,V)\ge n(v c_k(t)-v^2)$. Take $v=c_k(t)/2$ and apply the chain rule for the other side of (7). This comparison allows dependence within each list.

For the application suppose the reconstruction identifies $m$ and for every fixed $a>m$ there is a bounded reading $F$ as above, a fixed $u\in(0,a)$ and $b>0$ with
$$
     \sum_{u\le\Delta_{ij}<a} p_j e^{2wE_j}|B_{ij}|^2\ge b           \tag{8}
$$
on the ordered tails. This is a positive band bounded away from zero. We explicitly retain the lower endpoint because [an unweighted condition down to zero](WILSON_WINDOW_QUANTILE.md#2-detector-and-independent-windows) alone need not survive a temporal difference. A fixed positive continuum spectral interval with positive mass and convergence against compactly supported continuous test functions inside $(0,a)$ would suffice. Equation (4) of [the detector audit](wilson_swarm/results/continuum-20261231T204955432517Z.md) proposes this stronger localized weight with $w=1$. We keep its reconstruction and approximation inputs explicit.

Take the spatial period also equal to $P$ and $t\sim(\alpha/2)\log P$ with $\alpha>0$. Equations (5)–(8) imply
$$
 \frac{b^2}8\left(\frac{1-e^{-u}}2\right)^{4k} e^{-2at}
 \ \le\ \frac{I(U,V)}M
 \ \le\ C_{k,w}t^{-4k}.                                             \tag{9}
$$
If the middle term admits the stronger upper bound $P^{-\delta+o(1)}$ for a fixed $\delta>0$ and the applicable detectors on arbitrarily large retained periods with arbitrarily late meshes there, then $m\ge\delta/\alpha$. Indeed $m<a<\delta/\alpha$ would contradict (9) on those witnesses. The order $k\ge1$ can be fixed separately for each applicable detector. **The stronger Wilson estimate remains open.** For every fixed $k$ the right side of (9) decreases only as an inverse power of $\log P$. Letting $k$ grow also suppresses the band on the left and changes the constants on the right.

## 5. Why the exponent in the finite bound cannot be improved in this generality

Consider the symmetric two-state transition semigroup
$$
       Q_s=\Pi+e^{-\lambda s}(I-\Pi)
$$
with $\Pi$ the uniform projection. Use one tick per unit, $F$ the value $+1$ or $-1$ of the state at the left end of a strip of width $w=1$ and $B=\operatorname{diag}(1,-1)Q_w$. The ground-to-excited term in (5) alone is at least
$$
        \tfrac12 e^{-\lambda t}
              \left(\frac{1-e^{-\lambda}}2\right)^{2k}.
$$
Choosing $\lambda=1/t$ gives $c_k(t)\ge(2e)^{-1}(4t)^{-2k}$ since $1-e^{-x}\ge x/2$ for $0\le x\le1$. By (7) for large $t$ even the mutual information per bit is at least $(32e^2)^{-1}(4t)^{-4k}$. Thus the power in (1) is optimal uniformly over this elementary class of transfers, including with arbitrarily many slots. The transfer varies with $t$. This example concerns the scope of the method and says nothing against a positive mass in Wilson theory.

The [finite tests](scripts/check_wilson_alignment.py) also allow the point mark with zero padding, so that $W=k$. They enumerate all sign words in 54 two-state rings, compare the spectral correlation to the path calculation, test (6) and the product-marginal comparison (7) when its sufficient conditions hold, verify Parseval and check 5,670 nonsingleton moments against (2). In the 36 cases with the finite row estimate giving $x<1$ they also test (4). The examples have no continuum interpretation.
