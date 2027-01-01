# The direction of the normalized trace under one Migdal–Kadanoff step

22 December 2026 · [Full character interval](WILSON_MK_INTERVAL.md) · [Gemini Wave 12, §3](mass_gap_swarm_20261221/route_c_crossover/WAVE12_CROSSING_14541_AND_VORTEX_RP.md)

## 1. A comparison in the opposite direction

Use probability Haar on $SU(2)$ and the isotropic four-dimensional periodic gauge model. Write $f=\sum_{k\ge0}d_k c_k\chi_k$, $d_k=k+1$, with $c_0=1$, $c_k\ge0$, and set
$$
 \delta=\sum_{k\ge1} d_k^2 c_k,\qquad
 Rf=\left(\frac{f^4}{\int f^4}\right)^{*4}.
$$
Use the [ordinary integral ratio](WILSON_MK_INTERVAL.md#4-a-missing-comparison-involving-ordinary-integrals)
$$
 D(f,n)=2\log Z_f(n/2;n,n,n)-\log Z_f(n;n,n,n).
$$
For **every** nonconstant $f$ with $0<\delta\le0.0121$ and every even $n\ge40$,
$$
 \boxed{\displaystyle
  0<D(Rf,n)\le \frac{n^4}{10}(0.83)^{2n}D(f,2n)<0.086\,D(f,2n).}       \tag{1}
$$
In fact the gap of the coarse action **per fine time tick** strictly exceeds the gap of the fine action in this range. For the sequence in the interval calculation, (1) applies to both $f_9\to f_{10}$ and $f_{10}\to f_{11}$ for every $0<b\le 5/2$. The two differences in the proposed comparison are positive, with sum less than $3\cdot10^{-16}$. Thus a proof that sets each loss to zero by monotonicity would fail even on these particular boxes. A comparison with a positive error allowance remains possible. We give no estimate here for the sum of the first nine losses on the full interval.

## 2. A lower bound from four spatial links

Let $c=\max_{k\ge1}c_k>0$. Write $z_f(t)$ for the trace at integer time $t$ in units of the largest transfer eigenvalue and let $\lambda$ denote the largest excited eigenvalue in those units. On a spatial torus with all sides at least four,
$$
 \lambda\ \ge\ \left(\frac{1-\delta}{1+\delta}\right)^{13} c^4=:\ell.
                                                                    \tag{2}
$$
Indeed on gauge-invariant cut functions the transfer is $M^{1/2} A M^{1/2}$, where $M$ multiplies by the product of the spatial plaquette weights. Here $A$ convolves with $f$ independently on each spatial edge. It commutes with the vertex gauge action, so the intervening gauge average acts as the identity on this space. Its eigenvalues on a fixed collection of edge representations are the products of the $c_k$. Positivity, compactness and trace class follow from the expansion. The nonzero transfer eigenvalues are also those of $A^{1/2}M A^{1/2}$, with multiplicities.

Choose an elementary spatial square. Delete from $M$ all spatial factors touching any of its four links, at most $1+4\cdot3=13$ factors. Denote the result by $\widetilde M$. For the deleted model, before gauge projection the symmetric transfer factors as four free convolutions and the transfer on the remaining links. Its top eigenfunction is constant on the four free links. The other factor has a unique strictly positive Perron eigenfunction since the kernel is continuous and positive. It is gauge invariant by uniqueness. Multiplying this product eigenfunction by the character in a maximizing representation around the chosen square gives an orthogonal gauge-invariant eigenfunction with relative eigenvalue $c^4$. This uses Peter–Weyl on each of the four free links, including inversion on the reversed ones. Both eigenfunctions therefore survive gauge projection.

Since $(1-\delta)^{13}\widetilde M\le M\le(1+\delta)^{13}\widetilde M$, apply min–max after sandwiching by $A^{1/2}$, using the lower inequality for the second eigenvalue and the upper one for the first. This proves (2) with a cost independent of the volume. For any positive transfer in Perron units $z_f(2t)\le z_f(t)$, so
$$
 2\log z_f(t)-\log z_f(2t)\ge \log(1+\lambda^t)\ge\tfrac12\lambda^t.
                                                                    \tag{3}
$$

## 3. An upper bound with four temporal faces per tick

Let $V$ be the number of spatial vertices, keep the spatial sides at least four and take $t\ge4$. For $0<70\delta<1$ we claim
$$
 0\le 2\log z_f(t)-\log z_f(2t)
       \le \frac{Vt}{10}(70\delta)^{4t}.                            \tag{4}
$$
Here the upper bound also gives a gap estimate on each fixed spatial torus by taking roots in (3). Namely $\lambda\le (70\delta)^4$.

**An analytic disk for the logarithm.** Put $g=f-1$. For any subset $S$ of plaquettes in either box let $Z_S(y)$ be the integral of $\prod_{p\in S}(1+y g(U_p))$. Join plaquettes sharing a link. The graph has degree at most 20. For $P\subseteq S$ the coefficient integral $w(P)=\int\prod_{p\in P}g(U_p)$ factors over connected components and $|w(P)|\le\delta^{|P|}$. If any link occurs only once, integration of that link gives zero. Hence a nonempty $P$ of nonzero weight has at least five plaquettes, since each of the four links of one plaquette requires a distinct other plaquette. The side restrictions ensure two distinct plaquettes cannot share two links.

On $|y|\le1/(70\delta)$ every $Z_S$ is nonzero and for $x\in S$
$$
 \left|\frac{Z_S}{Z_{S\setminus\{x\}}}-1\right|\le q=\frac1{250}.
$$
Induct on $|S|$, starting with $Z_\varnothing=1$. In $Z_S-Z_{S\setminus\{x\}}$ sum over the connected selected component $P$ containing $x$. Its contribution is $y^{|P|}w(P)Z_{S\setminus N[P]}$, where $N[P]$ is the closed neighborhood of $P$. Dividing by $Z_{S\setminus\{x\}}$ costs at most $(1-q)^{-21|P|}$ by successive deletions on smaller sets. Thus each term of size $j$ costs at most $u^j$, $u=(1-q)^{-21}/70$.

Order the neighbors at every vertex of the plaquette graph and take a deterministic rooted spanning tree of each connected set through $x$. Recording the neighbor slots gives a rooted tree with 20 possible child slots at each node. This encoding is injective since $x$ and the slots recover every vertex. Its counting series is bounded by the series $T=u(1+T)^{20}$ obtained by iteration from zero. The elementary rational checks
$$
 u(1+0.026)^{20}<0.026,\qquad
 0.026-u-20u^2-590u^3-20540u^4<q
$$
bound the sum over sizes $j\ge5$ by $q$, subtracting the first four coefficients of the full tree series. This closes the induction. On the branch zero at $y=0$, adding logarithms of the deletion ratios now gives $|\log Z_S(y)|\le-|S|\log(1-q)<|S|/240$.

**Cancellation in the two periods.** Mark the temporal faces in each slab from time $i$ to $i+1$ by a separate variable $x_{i\bmod t}$ multiplying $y g$. Both periods $t,2t$ use the same $t$ variables. At any one actual slab the selected temporal faces correspond to spatial edges, with their endpoints corresponding to temporal links. If the coefficient integral is nonzero, this edge graph is either empty or has no degree-one vertex. In the latter case it has a cycle and at least four edges. This conclusion applies separately to both copies of a slab in period $2t$. Consequently every monomial of the formal logarithm has exponent either zero or at least four in each $x_i$, by expansion in products of $Z-1$.

When $x_i=0$, the $2t$ integral splits into two independent copies of the period-$t$ integral with that same slab omitted. The deleted temporal links integrate to one and the two remaining sets of slices are disjoint. The difference $2\log Z_t-\log Z_{2t}$ is therefore zero formally after any such substitution. Every surviving monomial has exponent at least four in **every** $x_i$, and degree at least $4t$ in $y$. Set all $x_i=1$. The difference is analytic on the disk above, has a zero of order at least $4t$ at zero, and is bounded by $(2\cdot6Vt+6V(2t))/240=Vt/10$. Apply the maximum principle after dividing by $y^{4t}$ and evaluate at $y=1$. The Perron factors cancel, proving (4).

## 4. Comparing the bounds

Write $\delta_R=\|Rf-1\|_A$, with the character norm of [the interval proof](WILSON_MK_INTERVAL.md#2-enclosing-all-modes-on-each-interval). Put $B=4+6\delta+4\delta^2+\delta^3$. Then
$$
 \delta_R\le B^4 c^3\delta,\qquad c\le\delta/4.                     \tag{5}
$$
Indeed for central functions $h,k$ the supremum of the normalized coefficients of $hk$ is at most $\sup_i |c_i(h)|\,\|k\|_A$. This follows by the character product rule, since for fixed $j,l$ the sum of $d_i$ over $i$ with $\chi_l$ in $\chi_i\chi_j$ equals $d_j d_l$. Expand $(1+g)^4-1$ with $g=f-1$. Its norm is at most $B\delta$ and its coefficient supremum at most $Bc$. Dividing the fourth power by its Haar integral only improves these bounds on nonconstant modes, since $\int f^4\ge1$. The fourfold convolution raises each normalized coefficient to the fourth power. Using the supremum on three copies gives (5). Moreover $Rf$ is nonconstant, since the term $4g$ contributes to a nonconstant mode and all other contributions in that mode are nonnegative.

For $0<\delta\le0.0121$ the right side of (5) is at most $B^4\delta^4/64<10^{-7}$. Also
$$
 \frac{70\delta_R}{\sqrt{\ell}}
 \le \frac{70 B^4\delta^2}{4}
       \left(\frac{1+\delta}{1-\delta}\right)^{13/2}
 <0.83.                                                           \tag{6}
$$
The last comparison follows by squaring at $\delta=121/10000$. Use (4) for $Rf$ at $t=n/2$ and (2)–(3) for $f$ at $t=n$. Their quotient is at most $(n^4/10)(70\delta_R/\sqrt{\ell})^{2n}$. The bound in (1) decreases for $n\ge40$ by the successive ratio test. This proves (1).

For any two spatial tori with sides at least four, use their respective gaps $\gamma_f,\gamma_{Rf}$ in their own time ticks. Equations (2), (4) and (6) imply
$$
  \frac12\gamma_{Rf}-\gamma_f
  \ \ge\ -2\log(70\delta_R/\sqrt{\ell})\ >\ 0.37 .
$$
In particular neither the normalized ratio nor the gap has the direct comparison direction that would transfer the coarse certificate without loss.

## 5. The actual last two steps

In [the interval calculation](scripts/wilson_mk_interval.py) retain the character norm at iteration nine. The following additional check uses exactly its pointwise powers, tail and normalization enclosures. Run from the repository root.

~~~python
import sys
sys.path.insert(0, 'scripts')
import wilson_mk_interval as m

m.ctx.prec = 160
h = m.A(1)/16
for i in range(20):
    seq, tail = m.initial(h*(2*i+1), h)
    g, tail = m.convolve(seq, m.A(0), tail)
    for j in range(2, 10):
        g, tail = m.step(g, tail)
    delta = tail + sum((k+1)*m.norm(g[k]) for k in range(1, m.N+1))
    m.check(delta < m.A(12085)/10**6, 'ninth step')
~~~

This gives $\delta_9<0.012085$ on the full interval. Equations (5) and (4) give $\delta_{10}<10^{-7}$ and gaps respectively greater than $0.66$, $47$ and $238$ for $f_9,f_{10},f_{11}$, using $\delta_{11}\le2\cdot10^{-28}$ from the saved interval bound. All three gap bounds here use spatial sides at least four. The Wilson fundamental coefficient is positive at $b>0$ and stays positive under the recursion. Hence for $0<b\le 5/2$
$$
 \begin{aligned}
 D(f_9,160)&>D(f_{10},80)>D(f_{11},40),\\
 D(f_9,160)-D(f_{11},40)
 &\le \frac{160^4}{20}(70\cdot0.0121)^{320}<3\cdot10^{-16}.
 \end{aligned}
$$
At $b=0$ all costs vanish. Thus in the [proposed sum](WILSON_MK_INTERVAL.md#4-a-missing-comparison-involving-ordinary-integrals) one may reserve $3\cdot10^{-16}$ for the last two terms. This is a statement about those two losses only. The separate [nonlinear influence estimate](WILSON_MK_COMPARISON.md) improves the upper bound to $6.86\cdot10^{-23}$ for the last **three** absolute losses combined.

## 6. The leading Wilson powers at fixed volume

The reason for the direction is also visible at the first step. For $f_b=e^{b\tau}/\int e^{b\tau}$ and fixed even $n\ge6$, as $b\downarrow0$,
$$
 \begin{aligned}
 D(f_b,2n)&=6(2n)^3(b/4)^{4n}(1+O_n(b)),\\
 D(Rf_b,n)&=6n^3 b^{8n}(1+O_n(b^2)).
 \end{aligned}
$$
To see this, first set $M=1$ in the transfer at spatial side $L\ge6$. A nonconstant gauge-invariant edge representation block has no vertex with only one incident nontrivial representation, by averaging at that vertex. Its support contains a cycle. Exactly four nontrivial edges require an elementary square. For four fundamental labels the invariant space on that square is one-dimensional, since at every vertex the trivial representation occurs once in the product of the two incident factors. There are $3L^3$ choices of square. Every other excited block has sum of labels at least five.

The Wilson coefficients satisfy $c_k=I_{k+1}(b)/I_1(b)\le (b/2)^k/(k+1)!$ by termwise series comparison, with $c_1=b/4+O(b^3)$. For $Rf_b$ the coefficients are $c_k(4b)^4$ and the fundamental is $b^4(1+O(b^2))$. At any fixed integer time $t\ge1$ the remaining excited trace is $O_{L,t}(b^{5t})$ or $O_{L,t}(b^{20t})$, respectively, using the full edge multiplicity bound $\prod_e d_{k_e}^2$ and the factorial estimate. Restoring $M$ changes each eigenvalue in Perron units by factors between $\inf M/\sup M$ and $\sup M/\inf M$ by the same min–max argument as in §2. These ratios are $1+O_L(b)$ or $1+O_L(b^4)$, respectively. Taking twice the log trace at $t=L/2$ and subtracting the log trace at $2t$ gives the displayed expansions. In particular, even a fixed multiplicative allowance on the coarse cost alone cannot bound the fine cost uniformly down to $b=0$.
