# From a bounded zero-momentum count to an ordinary cluster

28 December 2026 · Conditional proof for review · [Pressure estimate](WILSON_INVARIANT_PRESSURE_RETURN.md) · [Earlier dyadic comparison](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) · [Criterion](WILSON_INVARIANT_CLUSTER_CRITERION.md)

## 1. A finite-dimensional allowance

Use the compactness, momentum and ordinary transfer hypotheses of [dyadic momentum](WILSON_DYADIC_MOMENTUM.md#1-what-small-vacuum-pressure-buys), including all ratios and common compatible meshes. Work with its $P$ in units of the chosen width and suppose
$$
    p_3(1/2,1,1)\le\epsilon=e^{-H},\qquad W\ge 2+P,\quad
    H,W\to\infty,\qquad\log W=o(H).
$$
Suppose that on the unit spatial cube the $(b+1)$-st neutral zero-momentum scaled energy, counting the vacuum first, has liminf at least $1$, for a **fixed positive integer** $b$. We allow every parity. The conclusion will use the full ordinary trace, including all electric sectors. The asymptotic estimates only require a single sufficiently favorable set of parameters, with thresholds depending on $b$.

Take
$$
       m=\lceil W^2\rceil,\qquad M=\lceil e^{H/30}\rceil,\qquad
                 T_0=M[(M-1)/(m-1)]^3 .
$$
The same indexed energy at the $m$ cube is at least $1/(16m^3)$ in the limit. Apply the [three ordered comparisons](WILSON_DYADIC_MOMENTUM.md#5-returning-the-thermal-estimate-to-a-box-with-a-tested-gap) at index $b+1$, retaining the vacuum as index 1. Each step costs a factor at most $2m$ and additive loss at most $m^2\epsilon$, using left endpoint $1/2$. At the unit cube choose common translation moduli detecting every nonzero integer momentum up to energy 2, using the integer lift. At the target the true zero space is a subspace of the projected one. This gives the stated lower bound even if, on a further extraction, some levels leave every finite energy range. In particular on sufficiently fine meshes the real neutral zero-momentum spectral subspace of $1-T$ below $1/(32m^3 n)$ has dimension at most $b$, with $T$ the Markov transfer and $n$ ticks per scaled unit. Reality follows by conjugation on this character.

## 2. Counting divisibility classes when the moduli need not be constant

Put
$$
 E_*=W^2/T_0,\quad q=\lceil4W\rceil,\quad
 J=\lfloor W^{b+6}\rfloor,\quad k=2\lceil10 J^3\rceil,\quad d=k^2 .
$$
At the $m$ cube, among all ordinary levels through scaled energy $E_*$ in the limiting list, a fixed component of integer momentum has at most $C_b q^{b+1}$ different indices $i$ of the form
$$
                           p=2^i d (2a+1),\quad i\ge0.              \tag{1}
$$
To prove this take one eigenfunction $f_j$ for each of any proposed finite list of different indices, on sufficiently fine compatible meshes, with energy at most $2 E_*$, definite momenta and definite electric characters. Use unit norm in the stationary probability. The lifted labels persist by extraction, and divisibility for any fixed finite list can be imposed. The function $|f_j|$ is real, neutral and translation invariant. It has one-step Dirichlet form at most $2E_*/n$ by contraction. Its distance from the real subspace of §1 is at most
$$
                 \sqrt{64m^3 E_*}=o(1/q).
$$
Cover the unit ball of that subspace with a $1/(16q)$ net of size at most $(1+32q)^b$ by disjoint half-radius ball packing. If there are more than $q(1+32q)^b$ indices, some $q$ of the moduli have pairwise $L^2$ distances at most $1/(3q)$. The net may depend on the mesh. The argument below is uniform over the chosen sublist.

For each nonempty subset $I$ of these $q$ states use
$$
           w_I=\min_{j\in I}|f_j|\prod_{j\in I}\frac{f_j}{|f_j|},
$$
setting it to zero if a factor vanishes. Use $w_\varnothing=1$. Its norm is at least $1- q/(3q)>1/2$ by comparing the minimum to any one modulus in the subset and summing absolute differences. For two lists $z,z'$ of complex numbers the change of this function is at most $2\sum_j|z_j-z'_j|$. Indeed the minimum changes by at most the sum, and telescoping the phase differences multiplied by the smaller minimum costs at most another such sum by the squared chord identity. At a zero minimum the phase term can be omitted. Hence
$$
             \mathcal E(w_I)\le 8 q^2 E_*/n
$$
by the triangle inequality on the stationary pair. The common minimum is essential here, since individual moduli could have small means.

The functions transform under the sums of their respective momenta. These are all different by the least power of two in a symmetric difference of two subsets in (1), even working modulo $2^{1+\max i}d$. The variational principle thus gives $2^q$ eigenvalues at least $1-32q^2 E_*/n$. Take the mesh limit at clock 1. The [ordinary log estimate](WILSON_DYADIC_MOMENTUM.md#2-estimates-on-a-change-of-shape) gives
$$
                q\log2-32q^2 E_*\le P+m^3\epsilon ,
$$
which fails for large $W$. This proves the count. It did not require that any nonconstant level in the first $b$ have positive limiting energy.

## 3. From divisibility to a bounded trace

Use the [consecutive shift and comparison estimates (13)–(14)](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) at the orders just specified. To check the changed parameters, $d\ge100J^6$, $J,k,d=e^{o(H)}$, $M/J\to\infty$, and $d^2(M^4\epsilon+Pk/M)=o(1)$. Thus all comparison shapes for Fejér order $J$ have minimum length at least 1 and volume $O(M^4)$. The proof there uses variation through $J$ at most $C W(1+\log J)$, valid for every even modulus $D\ge2d$ with $\gamma=4$. It bounds the probability of $p\equiv D/2\bmod D$ on the $M$ cube at clock $M$ by $C W(1+\log J)/J$. Nondivisibility by $d$ has probability $o(1)$ there by (8) of that argument. Comparison (14) transfers the upper bound for any finite union to the $m$ cube at $T_0$ with a factor $1+o(1)$ independent of the number of residues.

Take $D=2^{i+1}d$ for the indices of §2. The sum bound is $O_b(q^{b+1}W(1+\log J)/J)=o(1)$. Higher energies have thermal probability at most $\exp(P+(T_0/2)m^3\epsilon-W^2/2)=o(1)$. Take a union over the three components. Thus the fraction of the full trace on moving levels is $o(1)$ at $(T_0;m,m,m)$.

Write $z(t;L)$ for the ordinary Perron-normalized trace on a spatial cube of side $L$. Neutral zero-momentum levels beyond $b$ contribute at most
$$
         \exp\{P+m^3\epsilon-(T_0-1)/(16m^3)\}=o(1).
$$
The first $b$ contribute at most $b$. Since the ordinary trace is at most eight times the neutral one by [positive center averaging](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../neutral/center.md), it follows that
$$
        z(T_0;m)\le8b+o(1)+o(1)z(T_0;m),\qquad z(T_0;m)\le8b+o(1).
$$

## 4. Producing a seed for all larger cubes

Let $L_j=2^{j+1}T_0$ and $a_j=z(L_j/2;L_j)$, $b_j=z(L_j;L_j)$. Increasing the spatial sides at fixed clock as in [the ordinary shape bound](WILSON_DYADIC_MOMENTUM.md#2-estimates-on-a-change-of-shape) gives
$$
            a_0\le 8b+o(1),\qquad a_{j+1}\le b_j+o(1)
$$
on every fixed finite range of $j$. Indeed including the starting bulk-subtracted vacuum and then increasing the volume costs at most $L_{j+1}^4\epsilon$ in the log, tending to zero since $16/30<1$. Also $1\le b_j\le a_j$. Hence for any fixed $\eta>0$ there is a $j$ in a bounded range depending only on $b,\eta$ with $a_j-b_j\le\eta$. Otherwise summing the decreases for more than $(8b+1)/\eta$ steps violates $a_j\ge1$.

Writing $a_j=\sum x_i,\ b_j=\sum x_i^2$ gives $|a_j-k_0|\le2\eta$, $|b_j-k_0|\le3\eta$ for $k_0=\#\{i:x_i\ge1/2\}$ by $|x-\mathbf1_{x\ge1/2}|\le2x(1-x)$. Take $\eta<1/10$ so $1\le k_0\le 8b$. Choose it also below one sixth of the common tolerance of [K1381–82](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../swarm/sign/thermal_seed.md) for $1\le k_0\le8b$ and aspect bound $\max(8,8b+1)$. These are fixed constants. At this single rational side, pass to the fine meshes with slack, using even tick counts. The selected side and a physical upper bound on it depend only on the successful parameters and the common tolerances. Further extractions may choose different $j$, since the list of candidate seeds is finite with a common upper bound.

K1382 now bounds the $(8b+1)$-st ordinary energy away from zero in physical units uniformly on sufficiently large spatial cubes at all sufficiently fine cutoffs. Its accompanying half-clock estimate, as used in [A217](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../gap/three.md#2-proof-and-tolerances), gives the trace hypothesis of [A198](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../gap/finite_rank.md). This conclusion is conditional on the cited comparison and finite-seed arguments. It leaves the behavior of the first $8b$ levels open.

