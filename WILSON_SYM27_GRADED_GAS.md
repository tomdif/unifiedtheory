# Summing disappearing components and retaining nonnegative insertions

23 December 2026 · Proof for review · [Connected integral estimate](WILSON_SYM27_INSERTIONS.md) · [Transport of sources](WILSON_SYM27_SMALL_SOURCES.md)

## 1. A counting bound with grades

Here we give the finite combinatorial and sign arguments for a marked integration. A **grade** is a positive integer assigned to a choice. Grades add when choices are combined. The purpose is to reserve a factor for the spatial cost of attaching an earlier component, even if its grade is arbitrarily large.

Start on a finite set of cells and take a finite collection of labels $u$. Each has a nonempty set $S_u$ of cells, a grade $j_u\ge1$ and a weight majorant $a_u\ge0$. Two labels are neighbors when the distance between their sets is at most $R$, including a label paired with itself. For a set or a list of labels use $S$ for their union and $j$ for the sum of their grades. Assume
$$
  |B_R(S_u)|\le B j_u,\qquad
  \sup_x\sum_{u:\ x\in S_u} a_u e^{3\theta j_u}\le \varepsilon,
                       \qquad B\varepsilon\le\theta,\quad \theta>0.    \tag{1}
$$
The value of $B$ here is a geometric bound, unrelated to the starting coupling. We can allow countably many labels with finite sums by positive approximation.

Form components $C$ which are connected sets of **distinct** labels, with one component per such set or a subset of these possibilities. Allow any further local restrictions. If there are internal choices, assume the sum of the corresponding majorants is at most $\prod_{u\in C}a_u$. Then
$$
       \sup_x\sum_{C:\ x\in S_C} e^{2\theta j_C}\prod_{u\in C}a_u
                                  \le\varepsilon .                    \tag{2}
$$
For the proof root at any label containing $x$. The sum of the rooted trees with weight $\tilde a_u=e^{2\theta j_u}a_u$ and neighboring parent and child is majorized by the recursion
$$
             T^{(0)}_u=\tilde a_u,\qquad
             T^{(l+1)}_u=\tilde a_u
                            \exp\!\left(\sum_{v\sim u}T^{(l)}_v\right).
$$
Indeed, for distinct labels the factorials for unordered children are canceled exactly by the orderings in each power. Every connected set admits a spanning tree and further terms are nonnegative. By (1) the exponent using $T^{(l)}_v\le a_v e^{3\theta j_v}$ is at most $B j_u\varepsilon\le\theta j_u$. This proves the same bound on the next iterate. Sum over the roots to obtain (2). The identical proof with $1/m!$ for $m$ ordered vertices other than a fixed root counts rooted trees with repetitions allowed. For this version the children split the remaining vertex indices into ordered lists of disjoint sets. The multinomial coefficients cancel the vertex factorials of those sets and the child factorial removes the ordering. This is the exponential generating function recursion above.

### 1.1 The logarithm

For any subcollection of free components with real or complex activities $z_C$ satisfying $|z_C|\le\prod_{u\in C}a_u$, use incompatibility $C\sim C'$ at distance at most $R$ between the two unions. The gas partition function sums $\prod z_C$ over pairwise compatible families, including the empty family. Its logarithm at the branch through zero is a sum of terms
$$
 c_Q=\frac{\phi(C_1,\ldots,C_l)}{l!}\prod_{p=1}^l z_{C_p},\qquad
 \phi=\sum_{G\ {\rm connected}}(-1)^{|E(G)|},                         \tag{3}
$$
over ordered nonempty lists $Q=(C_1,\ldots,C_l)$ allowing repetitions. $G$ ranges over spanning connected subgraphs of the incompatibility graph on these indices. A single vertex has coefficient one. An additional compatible environment can exclude any subcollection of $C$ by setting their activities to zero.

For completeness, expand the product over index pairs of $1-\mathbf1_{C_p\sim C_q}$. The graph components partition the indices, which proves the exponential formula for (3) as formal series. For the absolute bound give the incompatibility edges distinct costs. Associate to a connected subgraph the tree accepted by increasing-cost greedy selection. For a fixed spanning tree the possible subgraphs are the tree plus any subset of the remaining edges that are costlier than every tree edge on their path. For necessity, when a nontree edge is skipped its endpoints already have a path of cheaper accepted edges. For sufficiency process in increasing order, when each added edge is skipped and the tree is accepted. Hence the absolute alternating sum for each tree is at most one. This proves $|\phi|$ is bounded by the number of spanning trees, including disconnected and repeated-label cases.

Applying the rooted tree estimate to components using (2), the bound $|B_R(S_C)|\le B j_C$ and a further expenditure $\theta j_C$, we obtain
$$
 \sup_x\sum_{Q:\ x\in S_Q}
       e^{\theta j_Q}\frac{|\phi(Q)|}{l!}
                   \prod_{p=1}^l\prod_{u\in C_p}a_u\le\varepsilon .    \tag{4}
$$
Rooting the list in a component containing $x$ only overcounts and gives the remaining factorial $1/(l-1)!$. This proves absolute convergence, with room to scale every activity by a common factor near one. The formal identity therefore gives the actual exponential identity at these activities by analytic continuation along the common scalar parameter. For nonnegative activities this is the ordinary real logarithm. The proof also gives the estimate with any subset of components excluded.

## 2. Numbers for one decreasing-parameter step

Let $b=b_i$, $x=x_i=b+O(1)$ and $x'=x_{i+1}=b+O(1)$ with $x-x'\ge\sigma>0$. The input and output volumes may be arbitrary. Fix $c>0$, then $0<\delta<c/20$, and put
$$
        r_k=\delta(k+1),\qquad
        \theta=\delta\sigma/8,\qquad
        \lambda=7\delta/10 .                                         \tag{5}
$$
A label is one of the following possibilities. We count the weights at a cell in its reading set. Polynomial factors in $b$ below have fixed degrees and constants. Their dependence on the finite grade cutoff is allowed. The geometry in (1) has $B\le C b^p$.

* Each newly charged site or large link has grade 1 and majorant $e^{-c b}$. At each cell there are at most polynomially many such readings.
* An old marked label $P$ has previous grade $j\ge1$ and $1\le m(P)\le j$ marked sites. Its new grade as a label is $j+m(P)$ and its majorant is $z_P^* e^{-c b m(P)}$. Assume the sum of $z_P^*$ at a cell at fixed previous grade $j$ is at most $C b^p e^{-r_j x}$. There is no upper cutoff on $j$.
* A smooth insertion of grade $k$, $1\le k\le K$, has at most $C b^p e^{-r_k x}$ as the sum of its majorants at a cell. An optional interaction at such grade can instead have $C b^p e^{-(r_k-\delta/8)x}$ there. It is admissible only in a component also containing an old marked label.

Use these majorants $a_u^0$, and apply §1 with
$$
             a_u=a_u^0
              \exp\!\left(\delta x' j_u+\lambda b+\delta b\,d_u\right),
                                                                         \tag{6}
$$
where $d_u=1$ for the first two types, zero for the last two. Then (1) holds with $\varepsilon=e^{-\delta b/16}$ for sufficiently large $b$. For an optional interaction the constant in the leading exponent after weighting is at most $-\delta+\delta/8+7\delta/10=-7\delta/40$, and smooth labels cost still less. Fresh labels use $c>20\delta$. For old marks, $3\theta(j+m)\le 6\theta j$ while $\delta(x'-x)j\le-\delta\sigma j$. The unused exponential $e^{-\delta\sigma j/4}$ is summable at arbitrary $j$. The factor $e^{-c b m}$ covers the new grades from $m$ and both fixed costs per label with a further margin. This is why a constant to the power of the old grade cannot be spent without first checking its value.

Consequently the sum of the majorants of actual connected components at any cell, and the sum for logarithm terms in (3), have the following bounds, with the indicated factors retained in the sums. If $k$ is total grade, $l_0$ the total number of original labels with multiplicity, and $l_1$ the number with $d_u=1$, then **multiplying** the absolute majorant of each term by
$$
               e^{\,\delta x' k+\lambda b\, l_0+\delta b\,l_1
                                                      +\theta k}       \tag{7}
$$
gives a sum at most $\varepsilon$. In particular:

1. A component retaining a new marked site has $l_1\ge1$. At grade $k$ its bound summed at a cell is at most $e^{-r_k x'}$ even after absorbing any fixed polynomial in $b$. This holds uniformly in $k$.
2. A term in (3) of grade $k\le K$, other than a single smooth label alone, has $l_0\ge2$ or $l_1\ge1$. The absolute sum at a cell, even with a fixed polynomial cost, is at most $e^{-(r_k+\delta/4)x}$ after increasing the threshold. Indeed $2\lambda=1.4\delta$ and $k|x-x'|=O_K(1)$. Products of local differentiated weights obey the same bound if the factors through the required fixed derivative order have at most polynomial losses on the original majorants. The product rule then costs a further constant depending on $K$ and the order.
3. With $M$ cells, the absolute sum of all log terms of grade $>K$ is at most $M\varepsilon e^{-\delta x'(K+1)}$. For a desired $D>0$, fix $K$ with $\delta K>D+2$ before choosing the large-$b$ threshold. The error is then less than $M e^{-(D+1)b}$. The argument applies uniformly to every choice of retained components.

These are absolute estimates. No compensation of positive and negative cluster terms is used for their sizes.

## 3. Exclusions against fixed retained components

Let $\mathcal P$ be a compatible family of retained components. The free sum has to exclude every $C$ incompatible with any $P\in\mathcal P$. By (3) a cluster $Q$ in its log is present exactly if no component in $Q$ touches the retained family, where touching means incompatibility. Thus to the stated precision the log is
$$
       \sum_{j_Q\le K} c_Q(V)
             -\sum_{j_Q\le K}c_Q(V)
                  \mathbf1\{\text{some }P\in\mathcal P
                                            \text{ touches }Q\}.       \tag{8}
$$
All terms may be computed with the same prescribed free extension. Their values on an excluded patch are immaterial since the two terms cancel. Each correction in the second sum has absolute majorant given by the corresponding norm bound in (3). The single smooth labels can have size $C e^{-r_k x}$, with polynomially many readings. Hence the summed corrections satisfy the optional-interaction allowance of §2 at the next step. The same is true if one adds a fixed number per anchor of further corrections of size $C e^{-r_k x}$ with the same finite patch and contact properties. We detail how to retain their signs without signed activities in the next integration.

Consider any such correction $w_q(V,\mathcal P)$ with absolute bound $d_q\ge0$ independent of both $V$ and the retained family. Suppose it depends on retained labels only through their contacts in a fixed local test, and vanishes if its contact count $n_q=\sum_{P\in\mathcal P} t_q(P)$ is zero. Here $t_q(P)\in\{0,1\}$ depends only on the geometry of the retained label, and on the specified index $q$. Assume $n_q\le C_K$ on compatible families. Put
$$
        \psi_q(V,\mathcal P)
              =\exp(w_q(V,\mathcal P)+d_q n_q)-1 .
$$
Then $\psi_q\ge0$, vanishes with $n_q$, and is at most $2(C_K+1)d_q$ if $d_q$ is sufficiently small. Exactly,
$$
 \left(\prod_{P\in\mathcal P} z_P\right)
       \exp\!\left(\sum_q w_q\right)
  =\prod_{P\in\mathcal P}\left[
            z_P\exp\!\left(-\sum_q d_q t_q(P)\right)\right]
                                 \prod_q(1+\psi_q).                   \tag{9}
$$
The first multiplier is at most one and independent of the field. In (8) each contact is at distance $\le R$ from $S_Q$. If $S_Q$ lies in a ball of radius $C_K b$ and $R$ is a fixed positive multiple of $b$, choose one witness point in every touching footprint. Different retained footprints are separated by more than $R$. Packing in the enlarged ball gives a fixed bound on $n_q$, regardless of the grades of those retained labels. The same proof applies to any fixed-radius multiple of $b$ for a further contact test. A contact specifically requiring a marked site can use that site as witness. This proves the claimed allowance for $\psi_q$ with a fixed polynomial factor. The possibly large number of $q$ touching a large $P$ in its single-label multiplier is harmless since the sum has negative sign.

In expanding $\prod(1+\psi_q)$ on the next step, a selected index $q$ has a reading set including the region tested for contact. Every possibly contacting old label is then joined to the component of $q$. In particular evaluating $\psi_q$ within its component reproduces the count including any absences. A selected $\psi_q$ cannot occur as a nonzero singleton. This proves the last admissibility condition of §2 for this construction.

## 4. The linear singleton

Take an input correction $g^\#$ at one site with $|g^\#|\le a=e^{-r_k x}$ and no dependence on the old labels. The identity
$$
            e^{-g^\#}=e^{-a}(1+u),\qquad
            u=e^{a-g^\#}-1\ge0                                      \tag{10}
$$
gives a smooth-label majorant $3a$ for large $b$. The term in (3) for one component consisting just of this selected label is $c=\Theta\,\mathbb E u$, where the expectation uses its local conditional reference and $\Theta\in[0,1]$ is the extension cutoff. Even if $g^\#$ is merely measurable, the integral obeys the derivative estimate (9) of [the insertion proof](WILSON_SYM27_INSERTIONS.md#5-a-free-component-as-a-function-of-the-prescribed-links). Exactly
$$
       c=\Theta(a-\mathbb E g^\#)
              +\Theta\,\mathbb E[e^{a-g^\#}-1-a+g^\#].                \tag{11}
$$
In the **first** sum of (8) place the second term at grade $2k$. Its integrand costs $C a^2$, so $2r_k=r_{2k}+\delta$ gives the higher precision of §2, including derivatives. If $2k>K$ put just this term into the error. In the **second** sum of (8) keep the original $c$ at grade $k$, without any splitting. On a quiet patch the first term of (11) combines with the $-a$ of (10) to give $-\mathbb E g^\#$, the linear term of [the small-source recursion](WILSON_SYM27_SMALL_SOURCES.md#4-finite-readings-for-the-linear-term). Any discrepancy near a retained mark can be treated in (9). This isolates the only term of the same grade requiring long-time linear stability.

The estimates rely on the geometric reading sets and the positive integral majorants specified above. They are a finite gas calculation. To use them repeatedly one must construct the next set of readings and prove their bounds without increasing the constants at every step.
