# The first information in a random list of Wilson link measurements

30 December 2026 (New York) · Proof for review · [Measurement rule](WILSON_BINARY_POSTERIOR.md) · [Variance test](WILSON_NOISY_BANDS.md) · [Conditional plaquette estimate](WILSON_WIDE_CONDITIONAL_PRICE.md) · [Checks](scripts/check_wilson_noisy_bands.py) · [More probes](WILSON_DILUTE_INFORMATION.md)

## 1. A weak-coupling result before most links have been seen

Take the ordinary four-dimensional periodic $SU(2)$ Wilson cube of even integer side $r$ with $b\to\infty$, and assume $r$ grows faster than any fixed power of $b$. Write $O=[Y]$ for the entire orbit under vertex gauge transformations. A trial selects one positive link uniformly, then a uniform real coordinate of its unit quaternion. Independently given the field and selections, the sign returned has mean half that coordinate. $L_j$ includes all $j$ selected indices and all signs, including repetitions. Write $z=j/r^3$. Take $1\le z\le b^C$ with fixed $C$.

Use the $L^2$ prediction and ordinary moment inputs specified in §3. They are the weak-coupling estimates in the project for the actual plaquette, with their analytic patch hypotheses. The orbit integration and random graph estimates below are independent of those hypotheses. Then in nats
$$
 \boxed{\displaystyle
        I(O;L_j)=
           \frac{9}{8192(2^{20}-1)}\,\frac{z^4}{b^2}
                                \big(1+O(b^{-1/2})\big).}          \tag{1}
$$
There is a different result for **predicting a bounded reading** from the measurements. For every real $|f(O)|\le1$,
$$
 \boxed{\displaystyle
       \operatorname{Var}(\mathbb E[f(O)\mid L_j])
            \le C_1 z b^{-5/4}\sqrt{\operatorname{Var}f}.}          \tag{2}
$$
The bound is uniform in the function, which can use the whole orbit and change with the lattice. In particular at $j=\lfloor r^3 b\rfloor$ the information about the orbit grows as a positive constant times $b^2$ while the explained variance of **every** such reading is $O(b^{-1/4})$. The measurements can convey many small, location-dependent pieces of information while explaining little about any one reading specified before their locations are drawn. Equation (2) does not bound the fraction of variance explained for a reading of arbitrarily small variance.

The key comparison uses two records at independent locations with **independent gauge choices conditional on one common orbit**. They do not share a single orientation for their off-orbit coordinates. Equivalently each is drawn independently from $\mathcal L(L_j\mid O)$. For this pair,
$$
             I(L_j;L'_j)=O(z^4 b^{-5}).                            \tag{3}
$$
The extra three inverse powers in (3) compared with (1) use prediction from outside a growing patch in the Wilson law. Section 5 applies (2) directly to the missing variance estimate.

## 2. Integrating out the vertex frames

Fix the selected indices. Separate their links into connected components by common endpoints, counting repeated trials on a link. Given $O$, the sign lists from different components are independent, since an independent Haar rotation at each vertex generates the conditional orbit law. An acyclic component, even with repeated observations, has a distribution independent of $O$. Traversing its tree from a root gives independent Haar links. On a cube of side at least six every cyclic component with just four trials is a single plaquette with each link observed once.

Use the basis $1,\mathbf i,\mathbf j,\mathbf k$ and traverse such a square in order. Replace the selected basis element by its conjugate on a link traversed backwards, since $\langle a,q^{-1}\rangle=\langle\bar a,q\rangle$. Write these basis elements as $a_1,\ldots,a_4$, let $W=\operatorname{Re}U_p$, and put
$$
               \sigma=\operatorname{Re}(a_1a_2a_3a_4),
                         \qquad \alpha=2^{-10}.
$$
For the four signs $s=(s_1,\ldots,s_4)$ one has the exact conditional probability
$$
             \Pr(s\mid O,\text{indices})
                   =2^{-4}\left(1+\alpha\sigma W\prod_i s_i\right).
                                                                    \tag{4}
$$
All nonempty proper subsets of links are forests and their product moments vanish. Given the rotation at the starting vertex, the first three traversed links $q_1,q_2,q_3$ are independent Haar variables. The last is $(q_1q_2q_3)^{-1}H$ with $H$ the holonomy in the starting frame. Its selected coordinate is $\langle q_1q_2q_3a_4,H\rangle$. Integrate the first three using $\mathbb E[q\langle q,a\rangle]=a/4$. The remaining average of $H$ under conjugation is $W$ times the scalar unit. Thus the product moment is $4^{-3}\sigma W$ before applying the four factors $1/2$ from the sign rule. This proves (4), with the orientation signs intact.

For any first three indices exactly one of the four choices of the last makes $|\sigma|=1$. Otherwise the component is independent of $O$. On the informative components keep $S_p=\sigma\prod_i s_i$. It has mean $\alpha W$ given $O$, and all eight sign strings at fixed parity are equiprobable. The remaining sign randomness is irrelevant even jointly with any other observations conditionally independent of this component given $O$.

### Counting the components

The expected number of informative four-trial components for $j\ge4$ is exactly
$$
       n_j=\frac{6r^4}{4}\,
             \frac{j(j-1)(j-2)(j-3)}{(4r^4)^4}
              \left(1-\frac{28}{4r^4}\right)^{j-4}
            =\frac{3}{512}z^4(1+O(z/r+1/j)).                      \tag{5}
$$
There are 28 links incident on the vertices of a square, since the four internal edges are each counted twice among 32 incidences. The four positions are assigned to four specified links. All other trials must miss those 28 links.

The expected number of trials in components having at least five trials is $O(z^5/r)$. In fact any such trial belongs to a connected set of five distinct trial indices, using adjacency of their links including equality. Start with that trial and extend one at a time. For a given ordered list the probability of the four extensions is $O(r^{-16})$, because only boundedly many links touch the preceding links. Sum over at most $j^5$ lists. This estimates the cost of **all the signs** in these components even on rare designs.

## 3. Predicting the plaquette from its exterior

Here are the precise field inputs used below. With $X=b(1-W)$, $R=\lfloor b^{3/8}\rfloor$, use the [conditional plaquette estimate (1)](WILSON_WIDE_CONDITIONAL_PRICE.md#1-result) with the [larger patch assumptions](WILSON_CHART_ROWS.md#1-setting-and-scales) at this radius, and the [moment calculation](WILSON_WIDE_CONDITIONAL_PRICE.md#2-proof-on-the-larger-patch). In particular take
$$
 \begin{aligned}
     \|\mathbb E[X\mid\mathcal E]-\mathbb E X\|_2
                           &\le C_2 b^{-3/2},\\
     \mathbb E X&=3/4+O(b^{-1}),&
     \mathbb E X^2&=15/16+O(b^{-1/2}),&
     \mathbb E |X|^3&\le C_2 .
 \end{aligned}                                                      \tag{6}
$$
Here $\mathcal E$ may be the links at distance at least $C_3 R$ from the face. The deterministic second coefficient cancels in the first inequality. These are mathematical inputs for review. Equation (3) needs only the first one. None asserts a mass gap or a correlation length in physical units.

Let $\mu=\mathbb E W$ and $F(x)=\frac12[(1+x)\log(1+x)+(1-x)\log(1-x)]$. For an informative square the orbit information is
$$
 i_b=\mathbb E F(\alpha W)-F(\alpha\mu)
    =\frac{3\alpha^2}{16(1-\alpha^2)b^2}+O(b^{-5/2}).              \tag{7}
$$
Indeed $F''(x)=1/(1-x^2)$, the third derivative is bounded on $[-\alpha,\alpha]$ and $\operatorname{Var} X=3/8+O(b^{-1/2})$. The expansion uses the third moment only for the Taylor remainder. For any record $A$ produced by independent channels on such distant plaquettes, conditional on the selected positions, the mean of $S_p$ given $A$ is $\alpha\mathbb E[W\mid A]$. Nested conditioning using the exterior links gives
$$
       I(S_p;A)\le
          \frac{\alpha^2}{2(1-\alpha^2)}
                    \|\mathbb E[W\mid A]-\mu\|_2^2=O(b^{-5}).       \tag{8}
$$
The quadratic inequality is Taylor's bound at $\alpha\mu$ after the linear term integrates to zero. Conditional on the orbit, the independent parity channels in (4) can equivalently be applied directly to the half-traces, which are measurable in the exterior. This justifies using (6) even if the auxiliary frame choices of the different records differ.

## 4. Joint information and independent repetition

Treat either one or two lists. Condition only on their independently chosen designs of indices, which are independent of the orbit. Discard the larger components from §2 and all informative squares within $C_3R+10$ of another informative square, whether on the same list or across lists. The expected number of these latter discarded squares is
$$
                        O\left(z^8(1+R)^4/r^4\right).
$$
Indeed there are $O(r^4(1+R)^4)$ ordered face pairs including coincidences. On one list two distinct isolated squares have disjoint trials and links. Across independent lists the four trials on each side are distinct even for coincident faces. Thus the probability for one of these pairs is at most $(j/(4r^4))^8$ by assigning the eight trials. Each discarded sign costs at most $\log2$ in a chain rule, so the total expected information cost of both removals is
$$
                  O(z^5/r+z^8(1+R)^4/r^4).
$$
In our regime this is smaller than any fixed inverse power of $b$. All uninformative forest and square components are independent of the rest at fixed design, by the product law given $O$ and their constant conditional distributions.

For one list, let $n$ informative parities remain. In any fixed order their information about $O$ is exactly
$$
        n i_b-\sum_p I(S_p;\text{preceding parities}\mid
                                      \text{fixed design}).
$$
This follows by subtracting the entropy conditional on $O$, which is additive. By (8) the subtraction is at most $C n b^{-5}$. Use (5) and (7) to obtain (1).

For two lists, the joint design has independent factors, and either list on its own is independent of the other design. Thus their mutual information is the average sign mutual information conditional on both designs. After the discards, reveal the first list in order. Each term of its information about the second is at most the unconditional information of that sign at the fixed design about both its own predecessors and the other list together, by the chain rule. Apply (8) to this union, then average and restore the discarded signs at the above cost. This proves (3).

Finally let $g(L_j)=\mathbb E[f\mid L_j]$ and $h(O)=\mathbb E[g\mid O]$. Conditional independence of the two records gives
$$
    \operatorname{Var}h=\operatorname{Cov}(g(L_j),g(L'_j))
         \le 2\,{\rm TV}(\mathcal L(L_j,L'_j),\mathcal L(L_j)^{\otimes2})
         \le \sqrt{2 I(L_j;L'_j)} .
$$
Here the last inequality is Pinsker's bound. Now $\operatorname{Var}g=\operatorname{Cov}(f,h)$, so Cauchy–Schwarz proves (2). Replacing the two independent gauges by the same gauge could retain extra information, which this proof never subtracts.

## 5. Removing a longer initial interval in the bare test

Let $z=o(b^{5/4})$ in the preceding range. Then for all the invariant tests of [the variance proof](WILSON_NOISY_BANDS.md#2-an-exact-variance-calculation-for-one-trial),
$$
       v_j\ge\operatorname{Var}f-e_b,\qquad e_b=C_1 z b^{-5/4}=o(1).
$$
Thus the **bare** test [equation (8)](WILSON_NOISY_BANDS.md#5-two-routes-back-to-the-physical-test) can start its sum at this $j$ instead of $j_0$. Use the product $\gamma$ with initial factor one, multiplying $\operatorname{Var}f-e_b$. The proof of (4) there gives $\gamma(\operatorname{Var}f-e_b)\le\max(v_M,\theta)$. In the variance inequality for the band heat bath the resulting additive allowance is increased by $e_b$ alone, since the same factor $\gamma$ is on both terms on the left. For instance one may omit the first $\lfloor r^3 b^{6/5}\rfloor$ trials at cost $O(b^{-1/20})$ on these meshes. At any fixed physical $P$ this extra error vanishes in refinement. This conclusion uses (6) on the same bare family.

The information in (1) includes local fluctuations even if unrelated to the opposite cuts. Equation (2) is what justifies skipping these measurements in the variance comparison. A range of trial counts of order $b r^4$ still remains in the bare argument. The small-component counting estimate no longer applies there.
