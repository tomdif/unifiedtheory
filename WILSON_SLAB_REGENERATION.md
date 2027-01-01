# Recovering the slab experiment from one step of noisy signs

30 December 2026 (New York) · Proof for review · [One-step construction](WILSON_ONE_STEP_SIGN_RECORD.md) · [Earlier interval](WILSON_LOOP_CONCENTRATION.md) · [Shorter lists](WILSON_SPATIAL_TOKENS.md) · [Checks](scripts/check_wilson_slab_regeneration.py) · [Record](data/wilson_slab_regeneration.json) · [Lean](UnifiedTheory/Audit/WilsonSlabRegeneration.lean)

The [shorter queue algorithms](WILSON_SPATIAL_TOKENS.md#4-queue-sizes-with-stopping) also work in (1) and (7) with the corresponding mismatch probability. Their [count factorization](WILSON_SPATIAL_TOKENS.md#3-exact-separation-with-unlimited-queues) still gives $AA^*=Q$. The shortage bound holds at every raw field before conditioning on answers.

## 1. A common conditional law

Consider the same periodic Wilson integral, coefficient $b$, spatial sides $2N$ and time periods $N$ and $L=N^2$ as in [the one-step test](WILSON_ONE_STEP_SIGN_RECORD.md#1-the-shorter-experiment), with $16\mid N$. Keep the full slab fields in $[0,w]$ and $[N/2-w,N/2]$ for $3\le w\le N/16$. From each slab observe the $n$ signs and indices of that test on **one interior step**. Require at least one whole unobserved step on either side of the chosen step inside its slab. The word unobserved here concerns placement of the marked crossing. Other observations can be appended as explained below.

Write $U$ for all the slab links and $D$ for both sign records including their designs. Denote the three possibilities for $(U,D)$ by $P_\theta$ for $\theta=p,r,v$, respectively the short joint, long joint and independent copies of the long marginals. The following holds with $z(t)=\operatorname{Tr}Q^t$ for the positive spatial transfer in Perron units.

**Claim.** With $z(N/4)=O(1)$ there is one product channel $K=K_1\otimes K_2$, with each factor using only the record in its own slab, such that
$$
        \max_{\theta=p,r,v}
        {\rm TV}\big(P_\theta(dU,dD),P_\theta^D(dD)K(dU\mid D)\big)
                          \le C(\sqrt{w/N}+224N^{-15}).              \tag{1}
$$
In particular the record is preserved exactly. Each channel uses $Q,N,b$, the local geometry and observation rule. It need not know the actual time period or whether the two slabs share a field. For $w=2\lceil128\log N\rceil$ the right side tends to zero. The claim concerns the joint **distribution** after drawing new fields and retaining the data. Individual original link values need not be estimable.

A common channel that generates further observations from $(U,D)$ can then be applied without increasing the error. One may also include any additional local observations in $D$ at the outset, with independent private randomization in different slabs and a common law given the local field in all three experiments. This includes the earlier uniform prefix in the [hybrid design](WILSON_ONE_STEP_SIGN_RECORD.md#the-original-uniform-slabs). We give a direct proof in TV. Small increments of one particular affinity alone would not justify this assertion.

## 2. A product reference measure on the slabs

The proof handles $k=1,2$ slabs on a ring of length $T$, with exterior gaps $g_i$ from the right edge of slab $i$ to the left edge of slab $i+1$, cyclically. For the joint laws these gaps are $N/2-2w$ and $T-N/2$. For each individual long marginal the gap is $L-w$. Thus all gaps are at least $2s$ for $s=3N/16$. Use the spatial cut space with product Haar measure. Define
$$
          f(x)=\sqrt{Q^{2s}(x,x)},\qquad
          u_x=Q^s(x,\cdot)/f(x),\qquad Z=z(2s).
$$
The kernels are positive, the vectors $u_x$ have unit norm and $\int f^2=Z$. For any such gap we have
$$
   Q^g(x,y)=f(x)f(y)\,B_g(x,y),\qquad
   B_g(x,y)=\langle u_x,Q^{g-2s}u_y\rangle\in[0,1].                \tag{2}
$$
This uses symmetry, the semigroup identity and $\|Q\|=1$. It includes $g=2s$.

Let $d\omega_i$ be the ordinary unnormalized slab integral in Perron units, including the two endpoint cut measures, with half the spatial action at each endpoint. Its endpoint density is $Q^w(x,y)$. Include the local observation channel in this integral. Put
$$
    d\beta_i=f(x)f(y)d\omega_i,\qquad
    d\beta=\prod_{i=1}^k d\beta_i,\qquad
    \beta_i(1)=\langle f,Q^w f\rangle\le Z .
$$
The true joint law on the ring relative to this finite product measure is
$$
       \frac{F}{z(T)},\qquad
       F=\prod_{i=1}^k B_{g_i}(y_i,x_{i+1}).                       \tag{3}
$$
The promised $K_i$ is exactly the conditional field law of $\beta_i$ given the local observations, normalizing $\beta_i$ first. It exists by ordinary conditioning on the finite regulator. For signs its density is the slab integral multiplied by $f(x)f(y)$ and the sign likelihood, normalized at the given observations. The conditional law given all observations therefore factors across slabs. This definition requires no effective algorithm for high dimensional sampling.

## 3. A mark almost determines the vectors at both ends

In slab $i$ take the ideal Poisson array $\xi_i$ from [the noisy crossing (6)](WILSON_ONE_STEP_SIGN_RECORD.md#3-from-the-answers-to-an-exact-observation-of-a-crossing). Temporarily use unlimited queues, with all marks sampled given the actual links. A step starting $l$ ticks after the left endpoint has $r=w-1-l$ remaining ticks after its right endpoint. Suppress $i$ for the following single slab calculation. By the [two exterior projections (7)](WILSON_ONE_STEP_SIGN_RECORD.md#the-gauge-projection-on-the-two-sides) and $l,r\ge1$, the endpoint and mark law under $\beta_i$, forgetting the sign observations, is
$$
      f(x)C_l(x,\xi)\ C_r(y,\xi)f(y)\,dx\,dy\,d\nu(\xi),
           \qquad C_j=Q^j A,\qquad C_j C_j^*=Q^{2j+1}.            \tag{4}
$$
Here $AA^*=Q$ and $\nu$ is the product Poisson measure of the construction. The unmarked steps on each side provide the full projections even with endpoints fixed. No assertion of conditional factorization of the individual links inside the marked step is needed.

For either side write
$$
      h_j(\xi)=\int f(x)C_j(x,\xi)\,dx,\qquad
      a_j(\xi)=h_j(\xi)^{-1}\int f(x)C_j(x,\xi)u_x\,dx.
$$
Use zero on a null column. The vectors $a_j$ have norm at most one and nonnegative entries as functions on cut space. The mass of $\xi$ in (4) is $h_l h_r\,d\nu$. Conditional on $\xi$ the two endpoints are independent and $a_j$ is the conditional mean of the unit vector at that end. Now
$$
  \begin{aligned}
     \int h_j^2\,d\nu &=\langle f,Q^{2j+1} f\rangle\le Z,\\
     \int h_j^2\|a_j\|^2\,d\nu
          &=\|C_j^* Q^s\|_{\rm HS}^2=z(2s+2j+1).
  \end{aligned}                                                     \tag{5}
$$
For the second equality use $f(x)u_x=Q^s(x,\cdot)$ and take the trace using (4). Thus the conditional variance $1-\|a_j\|^2$ integrated with weight $h_j^2$ is at most
$$
                    \delta_j=Z-z(2s+2j+1).
$$
For the actual weight $h_lh_r$, Jensen conditional on $\xi$ and Cauchy–Schwarz with the **other** factor give
$$
  \int\|u_x-a_l(\xi)\|\,d\beta_i
     \le\int h_r h_l\sqrt{1-\|a_l\|^2}\,d\nu
     \le\sqrt{Z\delta_l}.                                         \tag{6}
$$
The right endpoint has the same bound with $r$. In (6) the measure includes the conditional draw of the mark. The estimates allow unequal distances to the marked step.

## 4. Returning to the actual observations

Replace each endpoint vector in (3) by the corresponding $a_j(\xi_i)$ and call the result $H$. It lies in $[0,1]$. Telescoping the products and using the contraction in (2) gives the sum of the endpoint norm errors as a bound for $|F-H|$. Hence
$$
    \int|F-H|\,d\beta
       \le Z^{k-1/2}\sum_{i=1}^k(\sqrt{\delta_{l_i}}+\sqrt{\delta_{r_i}}).
$$
For finite lists compute the marks using the [queue algorithm (9)](WILSON_ONE_STEP_SIGN_RECORD.md#4-obtaining-the-counts-from-finitely-many-uniform-observations), using only $D$ and additional independent coins. Extend the answer queues in the coupling only. The resulting function $\widehat H$ lies in $[0,1]$. Its expected absolute difference from $H$, integrated against $\beta$, is at most $k\epsilon Z^k$, where $\epsilon=224N^{-15}$. Indeed after averaging the local designs and private coins the mismatch probability is at most $k\epsilon$ at every field. This bound is used before conditioning on any answers. Extra local data, if any, integrate out at this step.

The law obtained by keeping $D$ and applying $K$ has density $\mathbb E_\beta[F\mid D]/z(T)$ relative to $\beta$. Take conditional expectations using the normalized product measure. For each fixed value of the extra independent coins the inequality
$$
   \int |F-\mathbb E_\beta[F\mid D]|\,d\beta
                     \le 2\int |F-\widehat H(D)|\,d\beta
$$
follows by adding and subtracting $\widehat H$ and applying conditional Jensen. Average the coins. The conditional draw of the ideal mark in the coupling need not be independent of the field given $D$. Only the finite algorithm has to be implementable from $D$. Dividing by $2z(T)$ proves the finite TV bound
$$
  \boxed{\displaystyle
    \frac{Z^{k-1/2}\sum_{i=1}^k(\sqrt{\delta_{l_i}}+\sqrt{\delta_{r_i}})
                     +k\epsilon Z^k}{z(T)} .}                    \tag{7}
$$
Although the comparison function $\widehat H$ uses the gaps, the channel $K$ of §2 is identical for every choice of gaps.

Finally $z$ is decreasing and convex by its spectral sum. Since $2s-N/4=N/8$, comparison of consecutive secants yields
$$
          0\le\delta_j\le\frac{8(2j+1)}{N}\big(z(N/4)-Z\big).
$$
Use $Z\le z(N/4)$ and $z(T)\ge1$. Apply (7) with $k=2$ to the short and long joint laws, and add the two $k=1$ errors for the product of long marginals. This proves (1).

One consequence is that any test taking values in $[0,1]$ on full slabs can be matched, with the error in (1), simultaneously for all three laws by a randomized test on the retained signs. For an event on one slab the randomization can be local. The estimate gives no small upper bound for distinguishing the three laws **using those signs**. This is the remaining problem in [the middle interval](WILSON_LOOP_CONCENTRATION.md#consequence-for-the-remaining-estimate).

## 5. Verification

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_slab_regeneration.py | diff -u data/wilson_slab_regeneration.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_slab_regeneration.py --lean
```

The matrix examples use one or two slabs, unequal gaps, rectangular positive factors and an additional noisy endpoint bit. The script checks the two weighted moment identities, normalization, preservation of each observation mass and the TV estimates by enumeration. There are 288 models with 112,896 joint entries and 7,488 observation masses. The Lean replay checks twelve finite deductions here and the earlier twelve files. No finite example or formal scalar check verifies the trace hypothesis for the Wilson sequence.
