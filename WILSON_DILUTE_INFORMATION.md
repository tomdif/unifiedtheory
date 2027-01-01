# Information in a positive density of random probes of a Wilson cube

30 December 2026 (New York) · Finite proof for review · [Exact square channel](WILSON_FIRST_BINARY_LOOPS.md#2-integrating-out-the-vertex-frames) · [One-face moment bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) · [Observations](WILSON_BINARY_POSTERIOR.md) · [Continuum test](WILSON_NOISY_BANDS.md)

## 1. A two-sided bound on the ordinary integral

On the ordinary periodic isotropic $SU(2)$ Wilson four-cube of integer side $r\ge6$ let $O$ denote the gauge orbit and $L_j$ the [random indices and signs](WILSON_BINARY_POSTERIOR.md#1-a-bound-at-every-bare-coefficient). There are absolute $0<c<C<\infty$ such that for every $0\le b\le r$ and integer $4\le j\le r^4/64$,
$$
       \boxed{\displaystyle
           c\,\frac{r^4}{(1+b)^2}\left(\frac j{r^4}\right)^4
            \le I(O;L_j)
            \le C\,\frac{r^4}{(1+b)^2}\left(\frac j{r^4}\right)^4 .} \tag{1}
$$
In particular this covers an extensive number of trials. The restriction on $b$ is only used to absorb a winding error in the upper bound. The lower bound holds for all $b\ge0$. The calculation uses the Wilson integral at a single cutoff, with no field limits, pressure estimates, sampled history or growing-patch expansion. The numerical constants implicit in (1) need not be useful at a particular small cube.

The proof also shows that the explicit leading coefficient in [the sparse formula](WILSON_FIRST_BINARY_LOOPS.md#1-a-weak-coupling-result-before-most-links-have-been-seen) holds throughout $j\to\infty$, $j=o(r^4)$ at weak coupling under the additional local prediction assumptions in §5. These are information estimates for the gauge orbit. Converting them into a bound on the *best predicted bounded function* at positive probe density is a separate problem.

## 2. Why a short connected component costs two inverse powers

Write $N=r^4$, $x=j/N$. Condition on all coordinate indices, called the design. They are independent of $O$. Connect trial positions whose selected positive links share a vertex, including equality. At fixed design the sign experiments on separate components are independent conditional on $O$, by the independent gauges at vertices. Thus the information about $O$ is at most the sum of the component informations, by subadditivity of sign entropy. Tree components contribute zero even with repetitions.

For a component of $k<r$ trials choose a spanning tree on its vertices by a design-only rule. Rotate its field to identity on the tree. On any remaining distinct edge the chord to identity is that of the holonomy on a fundamental cycle, since the tree transports cancel up to conjugation. The cycle has length at most $k$ and has zero winding. Its chord is at most the sum of at most $k^2$ individual plaquette chords, with possible repetitions. In a lift sort the signed unit steps by coordinate axis and cancel the one-axis excursions. Each interchange uses a square, changing the product by at most the chord of that square, by unitary invariance of the norm. This argument also handles a loop crossing a chosen coordinate seam.

Let $v_i$ be the resulting link for trial $i$, repeating links when appropriate. Define $A=\sum_{i=1}^k |v_i-1|$. Then
$$
                         \mathbb E A^4\le C k^{12}/(1+b)^2 .        \tag{2}
$$
Indeed each face chord has fourth moment at most $C/(1+b)^2$. For $b\ge1$ use $|1-U_p|^2=2(1-\operatorname{Re}U_p)$ and the [one-face Laplace inequality](WILSON_FACE_LAPLACE_ORDER.md#1-bound). At smaller $b$ use boundedness. Sum the $L^4$ norms along the deterministic fillings. No independence of the plaquettes is needed.

Let $P_v$ be the sign law given this orbit, obtained by integrating the independent vertex gauges, and $P_1$ the corresponding law with all the $v_i$ set to identity. For every fixed tuple of signs the unintegrated likelihood ratio is a product of $1+t_i$, one per trial. In fact if the coordinate functional after the two endpoint rotations is $l_i$, a real linear functional of norm one, then
$$
                   t_i=\frac{s_i l_i(v_i-1)}{2+s_i l_i(1)} .
$$
In particular $|t_i|\le |v_i-1|$ and the absolute log likelihood ratio is at most $A$ by the mean value theorem on $[1,3]$. The integrated ratio is the average of this product under the probability on gauges weighted by the **flat** likelihood for the fixed signs.

That probability is invariant under common right multiplication of the vertex rotations. Averaging such a multiplication replaces $v_i-1$ in the linear term by its real part $\operatorname{Re}v_i-1=-|v_i-1|^2/2$, since common conjugation averages out the imaginary part. Thus the integrated linear sum has magnitude at most $A^2/2$. For $A\le1$ the remaining product terms cost at most $e^A-1-A\le A^2$. Consequently the integrated ratio differs from one by at most $2A^2$ everywhere on the sign space. The elementary bound $D(P\Vert Q)\le \int(dP/dQ-1)^2\,dQ$ gives $D(P_v\Vert P_1)\le4 A^4$. For $A>1$ the log likelihood estimate gives $D(P_v\Vert P_1)\le A\le A^4$.

Finally $\mathbb E D(P_v\Vert P_1)$ equals the component information plus the divergence of the mixture from $P_1$. By (2) the information is therefore bounded by $C k^{12}/(1+b)^2$. The square in this estimate comes from integrating the frame before taking relative entropy. A bound comparing likelihoods at fixed frames would lose one power of $1+b$.

## 3. Counting all the components

On a prescribed set of $k\ge2$ trial positions, connectedness requires a spanning tree on the positions. For each tree expose the selected links beginning at its root. An extending link touches its parent with probability at most $16/(4N)=4/N$, so the expected number of components of size $k$ is at most
$$
              \binom jk k^{k-2}(4/N)^{k-1}
                    \le\frac{N}{4k^2}(4 e x)^k .                  \tag{3}
$$
Here $k^{k-2}$ counts labeled trees, for example by successively recording the neighbor of the least labeled leaf and removing that leaf down to the final two vertices. These $k-2$ labels recover the tree by reversing the algorithm, since the least absent remaining label is the leaf to be removed.

For $4\le k<r$, sum (3) with the cost in §2. Since $4 e x\le e/16<1/4$, the answer is at most $C N x^4/(1+b)^2$. For $k\ge r$ use $k\log 2$ nats, costing at most $C N x^4 4^{-(r-4)}$ in all. This is absorbed for $b\le r$. For later use, the total contribution of $k\ge5$ is at most $C N x^5/(1+b)^2$ by the same sums starting at five. This proves the upper bound in (1).

## 4. A uniform lower bound from the conditional law of one link

Select a deterministic packing of at least $c_0 N$ faces with disjoint link sets, for example one orientation based every third site in every direction. Keep just the informative isolated squares of this packing and their parity signs as in [the exact calculation (4)](WILSON_FIRST_BINARY_LOOPS.md#2-integrating-out-the-vertex-frames). By the count (5) there the expected number is at least $c_1 N x^4$. Indeed $(j)_4\ge(3/32)j^4$ for $j\ge4$ and $(1-7/N)^{j-4}\ge1-7/64$. The design-only choice does not condition the Wilson field.

Order the retained signs. For the current plaquette let $W$ be its real part, $S$ its parity, and $A$ the preceding parities. At the fixed design,
$$
 \begin{aligned}
 I(O;S\mid A)
   &=\mathbb E\left[F(\alpha W)
             -F\big(\alpha\mathbb E[W\mid A]\big)\right]\\
   &\ge \tfrac12\alpha^2\,\mathbb E\operatorname{Var}(W\mid A)
    \ \ge\ \tfrac12\alpha^2\,
                   \mathbb E\operatorname{Var}(W\mid Y_{e^c}).
 \end{aligned}                                                      \tag{4}
$$
Here $\alpha=1/1024$ and $F''(x)=1/(1-x^2)\ge1$ for the negative binary entropy up to a constant. In the last inequality take any one link $e$ of the face. The preceding parities can be generated from the other links and independent randomness, because they use disjoint faces. Use the chain rule and the conditional independence of the channels given the orbit.

Given the other links, the remaining unit quaternion has density proportional to $e^{t v\cdot q}$ with $v$ a unit vector and $0\le t\le6b$ from the six staples. Also $W$ is the scalar product of $q$ with a unit vector. Every unit projection under this tilt has variance at least $c_2/(1+t)^2$. To see it, put $u=1-v\cdot q$. Its density is proportional to $e^{-tu}\sqrt{u(2-u)}$ on $[0,2]$, whose integral is at most $C(1+t)^{-3/2}$ by elementary integration for $t\le1$ and comparison with the gamma integral above one. Each of the intervals $[1/4,1/2]/(1+t)$ and $[3/4,1]/(1+t)$ has probability bounded below by an absolute constant by integrating on the interval itself. Comparing two independent draws gives $\operatorname{Var}(u)\ge c_3/(1+t)^2$. Each transverse variance is $\mathbb E[u(2-u)]/3\ge c_4/(1+t)$ and cross terms vanish by rotations. This proves the projection claim.

Thus each summand in (4) is bounded below by $c_5/(1+b)^2$, independently of the earlier signs after averaging. Sum and average over the design. Data processing for the discarded signs gives the lower bound in (1).

## 5. Leading coefficient at every vanishing probe density

Assume now the even-period weak-coupling hypotheses of [the conditional price proof](WILSON_WIDE_CONDITIONAL_PRICE.md#1-result) at all the needed radii up to $b^{3/8}$ and the ordinary moments in [the square calculation](WILSON_FIRST_BINARY_LOOPS.md#3-predicting-the-plaquette-from-its-exterior). Let $b\to\infty$, $b\le r$, $j\to\infty$ and $x=j/N\to0$. Then
$$
 \boxed{\displaystyle
  I(O;L_j)=\frac{9}{8192(2^{20}-1)}
              \frac{N x^4}{b^2}
           \left[1+O\big(b^{-1/2}+x+1/j\big)\right].}              \tag{5}
$$
To prove the lower bound retain informative isolated squares over **all** positions. Remove every one closer than a fixed large multiple of $R=\lfloor\min(b^{3/8},x^{-1/4})\rfloor$ to another such square. The expected loss in count is at most $C N(1+R)^4 x^8$, by assigning eight distinct trials to the two disjoint components. Its ratio to $N x^4$ is $O(x^3)$. On the remaining list the conditional price estimate gives $\|\mathbb E[W\mid\mathrm{exterior}]-\mathbb E W\|_2\le C b^{-1} R^{-4}$, by subtracting the same deterministic mean coefficient. Thus the loss of information due to earlier parity signs for each square is $O(b^{-2}R^{-8})$ by the argument of (8) in the square calculation. Here $R^{-8}=O(b^{-3}+x^2)$.

Use the isolated-square count and single-square information there to obtain the lower bound. For the upper use all isolated squares at their single-square cost and §3 for the larger components. This proves (5) even when the mean number of observed squares tends to zero. It is important here that the removed components were bounded by their information. Charging the full sign entropy would lose powers of the coupling.

For $j=o(r^3\sqrt b)$ the upper bound in (1) alone implies $\operatorname{Var}(\mathbb E[f(O)\mid L_j])=o(1)$ uniformly on $|f|\le1$. Indeed use the squared conditional mean difference from the original mean, bounded by four times squared TV and then by twice the relative entropy, and average. This part does not need the local patch expansion. The [independent repetition bound](WILSON_FIRST_BINARY_LOOPS.md#4-joint-information-and-independent-repetition) extends the variance conclusion past the scale where this information ceases to be small. Neither argument controls how the information at positive density is distributed among the long-range modes.
