# Almost unchanged readings against arbitrary local observations

27 December 2026 (New York) · Conditional proof for review · [Local sampler](WILSON_LOCAL_POSTERIOR_CIRCUIT.md) · [Gradient transport](WILSON_WINDOW_GRADIENT.md) · [Earlier local differences](WILSON_SMALL_BOX_TAIL.md)

## 1. A quantitative estimate with the entire exterior retained

Let $|H|\le1$ be any real reading of the full fine field. Write $H_j=\mathbb E[H\mid U_j]$ and
$$
       e_a(H)=\sup_y\|H-\mathbb E[H\mid\mathcal O(y,a)]\|_1 ,
$$
where $\mathcal O(y,a)$ keeps the fine links whose starting points lie outside the physical cube of radius $a$ centered at $y$. Fix $a>0$. Allow a real $|F|\le1$ reading the finer levels and tags above $j$ on an **arbitrary fixed** cube of radius $R$, as well as all of $Y=U_j$. Use the assumptions of [the random map](WILSON_LOCAL_POSTERIOR_CIRCUIT.md) and [the hidden separator](WILSON_SMALL_BOX_TAIL.md#2-a-posterior-bound-with-the-whole-exterior). For $j$ sufficiently high depending on $a$, $j<N$ and $P$ sufficiently large compared to $R+a+1$, one has
$$
 \boxed{\displaystyle
    |\mathbb E[(H-H_j)F]|
       \le C_a(1+R)^4 e_a(H)
           + C_a (1+R)^8\exp(-c_a D_j/b_j^{80}).}                 \tag{1}
$$
In particular this applies to a fine reading on a cube much larger than an individual omission. The estimate does not use a gradient comparison across levels.

Enlarge the target cube by $4a+1$ on each side. Keep $Y$ and a hidden separator $S$ about that enlarged boundary, including the links and step tags at **all** higher levels within twice the factor range as in the cited argument. This shell has thickness less than $a/10$ at high $j$. Conditional on $S,Y$ the two sides are independent. Generate the inner records and $S$ by the circuit of radius $\delta=a/20$. Complete the exterior by its **true** conditional law given $S,Y$ with a new independent uniform. This last step may have arbitrary range. The simulated joint law, including the entire fine field used by $H$, is within
$$
           \eta=C_a(1+R)^4\exp(-c_a D_j/b_j^{80})
$$
in TV of the true one by contraction under completion. On exceptional simulated pins use an arbitrary measurable version of the completion.

Group the independent circuit uniforms assigned to points within $\delta$ of the target by a partition into physical cubes of side at most $a/2$. There are at most $C_a(1+R)^4$ groups. None of these uniforms enters $S$. Changing one group changes fine links only within an $a$-cube around that group's center. This follows directly from the deterministic read bound, and exterior completion uses the same extra uniform.

Replace these groups one at a time by fresh independent groups, keeping the original ones for the evaluation of $F$. At each endpoint the simulated law of the field used to evaluate $H$ is unchanged. The expected absolute change of $H$ in one replacement is at most $2 e_a(H)+4\eta$. To see this insert the true exterior predictor of $H$ for that $a$-cube in both readings. Its values agree pointwise, and each predictor error is in $[0,2]$ with true mean at most $e_a(H)$. After the replacements the new $H$ and the original $F$ are conditionally independent given $Y$. Changing the initial joint expectation and the final product of conditional means back to the true law costs at most $6\eta$ in total, since the $Y$ marginal is exact. Summing gives (1).

## 2. Exact local correlations at a fixed coarse level

Now suppose $\overline{\lim}\,e_a(H)=0$ and impose the additional hypotheses of [the downward gradient argument](WILSON_WINDOW_GRADIENT.md#4-iteration-starting-at-a-fixed-level) used in [the fixed-box proof](WILSON_SMALL_BOX_TAIL.md#3-a-gradient-at-every-fixed-level). For every sufficiently high **fixed** $h$, every fixed $R$, and arbitrary real $|F|\le1$ reading fine links in the radius-$R$ cube,
$$
                \boxed{\displaystyle
                 \overline{\lim}\,|\mathbb E[(H-H_h)F]|=0 .}      \tag{2}
$$
There is no restriction $R<a$ and no limit $h\to\infty$ in (2). The same conclusion holds if $F$ also reads $U_h$. All upper limits are ordered, mesh then volume, and the readings may vary along the family.

Fix $j>h$. By the gradient argument $\max_e\mathbb E|\nabla_e H_j|$ tends to zero in the ordered limits. At any fixed larger radius $M$ replace $H_j$ by its predictor from the $U_j$ exterior of that cube. The $L^1$ cost tends to zero by the finite-list Haar comparison of [the fixed-box proof](WILSON_SMALL_BOX_TAIL.md#4-removing-the-remaining-signal). Here the number of $j$-links is fixed when taking these limits, and a constant exponential in that number is harmless.

Conditional on $U_h$, the fine reading inside radius $R$ and the entire $U_j$ exterior beyond $M$ are independent up to averaged TV error tending to zero as $M\to\infty$. Indeed take a separator near radius $(M+R)/2$ retaining $U_h$. Generate it and the inner reading by the same circuit from $U_h$ with physical read radius $(M-R)/10$. Their independent uniforms are disjoint. Complete the exterior from the separator and $U_h$ as before. The explicit estimate in [§4 of the circuit argument](WILSON_LOCAL_POSTERIOR_CIRCUIT.md#4-macroscopic-domains) bounds the TV error for generating the two lists by $C_{R,h}(1+M)^4 e^{-c_h(M-R)}$. Returning to the true marginal kernels costs at most twice this extra error. The statement includes arbitrary $U_h$ arguments of $F$.

Since $\mathbb E[H_j\mid U_h]=H_h$ by the sampled Markov chain, the two replacements and $M\to\infty$ give
$$
             \overline{\lim}\,|\mathbb E[(H_j-H_h)F]|=0
                       \qquad\text{for each fixed }j>h .
$$
Apply (1) at $j$. If $F$ also reads $U_h$, first integrate this dependence using the kernel given $U_j$, which is independent of the finer variables given $U_j$. Now send $j\to\infty$ in the upper bound to obtain (2). In particular the comparison is uniform in the choice of any bounded functions of the indicated records.

## 3. Local readings that can omit small cubes can omit every fixed cube

Suppose in addition that $H$ can be approximated in ordered upper $L^1$ limit by bounded fine readings on increasing fixed cubes about the origin. More precisely for each $\delta>0$ there is a fixed $R$ and readings $|F|\le1$ there with $\overline{\lim}\,\mathbb E|H-F|\le\delta$. There is no rate requirement relating $R$ to $\delta$. Then
$$
    \boxed{\displaystyle
         \overline{\lim}\,\mathbb E|H-H_h|^2=0,\qquad
         \overline{\lim}\,e_b(H)=0\quad\text{for every fixed }b>0.} \tag{3}
$$
In fact $\|H-H_h\|_2^2=\mathbb E[(H-H_h)H]$ is at most $2\delta$ in the limit by (2), and $\delta$ is arbitrary. The same Haar comparison replaces $H_h$ by its coarse exterior predictor outside a cube of any fixed larger radius centered anywhere, uniformly in that center. The forward kernels generating $U_h$ from the fine field use independent local randomness and deterministic physical radius at most $C_h<\infty$, by summing their polylogarithmic supports over the finer grid spacings. Thus the mean of this predictor given the fine field is a function of the fine exterior of the prescribed $b$-cube if the enlarged radius exceeds $b+C_h+1$. Jensen's inequality and then the factor-two comparison to the conditional mean of $H$ prove the second assertion.

The last statement is conditional on **global** small-cube omissibility, even when $H$ has bounded support. It gives neither a rate on a family of positive eigenvalues nor a uniform comparison with updates in a finite pinned region. It does not imply that a phase label must be constant.
