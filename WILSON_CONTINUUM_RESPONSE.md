# Reading the three-cylinder response from a single measurement cube

1 January 2027 · Analytic proof · [Latest continuum report](wilson_swarm/results/continuum-20270101T134447294313Z.md) · [Cylinder criterion](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume)

**Result.** Independent recovery of two opposite cuts from two thin records, retaining the records in the joint comparison, determines the **whole thermal list** to a controlled accuracy. Only an information upper bound at quarter period is needed in the other direction. There is no assumption on an earlier thermal trace or on a ratio of differently tuned histories. Under the forward estimates of the cited report this gives an equivalent finite-table test for the three-cylinder exponential rate on the actual measurement cube. The report's local probability estimates remain analytic inputs for review. The bound on the finite table needed to prove a mass gap is open.

## 1. An entropy identity on an ordinary ring

Work at one finite cutoff. Take $L=PD=2h$ ticks with $4\mid L$, the original coefficient at this pair and spatial sides $L$. Let $Q$ be the symmetric Wilson transfer in Perron units, $z(t)=\operatorname{Tr}Q^t$, $Z=z(L)$. Conjugate by the strictly positive normalized Perron function to a symmetric Markov kernel $K_1$ relative to its invariant probability $\nu$ (the squared Perron function times slice Haar). Write $K_j$ for the iterated kernels. Positivity, continuity and compactness justify all log integrals at fixed cutoff. Gauge projection may create zero eigenvalues. Let $X_t$ be the slices of the ordinary ring, of density $Z^{-1}\prod_t K_1(X_t,X_{t+1})$ relative to $\nu^L$. Put
$$
 F(j)=\mathbb E\log K_j(X_0,X_j),\quad 1\le j\le L,\quad X_L=X_0,
 \qquad I_j=I(X_0;X_j)\quad(0<j<L).
$$
Then $F$ is decreasing in the weak sense and discretely convex. Indeed a forward segment with $t$ ticks, $0\le t\le L-1$, has log density equal to the sum of its step logs plus $\log K_{L-t}(X_t,X_0)-\log Z$. Its relative entropy against $\nu^{t+1}$ equals
$$
                tF(1)+F(L-t)-\log Z .
$$
Successive increments are conditional relative entropies against $\nu$. They are nonnegative, increasing by stationarity and the chain rule for mutual information. This proves convexity. For monotonicity, the conditional law of $X_1$ given $X_0$ has density $K_{L-1}(X_1,X_0)/K_L(X_0,X_0)$ relative to the stationary one-step transition from $X_0$. Its averaged relative entropy is $F(L-1)-F(L)\ge0$, which suffices by convexity.

The marginal density is $K_L(x,x)/Z$. Direct substitution gives
$$
 I_j=F(j)+F(L-j)-2F(L)+\log Z.
$$
In particular $I_h\ge\log Z\ge0$ since $L$ is even. For any integer $0\le w\le h/2$,
$$
 \begin{aligned}
 F(h-w)-F(h)&\le(2w/h)[F(h/2)-F(h)]\\
 &\le (2w/h)\,[I_{h/2}-(I_h+\log Z)/2]
 \le (2w/h)I_{h/2}.                                                   \tag{1}
 \end{aligned}
$$
The middle step uses $F(3h/2)\ge F(L)$. This estimate retains the cancellation of all terms linear in clock length.

Take the two opposite cuts $X=X_0,Y=X_h$. At each cut keep the same number of ticks to the left and to the right, with total thickness $w$ per strip. The left and right widths may differ. Include all links in these strips. Conditional on $X,Y$, approximate them by four independent stationary Markov paths, two outward from each cut, with the usual conditional temporal connectors. On either arc between $X,Y$, the true conditional density divided by the proposal is $K_{h-w}(x',y')/K_h(X,Y)$, where $x',y'$ border the unobserved middle. This follows by integrating out that middle and using reversibility on the backward piece. The two arcs have independent conditional laws. Thus the exact relative entropy of the true joint law against the proposal **retaining $X,Y$** is
$$
                      2[F(h-w)-F(h)]\le (4w/h) I_{h/2}.             \tag{2}
$$
No short-clock trace estimate enters. The Markov paths are used only in the proof.

## 2. Singular values of the observed probability table

Let $A,B$ be any two records obtained from the respective strips by independent local randomizations. Suppose there are probability kernels $R,S$ with
$$
 \operatorname{TV}\big(\mathcal L(X,A,Y,B),\,
           \mathcal L(A,B)R(A,dX)S(B,dY)\big)\le\epsilon.              \tag{3}
$$
The order of coordinates in the second law is understood. Matching only the decoded marginal of $X,Y$ would be weaker. Write $u$ for the decreasing singular values of the **entrywise square root** of the joint density of $A,B$, as an integral kernel relative to independent reference measures. On a discrete table the entries are $\sqrt{\Pr(A=a,B=b)}$. Use zero padding. If $\lambda_i$ are the transfer eigenvalues in Perron units, set
$$
 p_i=|\lambda_i|^L/Z,\qquad v_i=\sqrt{p_i}
$$
in decreasing order. Then
$$
                \boxed{\|u-v\|_2\le
                      \sqrt{4w I_{h/2}/h}+\sqrt{2\epsilon}.}          \tag{4}
$$

To prove this compare the square-root joint density on $(X,A)$ versus $(Y,B)$ with the two product-channel proposals. For continuous records use product reference measures with densities, as for the noisy records below. The proposal of §1 followed by the record channels appends independent variables given $X$ and $Y$ separately. Thus its square-root kernel is obtained from $K_h/\sqrt Z$ by two isometries. For example $f(x)\mapsto f(x)\sqrt{p(a\mid x)}$ preserves the $L^2$ norm. Its singular values are exactly $v$. The proposal in (3) instead appends $X,Y$ independently given $A,B$ and has singular values $u$. Each proposal is close in Hilbert–Schmidt distance to the true square-root joint kernel. The squared distance is bounded by relative entropy in (2) by Jensen and by twice total variation in (3). Apply the triangle inequality and the singular-value Hoffman–Wielandt inequality, valid for Hilbert–Schmidt kernels by finite-rank approximation. This proves (4). The argument needs no monotonicity of individual singular values under a coarse observation.

If the log density of $A,B$ oscillates by at most $a$ on each product cell, the same result holds for the square-root cell probability matrix with an extra $e^{a/2}-1$ on the right. Indeed lift the cell table by the independent conditional reference distributions on each cell, which preserves singular values. The density ratio to the original lies in $[e^{-a},e^a]$, giving the stated Hilbert–Schmidt error. This step avoids asserting that a rounded observation itself has the same decoder.

## 3. Three cylinders with only the original clock measured

For a nonnegative unit sequence $u$ define
$$
 \mathcal V_P(u)=1-
       \frac{(\sum_i u_i^{2+4/P})^2}{\sum_i u_i^{2+8/P}} .
$$
Then $\mathcal V_P(v)=V(P,1)$ exactly by the three ordinary traces at $L,L+2D,L+4D$. If $\|u-v\|_2\le e$ and $b_P=1+4/P$, then
$$
  |\sqrt{\mathcal V_P(u)}-\sqrt V|
       \le e\left(1+\frac{2 b_P}{\|v^{b_P}\|_2}\right).              \tag{5}
$$
Indeed the square root is the distance of $u$ from the line through the coordinatewise power $u^{b_P}$. These powers are $b_P$-Lipschitz on $[0,1]$. Normalizing the power costs at most $2/\|v^{b_P}\|_2$ times the difference, and the norm difference of the two orthogonal line projectors is bounded by the distance of their unit directions. One may interchange $u,v$ in the denominator for an observable error bound.

Thus, at each fixed retained $P$, if (4) and rounding can be made arbitrarily accurate uniformly over sufficiently late retained meshes, and $\log Z$ is bounded there, one may approximate $\sqrt V$ to any prescribed precision by a fixed-size table. Use $\|v^{b_P}\|_2\ge Z^{-b_P/2}$. With precision $e^{-P^2}$, the exponential cylinder test for every $0<E<a$ is unchanged in either direction. Apply the estimate at an intermediate exponent $E<E'<a$ and absorb the error for sufficiently large $P$. The table sizes may depend on $P$. Their entries still depend on the fine Wilson law.

### A better denominator from the same information

The thermal entropy $H(p)=-\sum p_i\log p_i$ satisfies the finite bound
$$
 H(p)\le\log Z+8(I_{L/4}+\log 2)+8/Z,\qquad
       \|v^{b_P}\|_2\ge\exp[-2H(p)/P].                                \tag{6}
$$
The second assertion is Jensen. For the first, adapt the truncation in (14)–(15) of the continuum report, integrating its tail **before** using any comparison across scales. Change reference from $\nu$ to the actual one-cut marginal $\pi$ by dividing each kernel by the two square roots of $d\pi/d\nu$. Write $A$ for the conjugated quarter power. It has norm one, nonnegative entries, and $\int A\,d\pi^2\le1$. The true quarter-cut law $J$ has density $A(x,y)A^3(x,y)/Z$, where $A^3$ denotes composition. Put $B=\min(A,M)$ pointwise and $C=A-B$. Then $0\le CA\le A^2$ pointwise, so
$$
 \|CA\|_{\rm HS}^2\le\langle CA,A^2\rangle_{\rm HS}
           \le ZJ(A>M),\qquad \|B\|_{\rm HS}^2\le M.
$$
Project $A^2$ on the right onto the energies $-L\log|\lambda_i|>t$, omitting zero eigenvalues. The squared Hilbert–Schmidt norm divided by $Z$ is their thermal probability. Splitting $A^2=CA+BA$ and using that $A$ on this projection has norm at most $e^{-t/4}$ bounds the probability by $2J(A>M)+2M e^{-t/2}/Z$. Integrate with $M=e^{t/4}$. The mean of $-L\log|\lambda_i|$ is at most $8\mathbb E_J(\log A)_++8/Z$. Finally
$$
     \mathbb E_J(\log A)_+
        \le I_{L/4}+\log\int\max(1,A)\,d\pi^2\le I_{L/4}+\log 2
$$
by the entropy inequality. Adding $\log Z$ proves (6). This argument needs only the quarter-cut mutual information at the same cutoff and applies to a signed transfer spectrum.

## 4. Where the construction estimates enter

Use the notation of the [continuum report §§5–6](wilson_swarm/results/continuum-20270101T134447294313Z.md). The following application is conditional on the integrated local exchange comparison there, including the conditional comparison **with the full parent environment retained**. It needs neither the signed-gas tilt estimate in §7 nor simple connectedness if that forward comparison is valid in the stated generality.

* On the actual cube take the two level-$s$ strip records used for decoding the fine cuts. The forward rules have local dependence and independent underlying noises in the disjoint enlarged fine strips. The reported cone estimate gives $w/D\le C H_s^C/D_s$ after enlarging the strips by a fixed factor and rounding. The single-level comparison of the two child strips to the product of their local conditionals given the corresponding parent strips costs $C V_i e^{-cH_i^d}$ in averaged total variation. Starting at the **finest** transition replace it by this product, then replace the next transition, retaining the coarsest records. Before each replacement the parent still has its true marginal. The conditional law of the finer variables given the full parent is independent of earlier coarser grids by the history Markov property. Total variation contracts under the already replaced kernels. Thus (3) follows with the sum of those errors, bounded by $C e^{-c' H_s^d}$ at fixed $P$ and large $s$. The numerical cap (12) on events alone would not imply (3).
* The report's (12) also supplies the required information bound at $j=L/4$. To see this, let $R$ be the two-cut density relative to the product marginals. For every sufficiently large prefix $s$ it gives
  $$
       \Pr_{J_j}(\log R>t)\le e^{B_s-t}+\epsilon_s,
       \qquad B_s\le CP^3 D_s^3 H_s^C .
  $$
  Here $\epsilon_s\le C e^{-cH_s^d}$ with fixed $d\ge2$, and the last available prefix has zero error. Enlarge $B_s$ to an increasing bound $CP^3e^{C H_s}$. Integrate the tail on each interval $[2B_s,2B_{s+1}]$ and from the last $2B_s$ to infinity. The error series $\sum_s 2B_{s+1}\epsilon_s$ converges uniformly in the final depth since $H_{s+1}=O(H_s)$ and $H_s$ grows at least linearly. This bounds $I_{L/4}$ at fixed $P$. It also gives $\log Z\le I_h\le I_{h/2}$ by convexity in §1.
* For the coarse density in the discretization step, use the pointwise output-noise comparison in the report's §12. Changing the retained coarse links within cells of diameter $\delta$ changes the joint log density by at most $C H_{s+1} M_s\delta$ for $M_s$ retained links. This follows by conditioning on all finer predictors and taking the same two-sided ratio bound through integration. Choose $s$ first and the finite net second.

The size of the required prefix can be bounded under those same quantitative inputs. Starting the information sum at $H_s\asymp C(\log(2+P))^{1/d}$ gives $I_{L/4}\le P^{3+o(1)}$ and hence $H(p)\le P^{3+o(1)}$. For any fixed $\gamma>0$ take the first prefix with $H_s\ge P^{2+\gamma}$ for decoding. The stated calendar gives $H_s=O(P^{2+\gamma})$ and $D_s=\exp(\Theta(H_s))$. The two errors in (4) are now at most $\exp(-cP^{2+\gamma})$ for large $P$. One can make the rounding error as small by a sufficiently fine finite net at each $P$. In (5) the loss from (6) is at most $\exp(P^{2+o(1)})$, leaving error below $e^{-P^2}$. This uses the ordered limits to ensure $N>s$ at the chosen period.

### If the comparison retains only the decoded outputs

There is a fallback that removes the extra joint requirement in (3). Suppose independent decoders on $A,B$ give a cut law $J'$ with the correct marginals and within $\epsilon_s$ in total variation of the true opposite law $J$. Write $R=dJ/d\pi^2$. For $T>0$ use $f=\max(-T,\min(T,\log R))$ in the variational lower bound on $D(J'\Vert\pi^2)$. Since $\int e^f d\pi^2\le1+e^{-T}$, data processing gives
$$
 I(A;B)\ge I_h-\mathbb E_J(\log R-T)_+-2T\epsilon_s-e^{-T}.
$$
On the other hand (2) gives $I((X,A);(Y,B))\le I_h+4w I_{h/2}/h$. Indeed relative entropy against the independent strip channels given $X,Y$ equals the increase in mutual information plus the two nonnegative marginal channel divergences. By the same identity with the roles reversed, the entropy cost of replacing the true joint law by $\mathcal L(A,B)\mathcal L(X\mid A)\mathcal L(Y\mid B)$ is exactly $I((X,A);(Y,B))-I(A;B)$. In (4) one can therefore replace $\sqrt{2\epsilon}$ by
$$
 \sqrt{4w I_{h/2}/h+\mathbb E_J(\log R-T)_++2T\epsilon_s+e^{-T}} .
$$
Take $T=2B_s$ for the enlarged increasing caps used above, now at separation $h$. The same integrated tail starting at $s$ gives the same exponential precision on the displayed prefix. Thus the marginal-decoding statement of the report's §6 together with its caps already suffices even without a joint decoding assertion. This avoids invoking uniform continuity of mutual information on growing alphabets.

In particular, subject to those analytic estimates, the outstanding comparison can be expressed entirely on the **measured cube**, at the trajectory's own coefficient and with the upstream forward channels. One needs a near-collinearity estimate between the two vectors of singular values $u$ and $u^{1+4/P}$ at an exponential rate in $P$. The finite-record reduction preserves the scale cancellation of the cylinder test, including for a broad family of almost degenerate leading weights. A bound on the table size or on quarter-period information supplies approximation accuracy but does not enforce this near-collinearity.
