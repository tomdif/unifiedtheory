# Integrating positive references with exponentially decaying path terms

23 December 2026 · Research proof for review · [Positive reference](WILSON_SYM27_POSITIVE.md) · [Finite-range argument and notation](WILSON_SYM27_INTEGRAL.md) · [Gemini's induction problem](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE15_POLYMER_REBLOCKING_B1_AND_COVARIANT_B2.md)

## 1. Result

In the [fixed-depth integral, (1)](WILSON_SYM27_INTEGRAL.md#1-statement-and-limits-of-the-estimate) replace the Wilson input by $S_j^+$ of [the positive construction](WILSON_SYM27_POSITIVE.md). Keep the number $J$ of new steps fixed, with new penalties in $[4,A]$. For all $j$ and all small-curvature prescribed outputs $V$, the conclusions (2)–(4) and (20) of the integral calculation hold with constants depending on $J,A$ but **independent of the incoming index $j$**. With constant penalties the comparison kernel in (4) is $Q_{j+J}$. In particular
$$
 -\log I_b(V)=b\mathcal T(V)+\tfrac12\log\det H(V)
     +\tfrac D2\log(b/(2\pi))+m\log(2\pi^2)+\mathcal R_b(V),
$$
where $m$ is the number of free links, $D=3m$, $M$ the number of output sites, and
$$
         |\mathcal R_b|\le CM/b,\quad |\partial_e\mathcal R_b|\le C/b,
 \qquad |\partial_e\partial_f\mathcal R_b|\le (C/b)e^{-c d(e,f)} .
$$
The determinant uses the joint Hessian on the simultaneous tree slice and the same logarithm conventions as in that proof. This gives a uniform fixed-step calculation for a family of input actions. It does not yet show that the true incoming effective action stays in this family.

The issue in extending the proof is that even one selected term can involve arbitrarily many coordinates. A fixed determinant cost per coordinate may defeat the decay of a long path. We account for that cost below.

## 2. Short and long terms

Use (6) of [the positive construction](WILSON_SYM27_POSITIVE.md#3-rough-fine-fields-around-a-prescribed-regular-output) and the analytic coordinate changes (7)–(10) of [the integral proof](WILSON_SYM27_INTEGRAL.md#3-analytic-variations-without-differentiating-a-singular-polar-map). The cutoffs are still local since only the pin normalizations may be singular on rough inputs. Expand each nonlocal square into the two-path words of (3) of the positive construction. The real continuation of the adjoint and inner product is bilinear in the complex calculation. Assign each word to the base of its original square.

A word $a$ of length $l_a\ge1$, including both terminal faces, uses at most $C l_a$ coordinates and independent parameters, including the fixed-radius cutoff neighborhoods. Include all these sites in its support $P_a$. Its diameter is at most $C l_a$. The number of word types of a given length per base is bounded by a fixed polynomial. Indeed there are two displacements on the four-dimensional cover, finitely many orientations and a fixed finite choice of paths per displacement. Count distinct cover words before projecting to a torus. For a given site the number of translated words of a specified type whose supports meet it is at most $C l_a$. Constants here and below may depend on $J,A$.

Remove the constant and first derivative of each term at $X=0$ separately and use the notation $h_a,q_a,p_{3,a}$ for the centered cost and its quadratic and cubic parts. For some $\sigma>0$, the estimates in (8) of the integral proof hold for each word with constant $C e^{-4\sigma l_a}$ and norm $|X|_a=\|X_{P_a}\|_2$, after reducing the parameter polydisk. One has in addition
$$
       |h_a|+|q_a|\le C e^{-4\sigma l_a}|X|_a^2 .
$$
For small $|X|_a$ use Taylor's theorem, absorbing the polynomial counts of insertion positions and the small complex path growth in (2) of the positive construction. For larger $|X|_a$ use the same bounds on the original word, its parameter derivatives and the subtracted polynomials. Real $X$ causes no growth of the unshifted link products. These bounds hold before and after periodization with the word indexing retained.

Keep the full Hessian $H(\xi)$, with independent center and output parameters $\xi$, in the Gaussian covariance $C(\xi)=H(\xi)^{-1}$. The exponential norm bounds of §4 of the finite-range proof apply by the preceding estimates. Fix a sufficiently large $R$. Leave all paths of length $>R$ as separate labels, with
$$
     D_a=b(h_a-q_a)(\xi,Y/\sqrt b),\qquad f_a=e^{-D_a}-1 .
$$
Group the other terms, including all Wilson, pin and artificial terms, by the translated averaging boxes of that proof. Call these box labels, the Haar labels and the minor labels short. Use weights $w_a=1$ for short labels and $w_a=l_a$ for long ones. The supports of short labels have fixed bounds depending on $R$. The short box factors use only the short action terms, regardless of the full Gaussian Hessian.

For **any subset** of long words one has
$$
        \sum_{a\ {\rm selected,\ long}} |D_a|
                               \le \epsilon_R\sum_{i\in P}|Y_i|^2,
        \qquad \epsilon_R\longrightarrow0 ,                           \tag{1}
$$
where $P$ is the union of the selected supports. This follows by summing the exponential quadratic bounds at a site. Consequently adding only an arbitrary subset of short box exponents to the full real Gaussian action still gives a lower bound $c\|Y\|^2$ in the full space. To see it, use (6) of the positive construction with the weights of those boxes on **all** costs and then remove the corresponding weighted long differences using (1) on the full space. The variation bound on weights depends on the original squared terms, so choose the box width first. For complex parameters the stability estimates follow as before from the exponential derivative bounds.

## 3. Small determinant cost for long supports

Let $S$ be any finite selection of labels, $P$ the free coordinates in their supports and $Q\subset P$ those used by the short labels. Write $n_s,n_l$ for their counts, $n=n_s+n_l$ and $L=\sum_{\rm long}l_a$. Then $|Q|\le C_R n_s$ and $|P|\le C_R n_s+C_* L$ with $C_*$ **independent** of $R$. For the product $W_S$ of selected factors including the principal minor, and any complex symmetric marginal covariance $C'$ within a sufficiently small fixed operator norm distance of the real $C(0)_{PP}$, we claim
$$
      \int |W_S|\,|d\gamma_{C'}|
                  \le (K/\sqrt b)^n e^{-\sigma L}.                    \tag{2}
$$
For one label, the absolute value of the expectation has $K/b$ in place of $K/\sqrt b$. All constants are independent of volume and the selection.

Here are the details. For the long labels,
$$
 |f_a|\le |D_a| e^{|D_a|},\qquad
 |D_a|\le C b^{-1/2}e^{-4\sigma l_a}|Y|_a^3.
$$
Use $u^3\le C_\eta e^{\eta u^2}$ with $u=e^{-\sigma l_a/2}|Y|_a$. The product over long labels is bounded by
$$
          (K/\sqrt b)^{n_l} e^{-2\sigma L}
                                \exp(\epsilon\|Y_P\|^2),               \tag{3}
$$
where $\epsilon$ can be made as small as desired by choosing $R$ large and $\eta$ small. This uses (1) and summability of $e^{-\sigma l_a}$ over paths through a site. Thus overlapping paths never require a moment of unbounded order at a fixed coordinate.

For the real marginal $C_0=C(0)_{PP}$ all eigenvalues are between fixed positive constants. If $\|C'-C_0\|\le\eta'$ is small, comparison of determinants and inverse quadratic forms gives
$$
       |d\gamma_{C'}|\le
          \exp(C\eta' |P|+C\eta'\|Y_P\|^2)\,d\gamma_{C_0}.
$$
For example expand $\operatorname{Tr}\log(I+C_0^{-1}(C'-C_0))$ in its convergent series. In the real Gaussian, conditional on $Y_Q$, the remaining variables have uniformly bounded covariance and a mean of norm at most $C\|Y_Q\|$, by the rectangular covariance block and the uniformly bounded inverse on $Q$. Hence for small $u\ge0$
$$
 \mathbb E_0\big[e^{u\|Y_P\|^2}\mid Y_Q\big]
              \le \exp(Cu|P|+Cu\|Y_Q\|^2).                            \tag{4}
$$
This follows by bounding the shifted square by twice the centered square plus twice the squared mean, then diagonalizing. Apply (4) with $u=\epsilon+C\eta'$. Choose the small quantities so that the resulting coefficient of $|P|$ times $C_*$ is less than $\sigma/2$, and the remaining quadratic tilt on $Q$ is below the stability margin of §2.

For the short factors apply the same proof as [the integral estimate (12)–(13)](WILSON_SYM27_INTEGRAL.md#5-a-bound-stable-under-partial-gaussian-decoupling) directly on the real marginal on $Q$. Its quadratic form is the minimum of the full real form over the complement. The selected short exponents depend only on $Q$. The stability from §2 and the small tilt therefore suffice. The costs per short coordinate are absorbed in $K^{n_s}$. Combining with (3) proves (2), with spare decay. A single long label gains the extra $b^{-1/2}$ in expectation by oddness of the centered Gaussian against the cubic part. The fourth-order remainder and the square of $D_a$ are integrable by the same estimates, allowing an extra fixed moment by (4) or the Gaussian eigenvalue bound. The short singleton argument is unchanged.

For clarity, the sum over words in a finite torus is still countable. Pointwise the omitted tails of $\sum |D_a|$ tend to zero by (1). Apply the expansions first to finite selections in the presence of the full Gaussian. The absolute bounds and summability below, or direct domination by the exponent in (1) together with short stability at each fixed torus, justify passage to the limit.

## 4. Summing paths of unbounded size

Use the connected expansion in [§6 of the integral proof](WILSON_SYM27_INTEGRAL.md#6-an-exactly-factorized-expansion), with the following changes. A support includes its base, all free-coordinate sites, all parameter sites and its fixed cutoff neighborhoods. Connect two labels by a short edge if the distance between their **supports** is at most a large constant $D_0$. Distinct initial components therefore have disjoint supports, and the principal minor factors as required. For all pairs of free coordinates in distinct initial components insert the covariance variables of (14) there. Exponential decay makes the modified marginal remain within the operator norm margin of (2), first choosing $D_0$ large and then the parameter radius small. For a small $\lambda>0$ the Cauchy bound for any term is
$$
   (K/\sqrt b)^n e^{-\sigma L}
          \exp\left(-\lambda\sum_{u,v} n_{uv} d(u,v)\right) .           \tag{5}
$$
Assign each coordinate to one containing label in its initial component. Positive powers join the corresponding labels. As in that proof a coefficient factors over the resulting connected components. The connected activity $a(X)$ is the sum over all such terms on the set $X$, with incompatibility defined by a pair of supports at distance at most $D_0$. There is no extra interaction between distinct components after their connecting variables are set to zero.

Put $W(X)=\sum_{a\in X} w_a$ and let $d(X)$ be the diameter of the union of supports. For some $s>0$ we claim
$$
    \sup_z\sum_{X:\ z\in\bigcup_{a\in X}P_a}
                    |a(X)|e^{s(d(X)+W(X))}\le K'/b .                   \tag{6}
$$
Here the support notation $P_a$ includes all sites as above. The same bound holds for the absolute Cauchy majorants, using the singleton improvement. We give the counting argument.

* On a connected term use any spanning tree. The diameter is bounded by the sum of support diameters plus $D_0 n$ and the sum of the lengths of the chosen connecting coordinate edges. A support diameter is at most $C_* l_a$ on long labels and $C_R$ on short ones. Extracting the exponential in (6) therefore uses at most a quarter of the long length decay and half the covariance edge decay for small $s$, plus a fixed factor per label.
* In summing all remaining coordinate powers without a connectivity constraint the product of geometric factors is at most $\exp(\eta_{D_0}|P|)$, where $\eta_{D_0}\to0$ as $D_0\to\infty$. In fact every variable has $d(u,v)>D_0$, and the sum of $e^{-\lambda d/2}$ in each row over those distances tends uniformly to zero. Increase $D_0$ so that this takes at most another quarter of the long length decay. This estimate counts each **distinct coordinate** once, even if many labels meet it.
* Require a spanning tree on the labels. For each tree edge that is not short, designate a variable joining the two labels with at least one power. Distinct tree edges require distinct variables. In the geometric sums this costs an extra factor $e^{-\lambda d(u,v)/2}$ for each such variable. Summing the choices and dropping the assignment constraint gives a tree edge bound
$$
 J(a,a')=\mathbf1_{\operatorname{dist}(P_a,P_{a'})\le D_0}
            +C\sum_{u\in P_a,\,v\in P_{a'}} e^{-\lambda d(u,v)/2}.
$$
Thus the terms with at least two labels are bounded by the tree sum with vertex weights $z_a=(K_1/\sqrt b)e^{-\sigma w_a/2}$, increasing $K_1$ to cover the short labels.

For any $\gamma>0$, $\sup_u\sum_{a:\,u\in P_a} e^{-\gamma w_a}<\infty$ by the word counts. It follows that
$$
           \sum_{a'}J(a,a')e^{-\gamma w_{a'}}\le C_\gamma w_a .
$$
Root trees at a label meeting the specified site. Dropping distinctness of all other labels and using the exponential generating function for the branches, the truncated sums obey the upper recursion
$$
     T_0(a)=z_a,\qquad T_{r+1}(a)=z_a
                  \exp\Big(\sum_{a'}J(a,a')T_r(a')\Big).
$$
The factorials count unordered branches on distinct labels before dropping distinctness. By the previous estimate $T_r(a)\le z_a e^{\sigma w_a/4}$ for sufficiently large $b$, independently of $r$. At a fixed such $b_0$ the sum rooted at the site is finite. The terms of degree at least two then acquire the factor $b_0/b$ for $b\ge b_0$. Singletons use the last assertion of (2), with no connecting variables. This proves (6). There is room for another smaller positive exponential in diameter and total weight by choosing $s$ smaller.

## 5. Logarithm, localization and excursions

For a polymer $X$, at most $C W(X)$ sites are within distance $D_0$ of its supports. By (6), for $s_1>0$ sufficiently smaller than $s$ and $b$ large,
$$
   \sum_{Y\sim X}|a(Y)|
          e^{s_1(d(Y)+D_0)+2s_1 W(Y)}
                                  \le s_1 W(X).
$$
Use the connected graph and tree argument in [§7 of the integral proof](WILSON_SYM27_INTEGRAL.md#7-logarithm-and-local-derivatives) with root function $s_1 W(X)$ in place of cardinality. It gives an absolute log cluster bound $C/b$ rooted at any site, with an exponential in diameter and in summed label weights. This establishes the estimate for $\mathcal R_b$. Absolute convergence gives the same log identity by passage from finite selections. The marked insertions of [that proof, (20)](WILSON_SYM27_INTEGRAL.md#8-consequences-and-the-remaining-uniformity-problem) are short labels. The extra small quadratic tilt is taken out of the short stability margin in §3. Hence the simultaneous excursion estimate there holds with constants independent of $j$.

For derivatives in the independent shift and final variables, a parameter $i$ outside the support of every label in $X$ can enter only through the covariance. Now
$$
   |(\partial_i H)_{uv}|
           \le C e^{-c(d(u,i)+d(v,i))}.
$$
Every word contributing to this derivative must reach all three locations up to the fixed cutoff range. The estimate follows by summing the resulting exponential tails. The inverse derivative formula gives the same bound with a smaller exponent for $\partial_i C$. The inserted covariance variables grow no faster than $e^{\lambda d(u,v)}$ and $\lambda$ can be chosen smaller still. Their effect leaves a bound $C e^{-c' d(i,\cup P_a)}$ in operator norm for the modified derivative on the selected marginal. Apply Cauchy's estimate in its normalized direction, as in (19) of the integral proof. For parameters in the support use ordinary Cauchy estimates. For two derivatives start with the more distant parameter. The same counting works since these covariance estimates are uniform on the full polydisk. In particular a long path coming close to both parameters is already charged its length in (6).

The diameter-weighted rooted bounds and the chain rule through the stationary map now give the derivative statements, using the same exponential convolutions as there. For $\log\det H$ the traces of inverse derivatives are bounded by the same localized kernel estimates. The coefficient of $b$ has Hessian $[Q_{j+J}]_V+O(\delta(V))$ at constant penalties by the stationary argument. The Gaussian and chart normalization is unchanged. This proves §1.

The proof continues to work for small signed perturbations as in [§4 of the positive construction](WILSON_SYM27_POSITIVE.md#4-a-perturbation-class-and-its-limitation) when they admit the same analytic word bounds and support count, with the corresponding change to the classical Hessian. In particular that modification must be tracked in (4). The choice of norm matters. Exponential decay of pair derivatives alone would not supply the extensive support counting estimates used above.

