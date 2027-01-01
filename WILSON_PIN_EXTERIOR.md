# A finite test for the rate of conditional propagation through pins

25 December 2026 AST · Proof for review · [Two-ended observation theorem](WILSON_PIN_INFORMATION.md) · [A test on one periodic Wilson box](WILSON_PIN_SCREEN.md)

## 1. Hidden cut kernels

Use a stationary Markov chain with invariant probability $\pi$ and transition operator $P$ on $L^2(\pi)$. Between consecutive cuts observe a record $v$ with reference probability $\sigma$. Let $K_v(x,y)$ be the joint density of the next cut $y$ and $v$ given $x$, relative to $\pi(dy)\sigma(dv)$. Require the Markov factorization, so for a word $w=v_1\ldots v_n$ the kernel and probability density are
$$
           K_w=K_{v_1}\cdots K_{v_n},\qquad
           p_w=\langle1,K_w1\rangle,\qquad
           \int K_w\,d\sigma^n=P^n .                                \tag{1}
$$
The unobserved variables in consecutive open steps are conditionally independent given the cuts. Assume
$$
                     0<l\le K_v(x,y)\le h<\infty                    \tag{2}
$$
almost everywhere. The constants can depend arbitrarily on spatial size, step length and coupling.

At fixed finite spatial periods for Wilson theory take slabs as states of the Markov chain, allowing several fine ticks in a state. Add the independent auxiliary random variables whose assigned locations lie in each slab. The transition density relative to the next slab marginal is just the Wilson cut transition density across the single connecting step if that step is kept separate and integrated out. It is bounded in both directions by continuity and strict positivity. The interpolation through that step uses its conditional law, independently in each gap. Any extra randomness in a connecting step may be sampled there.

In particular, let the records consist of the last **soft link** observations with independent final noise. A finite-depth local rule for their centers may use marks, ties and earlier noise. Assign records with anchors between the midpoints of two consecutive slabs to that edge. Choose slab spacing an integer number $b$ of observation ticks so large that all their dependencies lie within the two slabs and their connecting step. Allow an alignment shift by a bounded number of fine ticks. Use half-open intervals for the anchors. The record likelihood, conditional on all latent variables, has positive finite upper and lower bounds by the product pin law at fixed volume and depth. Integrate any connecting variables to get (2). This argument applies to rough-dependent centers because it uses only their range and the final noise. It is important here to keep final **noise** out of the slab states and integrate it in the edge record density. An observation with hard zeros may require a different hidden representation.

## 2. A norm with a finite test

For a strictly positive bounded kernel bounded away from zero define
$$
 \begin{split}
  \Delta(K)&=\operatorname*{ess\,sup}_{x,x',y,y'}
       \log\frac{K(x,y)K(x',y')}{K(x,y')K(x',y)},\\
  \theta(K)&=\tanh(\Delta(K)/4),\\
  S_n&=\int\theta(K_w)^2 K_w\,d\sigma^n(w).
 \end{split}                                                       \tag{3}
$$
Measurability of the essential supremum follows by testing its level sets against the fixed fourfold product measure. These coefficients have the properties
$$
 0\le S_{n+m}\le S_n S_m,\quad 0\le S_n\le P^n,\quad
 \mathbb E\,\rho(X_0,X_n\mid w)^2\le\langle1,S_n1\rangle.            \tag{4}
$$
Orders on kernels are pointwise, and $X_0,X_n$ here denote **hidden** cuts. Thus for every $n\ge1$ and positive integer $k$,
$$
  \mathbb E\,\rho(X_0,X_{kn}\mid w)^2\le \|S_n\|_{2\to2}^k .
$$
The same estimate with a final remainder follows by contraction of $P$ on $L^2(\pi)$. In particular a sufficient posterior rate in units of one observed tick is
$$
              \boxed{\displaystyle -\frac1{2bn}\log\|S_n\|_{2\to2}.} \tag{5}
$$
Any upper bound on the norm suffices, including the Hilbert–Schmidt norm or a bound on both row and column sums. The spectral radius can be used by taking higher powers in (4). Although (2) trivially gives strict contraction on each fixed cylinder, its direct bound can be extremely small in physical units.

For (5) in the [two-ended proof](WILSON_PIN_INFORMATION.md#4-a-version-with-actual-posterior-correlations), group records into whole edge words. Omit a bounded number of edges at the left and right to ensure the endpoint readings, their adjacent observations and any extra conditioned records lie on the corresponding sides. Given the inner word, the omitted observations on the exterior update the two end laws by separate likelihood factors. The four-term cross ratio in (3) is unchanged by such factors. Conditional on the two hidden endpoints, the outer variables are then separate channels. The same bound by $\theta$ applies and integrating the outer records leaves exactly the marginal probability $p_w$ of the inner word. This handles any fixed widths, remainders modulo $b$ and either order of revelation. Deterministic fixed enlargements do not change the limiting rate.

## 3. Proof of the contraction

The following elementary argument includes the continuous case. For two probability laws obtained by normalizing positive functions with ratio in $[a,c]$, the total variation distance is at most
$$
                \frac{\sqrt c-\sqrt a}{\sqrt c+\sqrt a}.
$$
Indeed, under the denominator law let $R$ be the ratio with mean $m$. By the chord bound on $(R-m)_+$, the distance is at most $(c-m)(m-a)/(m(c-a))$, maximized at $m=\sqrt{ac}$, with identical laws if $a=c$. For two rows of $K$ multiplied by any common positive function and normalized, the ratio of the two endpoints of this range is at most $e^{\Delta(K)}$. Hence their distance is at most $\theta(K)$. The same holds for columns.

Apply this to the forward and backward conditional expectations of the endpoint pair of density $K_w/p_w$. Both maps contract essential oscillation of bounded functions by at most $\theta(K_w)$. Their composition is a positive self-adjoint compact operator on one marginal $L^2$, with eigenvalues the squared singular values. Nonzero eigenfunctions are bounded since the joint-to-product density ratio is bounded at fixed word. Every nonconstant eigenfunction thus has eigenvalue at most $\theta(K_w)^2$, proving the last assertion of (4). It also holds with arbitrary separate reweightings of the two marginals, since the original upper and lower bounds on $K_w$ remain available relative to the reweighted base measures.


For multiplication, the distance between two rows of $KL$ after an arbitrary common column weighting $f>0$ and normalization is at most $\theta(K)\theta(L)$. First pass from the two initial coordinates to the intermediate variable with rows of $K$ weighted by $Lf$. Their distance is at most $\theta(K)$. Then apply the stochastic kernel of rows of $L$ weighted by $f$. It contracts total variation by at most $\theta(L)$, by splitting a signed difference into its two equally weighted parts and integrating the row bound. For almost all initial pairs these arguments hold for every bounded positive $f$, since the underlying ratio inequalities are simultaneous apart from null sets.

The supremum over common weightings for a given row pair is exactly the ratio bound above using its essential range. Concentrate the weighted denominator probability on small neighborhoods of the two essential endpoints in proportions giving limiting mean $\sqrt{ac}$. These sets have positive measure. The weights can be bounded and made strictly positive by adding an arbitrarily small constant. Taking the essential supremum over the two rows gives $\theta(KL)\le\theta(K)\theta(L)$. Applying this to concatenated words proves (4) by (1). In particular the weighting in $S_n$ does not replace the record probability by a worst-case choice of record.

## 4. Exterior square formulation and sharpness of the exponent

Here is a way to check how much one pays in rate by using (3). Put $H=h/l$. Every nonempty word has
$$
           H^{-2}\le K_w(x,y)/p_w\le H^2.
$$
Compare rows using the first edge and columns using the last, then integrate. Each normalized marginal lies between $H^{-1}$ and $H$. For the endpoint maximal correlation $\rho_w$ one has
$$
     H^{-2}\frac{\|\wedge^2 K_w\|}{p_w^2}
       \le \rho_w \le H^2\frac{\|\wedge^2 K_w\|}{p_w^2}.             \tag{6}
$$
Indeed the operator with kernel $K_w(x,y)/\sqrt{(K_w1)(x)(K_w^*1)(y)}$ in $L^2(\pi)$ is unitarily equivalent to conditional expectation between the two endpoint marginals. Its first singular value is one, its second $\rho_w$. The norm of its action on antisymmetric two-tensors is their product, by applying the singular vector decomposition. The two multiplication operators and their inverses give exactly the factors in (6).

In fact the exponential rate given by (5) optimized over $n$ equals the lower exponential rate for the root mean square hidden endpoint angle, divided by $b$. To see the less immediate inequality, put one extra observed edge on each side of $w$. For almost every such pair $u,v$, each two-by-two minor of $K_u K_w K_v$ is bounded in absolute value by $h^4\|\wedge^2 K_w\|$. Indeed take the two rows of $K_u$ and the two columns of $K_v$ in $L^2(\pi)$, and pair their antisymmetric products via $\wedge^2 K_w$. Each row and column norm is at most $h$. Each resulting kernel value is at least $l^2 p_w$. Thus
$$
               \theta(K_{uwv})\le H^4\|\wedge^2 K_w\|/p_w^2
                              \le H^6 \rho_w .                      \tag{7}
$$
For the first inequality divide the minor by the crossed product and use $\tanh(\log(1+x)/4)\le x$ for $x\ge0$. Consequently
$$
 \mathbb E\rho_w^2\le\|S_n\|,\qquad
 \|S_{n+2}\|\le H^2\langle1,S_{n+2}1\rangle
                        \le H^{14}\mathbb E\rho_w^2 .                \tag{8}
$$
Use the pointwise kernel bound for the middle inequality and integrate the two extra observations for the last. The logarithmic limit for $\|S_n\|$ exists by submultiplicativity, allowing infinite decay. Squeezing in (8) proves the equality, including the case of a zero norm at a finite length. Equivalently one can use the statistic
$$
        \int \frac{\|\wedge^2 K_w\|^2}{p_w^3}\,d\sigma^n(w).
$$
A bound on ordinary unweighted minors alone does not bound this statistic without a normalization argument. The expressions in (3)–(5) avoid the inverse powers of $p_w$.

The constants $H^{14}$ in the comparison can be enormous. They do not enter the sufficient bound (5). Also the result about sharpness refers only to the hidden endpoint angles. A different choice of recorded observables can remove couplings to slow directions and need less control.

[Finite checks](scripts/wilson_pin_information.py) · [Data](data/wilson_pin_information.json) · [Weak-pin limit and scope of the Wave 100 replay](WILSON_WEAK_PINS.md)
