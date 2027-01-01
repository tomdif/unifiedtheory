# Nearly affine log trace forces agreement on two pairs of cuts

27 December 2026 (New York) · Proof for review · [Reversible likelihood lemma](WILSON_REVERSIBLE_LIKELIHOODS.md) · [Previous bound with a trace factor](WILSON_POSTERIOR_AFFINITY.md) · [One spatial box](WILSON_ONE_SPATIAL_BOX.md)

## 1. A dimension-free bound

Use a nonnegative self-adjoint transfer $Q$ in Perron units with symmetric, strictly positive continuous kernels $K_t$ at positive integer times, on a compact metric probability space. Allow projection to gauge orbits as for Wilson theory. Assume trace class at the positive times used below. Let $z(t)=\operatorname{Tr}Q^t$ and $Y=\log z$. At time $s$ divisible by 16 take the ordinary periodic law of complete cuts $X_j$. With $h=s/4$ let
$$
         D=\sup_f \operatorname{Cov}\big(f(X_0,X_h),f(X_{2h},X_{3h})\big)
$$
using symmetric real readings bounded by one, separately gauge invariant. Given any affine function $\ell$ put
$$
          \eta=\sup_{1/4\le r\le7/4}|Y(rs)-\ell(r)|.
$$
For $0\le\eta\le1$,
$$
 \boxed{\displaystyle
        1-\frac1{\sqrt{z(s)}}\le
                  4\sqrt D+2D+300\eta^{1/4}.}                      \tag{1}
$$
There is no upper bound on either the slope or the intercept. Only finitely many trace values enter the proof below. A large number of levels with nearly the same thermal weights can make the log trace large and nearly affine at the same time. In that case (1) requires a nonnegligible covariance. When using this result at very large multiplicity, removing the factor $1+Y(s/8)$ of the [posterior comparison](WILSON_POSTERIOR_AFFINITY.md#1-finite-comparison) is important.

## 2. Changing the four arc lengths

Write $\ell(r)=\alpha+\beta r$ and use
$$
        A_v=e^{-\alpha/2-\beta v/s}K_v .
$$
If $2u/s,2v/s$ are in the specified interval then
$$
       \|A_u\|_2^2\le e^\eta,\qquad
       \|A_u-A_v\|_2^2\le 2e^\eta-2e^{-\eta}\le5\eta .              \tag{2}
$$
The norm is Hilbert–Schmidt. The cross term is $\exp(Y(u+v)-\ell((u+v)/s))$ by symmetry and composition. Use (2) with integer lengths.

Consider four points in cyclic order, all spacings at least $s/8$. Their joint density is the cyclic product of the four $A_v$ times $\exp(\alpha-[Y(s)-\ell(1)])$. We can change the spacings to four equal ones at a TV cost at most
$$
                             e=24\sqrt\eta .                       \tag{3}
$$
Indeed change the lengths that must decrease first, then the others. Keep the same prefactor in the telescoping identity, without normalizing intermediate products. When changing one length the three unaltered factors integrate along their path to $e^{-\alpha}A_w$, $w$ their total length. They are positive and $3s/8\le w\le7s/8$ since the sum never exceeds $s$. The absolute integral for this change is at most $e^{3\eta/2}\sqrt{5\eta}$ by Cauchy–Schwarz. There are at most four changes. Divide by two for TV, which proves (3). This reasoning also works with two points, using prefactor $\exp(-[Y(s)-\ell(1)])$ and one unaltered factor. In particular the pair at lag $h$ is within $e$ of the pair at lag $2h$.

## 3. Folding the ring

Use **ordered** pair states first. Denote the joint law of $(X_0,X_{3h})$ and $(X_h,X_{2h})$ by $\pi(dx)P(x,dy)$. It is reversible since the four kernels are the same. It has nonnegative spectrum. In a quadratic form on a real pair test $f$, put $K_h(x_1,x_2)f(x_1,x_2)$ at each end and contract with the positive operator $Q^h\otimes Q^h$, then divide by $z(s)$. The density relative to $\pi\otimes\pi$ is strictly positive. The transition commutes with reversing the order within both pairs, by reflection.

With indices now in eighths of the ring, consider the three ordered states
$$
          A=(X_0,X_7),\qquad B=(X_1,X_6),\qquad C=(X_2,X_5).
$$
Conditionally on $B$, the states $A,C$ are independent by the bridge law on the circle. Each joint law $AB,BC,AC$ is within $e$ of $\pi P$ by (3), since each is a four-point law in the same cyclic order. In particular the middle law $\pi_B$ is within $e$ of $\pi$. With regular conditional probabilities,
$$
         \int\|\Pr(C\in\cdot\mid B=y)-P(y,\cdot)\|_{\rm TV}
                                          \,d\pi_B(y)\le 2e .
$$
This compares $BC$ first with $\pi P$, then with $\pi_B P$. In the law of $AC$ replace the last transition by $P$, then $AB$ by $\pi P$. This costs at most $3e$. Thus
$$
             \|\pi P^2-\pi P\|_{\rm TV}\le 4e                     \tag{4}
$$
as **joint laws**, with the first state retained in both.

Now forget the order within each pair. Since $P$ commutes with the reversal, its restriction to functions on the quotient is a Markov operator $\bar P$, and restriction commutes with squaring. Both joint laws in (4) project to the corresponding laws of $\bar P$ and $\bar P^2$. Thus (4) holds for them as well. Independent gauge orbits can be taken from the outset. The covariance supremum on the quotient is exactly $D$ by translation and symmetry of the readings. No bound on antisymmetric tests is required.

## 4. Reading a single cut again

Let $b$ be the affinity of the joint law of the two unordered states with the product of their marginals. The [reversible likelihood lemma (1)](WILSON_REVERSIBLE_LIKELIHOODS.md#1-statement) gives
$$
              1-b\le 2\sqrt{3D+724e}+\pi_{\rm circ}D/2,
$$
where $\pi_{\rm circ}$ denotes the circle constant. From each unordered state choose one endpoint uniformly, using independent coins. In the product law this gives the product of the one-cut marginals. In the actual law this gives the equal mixture of lags $h,2h$, within $e$ of the opposite-cut law. Affinity cannot decrease under this randomization, by Cauchy–Schwarz. Changing one input by TV at most $e$ changes an affinity by at most $\sqrt{2e}$ by the square-root norm bound. For the opposite cuts themselves, with one-cut density $\rho$, the affinity with independence is
$$
       \frac{\langle\sqrt\rho,Q^{s/2}\sqrt\rho\rangle}{\sqrt{z(s)}}
                                \le \frac1{\sqrt{z(s)}} .
$$
Consequently $b\le 1/\sqrt{z(s)}+\sqrt{2e}$. Substitute (3) and use $2\sqrt{724\cdot24}+\sqrt{48}<300$ to prove (1).

The argument only needs the values of $Y$ at a fixed finite set of fractions of $s$ in (2)–(3). Thus (1) passes to fixed physical sizes with convergent traces, using a lower limit for $D$. It is enough to bound the limiting affine error by a number strictly below one, allowing arbitrarily small slack on the mesh. There is no claim that the measured covariance or the affine error is small on a Wilson extraction.
