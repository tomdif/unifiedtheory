# Simultaneous nonlinear bounds on the rows of a periodic Wilson transfer

27 December 2026 · Proof for review · [Conditional Gaussian domination](WILSON_MIDPOINT_DOMINATION.md) · [Linear currents](WILSON_TIME_TRANSPORTED_CURVATURE.md)

## 1. Statement

Use $p\ge2$ time steps on a homogeneous Wilson torus of coefficient $b>0$. On each step take the first cut $X$ and the second cut $Y$ transported back by the intervening time links. Set $F_e=\operatorname{Im}(Y_e X_e^{-1})$ on any deterministic list of tested slots $A$. On the untested list $B$ take the noisy midpoints $Z_B$ of [the conditional estimate](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on). The auxiliary Gaussian noises are independent at different steps given the physical field. Consider nonnegative row functions $\phi(F_A,Z_B)$ **even in the joint list $F_A$** and invariant under simultaneous site gauges, with the induced action on the auxiliary variables. Allow a different choice at every step. We take bounded measurable functions, with the extension to nonnegative functions by truncation whenever the bounds below are available.

For each row suppose there is a number $K_\phi$ such that
$$
        \mathbb E_\eta[\phi(\eta,z)^2]\le K_\phi^2                     \tag{1}
$$
for every fixed $z$ and every law on the test vectors with $|\eta_e|\le1$ and
$$
              \mathbb E e^{a\cdot\eta}\le e^{|a|^2/(2b)}
                                  \quad\text{for every real }a .
$$
Then
$$
       \boxed{\displaystyle
           \mathbb E\prod_{t=0}^{p-1}\phi_t
                \le\prod_{t=0}^{p-1}K_{\phi_t}\quad (p\ {\rm even}).}   \tag{2}
$$
For odd $p$ one has the bound with each nontrivial $K_{\phi_t}$ replaced by $2K_{\phi_t}$. No loss is needed at a step with $\phi_t=1$. The comparison follows from a conditional second moment bound on a single row. No conditioning on the entire list of midpoints is assumed. The tests can depend on one row each. A function of the auxiliary coordinates alone still has to obey the uniform condition (1).

## 2. The one-step input for arbitrary positive kernels

Write $U$ for the unprojected transfer $M K^{\otimes} M$ of [the midpoint proof](WILSON_MIDPOINT_JACOBIAN.md#1-setting-and-trace-costs), $\Pi$ for the site gauge projection and $P=\Pi U\Pi$. Use $U[\phi]$ for the same kernel multiplied by the conditional Gaussian average of $\phi$ at its endpoints, and $T_\phi=\Pi U[\phi]\Pi$. Simultaneous gauge invariance makes this the transfer insertion for that physical step with its time links integrated. The denominator of (2) is $Z=\operatorname{Tr}P^p$ and the numerator $\operatorname{Tr}\prod T_{\phi_t}$. All these kernels are pointwise nonnegative. A transpose reverses $F$ in the row test and leaves $Z_B$ unchanged. It obeys the same condition as the original.

For every bounded positive semidefinite operator $H$ with a nonnegative square-integrable kernel,
$$
            \operatorname{Tr}(H T_{\phi^2})\le
                                  K_\phi^2\operatorname{Tr}(H P).     \tag{3}
$$
The argument also gives the same estimate with $\phi$ and $K_\phi$ by Cauchy. Indeed $\Pi H\Pi$ and $M\Pi H\Pi M$ retain both positivity properties. Use the latter kernel in place of the complementary kernel in [the conditional estimate §§2–3](WILSON_MIDPOINT_DOMINATION.md#2-the-midpoint-integral-keeps-positivity). The proof there applies to any such kernel. At fixed $Z_B$ integration against the same midpoint weights in both arguments preserves positive semidefiniteness. The tested tilt by a rotated positive convolution has trace at most the unrotated trace by the commuting unitary argument. This gives the required conditional exponential bound when the conditional measure is normalized. At zero total weight the integral is zero. Apply (1) and integrate. All products of two Hilbert–Schmidt factors have the required trace pairing. The assertion uses the nonnegative kernel as well as operator positivity.

## 3. Even periods

Write $p=2m$. We claim the Schatten norm bound
$$
            \|T_\phi\|_{\mathcal S_p}\le K_\phi\|P\|_{\mathcal S_p}.   \tag{4}
$$
Indeed $T_\phi$ is self-adjoint by the evenness hypothesis. Write $\operatorname{Tr} T_\phi^p=\|T_\phi\|_{\mathcal S_p}^p$ as its nonnegative cyclic integral, with each row test still inside the integral before marginalizing. Select two opposite steps. Cauchy replaces the two tests in the first factor by the square of the first test and one, and in the second factor by one and the square of the second test. All other tests keep their original powers. The two integrals are identical by translation through $m$ steps. Thus, writing $B=T_\phi^{m-1}$ (identity when $m=1$),
$$
  \begin{aligned}
     \|T_\phi\|_{\mathcal S_p}^p
           &\le \operatorname{Tr}(T_{\phi^2} B P B)\\
           &\le K_\phi^2\operatorname{Tr}(P B P B)\\
           &\le K_\phi^2\|P\|_{\mathcal S_p}^2
                                      \|T_\phi\|_{\mathcal S_p}^{p-2}.
  \end{aligned}
$$
The middle inequality uses (3) because $B P B$ is positive semidefinite by self-adjointness of $B$ and pointwise nonnegative by kernel composition. The last inequality is Schatten Hölder. This proves (4) including the zero case. Now apply Schatten Hölder to the original list of different insertions and divide by $Z=\|P\|_{\mathcal S_p}^p$. This proves (2). The calculation never requires the modified transfers to be positive semidefinite.

## 4. Odd periods and other row functions

For nonnegative functions $u,v$ on the cut, (3) with the unsquared test against a rank-one kernel gives
$$
       \langle u,T_\phi v\rangle\le
            2K_\phi\langle u,P u\rangle^{1/2}\langle v,P v\rangle^{1/2}. \tag{5}
$$
Indeed use the sum of a positive multiple of $u$ and the reciprocal multiple of $v$. Keep both equal cross terms on the left, bound the quadratic form of $P$ by the squared sum of its two seminorms and minimize in the positive multiple. Zero seminorms follow by a limit.

For $p=2m+1$ choose one marked row and split the other steps into two strings of length $m$ meeting at the opposite cut. Write the integral by integrating over that cut last. With its value fixed the two strings give nonnegative functions $u,v$ of the two endpoints of the mark. Apply (5), integrate the opposite cut and apply Cauchy. The resulting bound is $2K_\phi$ times the geometric mean of two cycle integrals in which the chosen step is unmarked and either string has been reflected into the other half.

For a finite alphabet consisting of all the row tests and the unmarked row, the normalized integrals divided by the product of $2K_\phi$ over the marked letters have finite maximum on words of this length. Use strictly positive constants first. If the maximum exceeds one, choose a maximizing word with the fewest marked letters. At a marked step the two reflected words must also maximize, as the geometric mean of the denominators restores precisely all other letter costs. Their average number of marks is one less than before, a contradiction. This proves the odd case. Vanishing constants are obtained by decreasing positive upper bounds. With stationary time the unsquared comparison on $u=|v|$ and symmetry give $\|T_\phi\|_{\rm op}\le K_\phi\|U\|_{\rm op}$ by kernel nonnegativity and self-adjointness. Contract between the positive top vectors as in [the product proof](WILSON_MIDPOINT_JACOBIAN.md#2-two-independent-changes-of-variables-on-one-step).

For a non-even nonnegative test one may instead apply the result to $\max(\phi(F,z),\phi(-F,z))$, increasing the bound on $K_\phi$ by at most $\sqrt2$ since the class in (1) is closed under sign change. The loss need not be paid on even tests. In particular matrix norms of a linear potential and their increasing functions are even from the start, provided the matrices depend only on untested midpoints.

## 5. Working in the frame of each initial cut

There is an extension that requires no simultaneous gauge symmetry. Read every row in the frame of **its own initial cut**, transporting the next spatial links back by just the time links of that row. Use no common frame across the rows. For a row at $(X,Y)$ before gauging, integrating those time links produces exactly the kernel of $U[\phi]\Pi$. Indeed the second argument becomes the site-rotated $Y$, and the intervening Haar time links implement the projection on that argument. The independent Gaussian noises are introduced in the initial frame. By cyclicity and $\Pi^2=\Pi$, the trace of the product is unchanged if one instead uses $\Pi U[\phi]\Pi$ throughout. The odd and even period proofs then apply verbatim. The transpose computation for $U[\phi]$ uses the two arguments of the unprojected kernel in a common frame, where $F$ changes sign. This extension is useful for local matrix coefficients fixed separately on each slice.
