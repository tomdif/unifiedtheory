# Continuous translates of small Wilson measurements

25 December 2026 AST · Conditional proof for review · [Fixed-scale signal](WILSON_TERMINAL_SIGNAL.md) · [Changes of period](WILSON_TERMINAL_ARCS.md)

## 1. A joint continuum statement and its limitations

Assume the analytical inputs of [the signal calculation](WILSON_TERMINAL_SIGNAL.md#1-scope). In particular its local law uses the marked integration bounds, which require independent checking. Take any sequence of isotropic four-dimensional periodic Wilson **cubes** at $B\to\infty$ and side $N$ with $N/D\to\infty$. Here $D=2^j$ fine ticks per unit is set by the same fixed stopping rule as in that calculation.

There is a subsequence and a joint law of bounded, translation-continuous random variables
$$
             X_{a,g}(x)\in[0,1],\qquad a\in\mathbb N_0,\quad
       x\in\mathbb R^4,\quad g\in\mathsf H_4
$$
with $\mathsf H_4$ the group of signed permutations of the four coordinates. Each observable is the limit in joint distribution of gauge-invariant, spatially center-neutral measurements supported in the cube of maximum radius $w 2^{-a}$ about $x$, with any necessary rounding vanishing as the mesh goes to zero. One can take a common finite $w$.

* The law is translation invariant and covariant under $\mathsf H_4$ acting on both the point and the orientation. Translates can be taken samplewise Lipschitz at each fixed $a$. The law has reflection positivity for the algebra of variables supported in the positive time half-space, for every coordinate time direction.
* In the associated reflection Hilbert space the positive time semigroup has nonnegative generator $H$ in the convention $e^{-tH}$. For every $a$ a centered measurement supported in $0\le t\le 2 w 2^{-a}$ has spectral weight at least $\delta>0$ on $[u2^a,v2^a]$ for constants $0<u<v<\infty$, $\delta$ independent of $a$. In particular the construction is nonstatic at arbitrarily small radii. There are infinitely many linearly independent states orthogonal to the zero eigenspace.
* The same bounded readings have a strictly negative connected three-point function at an explicit type of separated configuration. This property is consistent even with a nonlinear measurement of a free field.

This constructs a subsequential family of bounded local measurements under the stated inputs. No identification with point fields, uniqueness of the law, uniqueness of the vacuum, full rotation symmetry or gap above zero is part of the result. In particular a general invariant law can be a mixture of phases.

## 2. Continuity of correlations of separated supports

The following estimate uses only the original Wilson action. In one coordinate of period $N$, let two real readings of modulus at most one occupy two closed slabs of widths $a,b<N/2$ in ticks, with positive gaps $s,L-s$, $L=N-a-b$. Other coordinates are unrestricted. Write $F(s)$ for their product expectation as the second slab moves. There is an interpolation on $0<s<L$ with
$$
             |F'(s)|\le \frac1{es}+\frac1{e(L-s)}.                  \tag{1}
$$
In fact include half the spatial weight at the ends of each slab in its insertion operator $J$ or $J'$. For a zero-width slab use a multiplication operator. The kernel of each is pointwise dominated in absolute value by that of the corresponding unmarked slab. Use a real orthonormal eigenbasis for the ordinary transfer, with eigenvalues $\lambda_i\ge0$. At integer gaps the trace expansion is a sum with terms
$$
     J_{ik}J'_{ki}\,\lambda_k^s\lambda_i^{L-s}/Z_N .
$$
Restrict to positive eigenvalues. The sum of absolute values at either endpoint is at most one. Indeed at zero use Cauchy–Schwarz with weights $\lambda_i^{N-2a}/Z_N$ on $|J_{ik}|^2$ and $\lambda_i^{N-2b}/Z_N$ on $|J'_{ki}|^2$. The geometric mean has the required exponent $L$. The first sum has bound $\operatorname{Tr}(K^{N-2a} JJ^*)/Z_N\le1$ by the kernel domination, and likewise for the second. At the other endpoint attach those powers to the $k$ index instead. The trace bounds then both use exactly $N$. Differentiate on compact subintervals using the endpoint bounds. For $\lambda_k/\lambda_i\le1$ use $\sup_{y\ge0} y e^{-sy}=1/(es)$ with $y=\log(\lambda_i/\lambda_k)$. For the other ratio work from the right endpoint. The same bounds control tails of the differentiated series by the summable endpoint majorants.

In a product of two or three readings arranged in order along one axis in a short interval, use overall translation to keep the middle one fixed (the first for a pair). Move only one extreme at a time. The other readings are contained in one short slab, and both gaps have positive margin. Thus (1) controls arbitrary small relative changes along that axis even for triples. Apply this separately in each coordinate when all four coordinate projections are separated.


## 3. A signal away from every coordinate plane

For $a$ fixed and $j>a$ set $d=2^{j-a}$. Use $f$ of (4) of [the signal proof](WILSON_TERMINAL_SIGNAL.md#3-returning-to-a-bounded-reading-of-the-original-field) at depth $j-a$. In the current units it has maximum radius $r d$ in ticks. Choose an integer $h>2r+4$. With $T$ large and $K$ fixed sufficiently large use integer vectors
$$
               p=(h,h,h,T),\qquad p'=(h,h,h,KT).
$$
For the one-color Gaussian covariance $R_j$ of face 12 in that proof, for any fixed spatial vector $l$ and large $t$,
$$
      R_j(l,t)=\frac{1}{\pi^2 t^4}+o(t^{-4})                        \tag{2}
$$
uniformly in depth. Indeed the symbol replacement there costs $O(t^{-5})$ also after the spatial phase. In the remaining integral scale the spatial momentum to $k/t$. After multiplying by $t^4$, dominated convergence with bound $C|k|e^{-c|k|}$ gives the integral of $(k_1^2+k_2^2)e^{-|k|}/(2|k|)$ against $d^3 k/(2\pi)^3$. Angular averaging and $\int_0^\infty r^3 e^{-r}dr=6$ give (2).

Thus the Gaussian two-reading covariance difference at $p,p'$ is at least $c T^{-8}$, uniformly. At the three positions $0,p,2p$ the connected expectation is at most $-c' T^{-12}$. To verify the second assertion put $A=1+2\sigma$ where $\sigma$ is the one-color variance. For the three distinct pairs write $x,y,z$ for twice their one-color covariances divided by $A$. The exact connected expectation for $Y=e^{-|Z|^2}$ is
$$
 A^{-9/2}\left[
    (1-x^2-y^2-z^2+2xyz)^{-3/2}
      -(1-x^2)^{-3/2}-(1-y^2)^{-3/2}-(1-z^2)^{-3/2}+2
           \right].
$$
This is the real Gaussian determinant formula in three independent colors, with the three products of a pair mean and a single mean subtracted and twice the product of the means added. The bracket is $-3xyz+O((|x|+|y|+|z|)^4)$. Each of $x,y,z$ is positive of order $T^{-4}$ by (2). The variance is uniformly bounded.

Fix $T,K$ before increasing the common stopping threshold $b^\dagger$. At depth $j-a$ the terminal parameter is at least $b^\dagger-C+\sigma_* a$ for a fixed compensated decrease $\sigma_*>0$. At every fixed $a$ the size hypotheses eventually hold. The previous estimates and (5) of [the arbitrary-period comparison](WILSON_TERMINAL_ARCS.md#3-matching-a-rectangular-array-of-readings) imply, uniformly in $a$ once the corresponding sizes are reached,
$$
 \begin{split}
   \operatorname{Cov}(f,\tau_{dp} f)-\operatorname{Cov}(f,\tau_{dp'} f)&\ge 2\Delta,\\
   \mathbb E[(f-\mathbb E f)(\tau_{dp}f-\mathbb E f)
                                  (\tau_{2dp}f-\mathbb E f)]&\le-2\Delta
 \end{split}                                                       \tag{3}
$$
for some $\Delta>0$. The constants for the finite number of patterns are uniform. Here conditional averaging over the auxiliary variables preserves mixed products since the generating cones of distinct readings in each product are disjoint.

Fix $0<\rho<1/4$ and replace $f$ by
$$
         \bar f=\frac1{(2m+1)^4}\sum_{|z|_\infty\le m}\tau_z f,
                   \qquad m=\lfloor\rho d\rfloor .
$$
Products are averages over separate displacements. In each axis the initial separation between projected supports is at least $4d$. Moving extremes as in §2 changes each gap by at most $2\rho d$ from its original value at the end, and all gaps stay at least $2d$ during the moves. Formula (1) bounds the change in any needed moment by $C\rho$. The one-point mean does not change. Fix $\rho$ sufficiently small independently of $a$ to retain (3) with $\Delta$ in place of $2\Delta$. The new support radius is at most $wd$ with $w=r+1$. This averaging takes place on the original fine lattice and uses **every** fine shift in the indicated box.

## 4. A single limit and its reflection Hilbert space

Use all $\bar f$ from §3 at all available depths with their hypercubic images $g\bar f$. Allow also any countable list of smaller positive smoothing radii, denoting this additional index explicitly when needed. The bounds of §3 hold for each of them. Set unavailable coordinates to zero at a cutoff. Translate each on the grid of spacing $1/D$ and use multilinear interpolation, periodically extended. Moving one tick in a coordinate changes an average by at most $1/(2m+1)$ pointwise since all values are in $[0,1]$. The interpolated variables have Lipschitz bounds $C 2^a/\rho$ on $\mathbb R^4$ in the sum metric, for all cutoffs. Take the product, over the countably many $a,g$, of the compact metric spaces of such bounded continuous functions with local uniform convergence. By compactness of probability laws on this product choose a single converging subsequence. Any continuous test on a finite list of values has convergent expectation. The translations act continuously, so invariance on the refining grids implies full translation invariance. The finite signed permutations act by relabeling the orientations and transforming the argument, with exact covariance on each cubic torus.

Use products and linear combinations of variables whose assigned closed cubes lie in $t>0$, and constants. For every fixed such polynomial $F$ the lattice approximants eventually use only links on the positive side up to the half period. Thus $\mathbb E[(\theta\overline F)F]\ge0$ by site reflection positivity and passage to the limit. Here $\theta$ reflects centers and composes the orientation with the same coordinate reflection. Inclusion of cubes touching $t=0$ follows by a common positive translation and continuity. The same proof applies in every coordinate direction.

Complete the quotient by the null space of this positive form. For $t\ge0$ the translated polynomials preserve the positive half-space and satisfy
$$
       (F,\tau_t G)=(\tau_t F,G),\qquad
       \|\tau_t F\|_{\rm ref}^2\le
                          \|F\|_{\rm ref}\|\tau_{2t}F\|_{\rm ref}.
$$
Iterate and bound the last norm by the common sup norm of the translated polynomial to see that translations contract, including on the null space. They are strongly continuous on the dense algebra by §4's Lipschitz bounds, hence on its completion. The positive-time operators are symmetric contractions and each is the square at half-time. The spectral theorem gives $\tau_t=e^{-tH}$ with $H\ge0$. Equivalently use the unique positive dyadic roots of $\tau_1$ and strong continuity, which excludes a kernel for $\tau_1$. Spatial translations act by strongly continuous unitaries commuting with this semigroup. The class of the constant one is fixed.

## 5. Positive energies in that limit

Write $X=X_{a,1}(0)-\mathbb E X_{a,1}(0)$, $l=2^{-a}$, $v_s=(h,h,h)$, and use $e_4$ for time. Take
$$
        A=\theta\tau_{-w l e_4}X,\qquad B'=\tau_{w l e_4}X .
$$
Both belong to the positive half-space, and have reflection norms at most one. In the limit the first line of (3) after smoothing becomes
$$
   \big(A,\,U_{l v_s}
             [e^{-(T-2w) l H}-e^{-(KT-2w) l H}] B'\big)\ge\Delta,  \tag{4}
$$
where $U$ denotes spatial translation. We used translation invariance in the ordinary random field. No time-reflection symmetry of the blocking procedure was needed. For $0<u<v$ the multiplier for $lH$ below $u$ is at most $(K-1)T u$, and above $v$ it is at most $e^{-(T-2w)v}$. Choose their sum less than $\Delta/2$. By Cauchy–Schwarz and the commutation with $U$,
$$
    \|{\bf1}_{[u2^a,v2^a]}(H) B'\|^2\ge \Delta^2/4.
$$
These constants work simultaneously for all $a$. Take a subsequence of $a$ with disjoint bands to obtain infinitely many orthogonal vectors. The second line of (3) gives the claimed connected three-point bound for $X$ and translates by $lp,2lp$. Every claim here about nontriviality is for this specific family of bounded measurements. No lower bound for the rest of the spectrum follows from (4).

