# The ninth transfer level and the first neutral excitation

28 December 2026 · Analytic comparison for review · [Seven winding trials](WILSON_POLYNOMIAL_WINDING.md) · [Invariant multiplicity](WILSON_INVARIANT_MULTIPLICITY.md) · [Finite checks](scripts/wilson_ninth_level_checks.py)

## 1. Which gap a full spectrum measures

Consider a real compact self-adjoint positive semidefinite Markov transfer $P$ in stationary probability, commuting with the center group $(\mathbb Z/2)^3$. Suppose the eigenvalue one is simple. Use the quadratic form
$$
      d(u)=\langle u,(I-P)u\rangle
                   =\tfrac12\mathbb E|u(X)-u(Y)|^2
$$
for a stationary step. Use the same notation for vector outputs, summing components. Write $\Delta$ for the first nonconstant gap of $I-P$ on center invariants and $\Lambda_9$ for its ninth smallest level on the full space, including the vacuum and counting multiplicity. Write $a$ for the **largest of the eight sector minima**. We assume all sectors are present, with one ground vector each available. This setup applies to the finite Wilson time transfer after Perron conjugation, restricting throughout to gauge-invariant functions.

There is an absolute comparison
$$
        \Delta/4\le\Lambda_9\le\max(a,\Delta).
$$
More precisely, for $r=a/\Delta\downarrow0$,
$$
           \boxed{\displaystyle
           1-\frac{C}{\log^2(1/r)}
                       \le \frac{\Lambda_9}{\Delta}\le1 .}          \tag{1}
$$
The error tends to zero uniformly in the space, transfer and eigenfunctions. The estimate allows large values on small sets for both the charged ground states and competing excited states. Only positivity of the transition probability, the real signs of the characters and the gap definition are used in the key estimate. All symmetry operations are understood on the probability space itself.

Indeed the [invariant count](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) with the group equal to the center and index one gives at most one state per character strictly below $\Delta/4$. One can take its threshold $g$ up to $\Delta$ from below. For the upper bound use the eight sector ground states and one more neutral state by the variational principle. To improve the lower bound, it suffices to prove that in each nontrivial character, every unit vector $g$ orthogonal to its unit ground state $f$ has energy at least $(1-o(1))\Delta$ with the indicated error. Use real eigenfunctions as the kernel and characters are real.

## 2. A two-component invariant function

In fact let $f,g$ be any orthonormal real pair of the same character with $d(f)\le r\Delta$. Write $s(f)$ for its sign, taking zero at zero. Since $|f|$ is invariant and taking absolute values is a contraction,
$$
           \|1-|f|\|_2^2=2(1-\mathbb E|f|)
                    \le 2\operatorname{Var}(|f|)\le 2r .           \tag{2}
$$
Multiplication of $g$ by the discontinuous sign alone would create a derivative cost on transitions where $f$ is small. Use numbers $1<A<B$ and set $k=\pi/(2\log(B/A))$. Let
$$
 \theta(t)=\begin{cases}
       0 & t\le A,\\
       k\log(t/A) & A<t<B,\\
       \pi/2 & t\ge B .
 \end{cases}
$$
At each point use $t=|g|/|f|$, taking $t=\infty$ when $f=0$. Form
$$
           U=\left(s(f)g\cos\theta(t),\ |g|\sin\theta(t)\right).
$$
Both components are invariant under the entire group. Also $|U|=|g|$ exactly, including on $f=0$. For fixed $f$, the Lipschitz constant as a function of $g$ is at most $\sqrt{1+k^2}$. On the transition intervals its derivative is a radial unit vector plus an orthogonal tangential term of length $k$. Off the transition it has norm at most one. The function is continuous across the junctions. For fixed $g$ the constant as a function of $f$ is at most $kB$, since the derivative norm in transition is $k|g|/|f|$ and the function is constant across $f=0$ for nonzero $g$ sufficiently near that crossing. Thus Minkowski for the stationary difference gives
$$
                   \sqrt{d(U)}\le
                \sqrt{1+k^2}\sqrt{d(g)}+kB\sqrt{d(f)} .            \tag{3}
$$

For the mean, $|\mathbb E s(f)g|\le\sqrt{2r}$ by orthogonality, Cauchy–Schwarz and (2). Changing $(s(f)g,0)$ to $U$ costs at most twice $|g|$ on $|g|\ge A|f|$ and nothing otherwise. On this event either $|g|\ge A/2$ or $|f|\le1/2$. In the first case integrate $|g|$ at cost at most $2/A$. In the second case (2) bounds the probability by $8r$, so Cauchy–Schwarz costs at most $\sqrt{8r}$. Therefore
$$
           |\mathbb E U|\le M:=4/A+5\sqrt{2r}.
$$
Together with $\mathbb E|U|^2=1$ and the neutral gap this proves
$$
          \boxed{\displaystyle
           \frac{d(g)}{\Delta}
              \ \ge\
          \frac{\left(\sqrt{(1-M^2)_+}-k B\sqrt r\right)_+^2}
                         {1+k^2}.}                                \tag{4}
$$
For $0<r<1$ take $A=r^{-1/8}$ and $B=r^{-1/4}$. Then $k=4\pi/\log(1/r)$, $M^2=O(r^{1/4})$ and $kB\sqrt r=k r^{1/4}$. This proves (1). At $r=0$ the estimate follows by taking arbitrarily small positive upper bounds.

## 3. Application and the remaining dynamical issue

Take the [Wilson cube](WILSON_POLYNOMIAL_WINDING.md#1-a-bound-in-lattice-units) at $N\asymp\beta^p$ with $1\le p<4/3$. On this range fix $\epsilon$ so $3p-4+2\epsilon<0$. The polynomial trial estimate gives $Na=O(\beta^{3p-4+2\epsilon}\log^2\beta)=o(1)$. Two useful consequences follow.

* If either $N\Delta$ or $N\Lambda_9$ is bounded away from zero along any sequence, then $a/\Delta$ is bounded by a negative power of $\beta$ there, by the upper bound for $\Lambda_9$. Hence
$$
                 (1-O(\log^{-2}\beta))\Delta\le\Lambda_9\le\Delta .
$$
  In this regime the eight lowest levels are precisely one per center character for all large $\beta$. Without such an assumption one still has $\min(1,N\Delta)-\min(1,N\Lambda_9)\to0$, by splitting into subsequences on which $N\Delta$ tends to zero or stays bounded away from it.
* A first neutral gap below the inverse size is not detected by counting only eight slow levels. If a ninth level is $o(1/N)$, then $\Delta\le4\Lambda_9=o(1/N)$ unconditionally. The comparisons concern $I-P$. For levels tending to zero, passage to logarithmic transfer energies preserves their leading ratio since $-\log(1-x)/x\to1$.

A lower bound on $\Lambda_9$ itself still needs an estimate on the Wilson law. In particular (1) provides no such bound at fixed physical lengths or for large physical volumes. In the [neutral tube criterion](WILSON_NEUTRAL_TUBES.md#1-the-test) those are the lengths that matter. The scale comparison explains why using the very first full gap on these polynomial cubes would test a different quantity.

