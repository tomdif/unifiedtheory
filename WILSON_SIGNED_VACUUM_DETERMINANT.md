# The vacuum term in a signed determinant of five pressures

28 December 2026 · [Earlier determinant with positive time weights](WILSON_PARITY_CLOCKS.md#4-a-finite-list-of-power-sums-forces-a-nearly-straight-segment) · [Shorter invariant test](WILSON_SPARSE_INVARIANT_RETURN.md) · [Finite checks](scripts/wilson_signed_vacuum_determinant.py)

## 1. A signed version

Let $h_i$ be a convex real sequence on $i=0,\ldots,4$ and $T>0$. For each $i$ take a list of length at most $b$, possibly with repetitions, of weights $u_{ij}\in[0,1]$ and signs $\sigma_{ij}\in\{-1,1\}$. Require at least one positive term at 1 in each list. Define
$$
  M_i(k)=e^{kT h_i}\sum_j\sigma_{ij}u_{ij}^k,\qquad
  D=e^{T(h_0+h_2+h_4)},\qquad N=6b^3.
$$
Suppose that for integers $1\le k\le N$ the normalized determinant satisfies
$$
            |\det(M_{i+j}(k))_{0\le i,j\le2}|\le D^k \epsilon.       \tag{1}
$$
There is a constant $C_b$ depending just on $b$ such that, with $\alpha=(C_b\epsilon)^{1/N}<1/2$, either

* some **negative** weight in the five lists has $1-u_{ij}\le\alpha$, or
* $\min(h_0+h_2-2h_1,h_2+h_4-2h_3)\le 2\alpha/T$.

Signs do not alternate with $k$. In particular it is legitimate to use both odd and even multiples of a clock with the same single reflection at the closing.

## 2. Proof

For each permutation $\tau$ of $0,1,2$ and one list entry $j_i$ at each index $i+\tau(i)$ put
$$
    v=\exp\big(-T[h_0+h_2+h_4-\sum_i h_{i+\tau(i)}]\big)
                              \prod_i u_{i+\tau(i),j_i}.
$$
All $v\in[0,1]$ by convexity. Indeed an inversion of the permutation can be removed without decreasing the sum, by the monotonicity of successive differences. Assign $v$ to one of two lists by the sign $\operatorname{sgn}(\tau)\prod_i\sigma_{i+\tau(i),j_i}$. Both lists have length at most $N$. Pad by zeros. Their power sums differ by the signed determinant divided by $D^k$. The positive list contains 1 from the three positive vacuum choices in the identity permutation.

The first $N$ Newton identities express the elementary symmetric coefficients as fixed polynomials in the first $N$ power sums. On $[0,N]^N$ they are Lipschitz with constants depending only on $N$. Thus the monic polynomials of the two lists evaluated at 1 differ by at most $C_b\epsilon$ and the positive evaluation vanishes. The negative evaluation is the product of its nonnegative deficits $1-v$, so some negative entry has $v\ge1-\alpha$.

If the entry uses a negative time sign, that factor itself satisfies $u\ge v$, giving the first alternative. Otherwise the permutation is a transposition. Its loss before multiplication by $T$ is one of
$$
            h_0+h_2-2h_1,\qquad h_2+h_4-2h_3,\qquad h_0+h_4-2h_2.
$$
The third dominates each of the others by convexity. Since $-\log(1-\alpha)\le2\alpha$, this proves the other alternative. No separation between two distinct negative weights or between levels of the same sign was used.

## 3. Getting (1) from a folded sum

It suffices that for each $k$ separately there be a sum $v_i(k)$ of at most two geometric sequences in $i$, such that $|M_i(k)-v_i(k)|\le e^{kT h_i}\eta$ for $0\le\eta\le1$. Its three by three Hankel determinant is zero. In each determinant product the three individual factors $e^{kT h_i}$ with the permutation indices multiply to at most $D^k$ as above. The normalized factors are bounded by $b+1$. Telescoping all six products gives (1) with $\epsilon=18(b+1)^2\eta$.

For a negative weight $e^{-TE}$, it suffices to have $E\ge e^{-o(QB)}$ at $T\ge1$ if $\eta\le e^{-cQB}$, $b$ fixed and $QB\to\infty$. Indeed $1-e^{-TE}\ge\frac12\min(1,TE)$. Thus a very small odd gap that would leave substantial cancellation in the time trace can still preclude the first alternative. The [finite record](data/wilson_signed_vacuum_determinant.json) checks the expansion including signs and an exact obstruction with a negative term at 1.

