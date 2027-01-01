# A signed penalty in the reflection test for six color vectors

29 December 2026 · Proposed proof for review · [Entropy comparison](WILSON_MIRROR_ENTROPY_COMPARISON.md) · [Chart induction](WILSON_FINITE_WILSON_CHARTS.md)

## 1. Claim

Use the input tori of [the mirror comparison](WILSON_MIRROR_ENTROPY_COMPARISON.md#1-geometry-and-variational-inequality), and a local reading $X(z)\in(\mathbb R^3)^6$ of radius $R\le M/10$ with the transformation rule in [the Gram test](WILSON_COLOR_GRAM_REFLECTION.md#2-an-oscillation-inequality). Write $N(X)=|X|^2$, $G_{ij}=X_i\cdot X_j$ for the six two-form indices, and use the 27 polynomials
$$
           G_{ij}\ (i<j),\qquad G_{ii}-G_{jj}\ (i<j,\ i\sim j),
$$
where $i\sim j$ means they share one axis. For each polynomial $P$ choose the axial or diagonal mirror that makes it odd as in that proof. Write
$$
            d(z,z')=\inf_{O\in O(3)}|X(z)-O X(z')| .
$$
Fix $a\ge4l>0$ as a threshold and a transition length. In the geometry of the marked output slabs of [the mirror comparison §2](WILSON_MIRROR_ENTROPY_COMPARISON.md#2-output-volumes-for-a-local-test-odd-under-reflection), pair each marked center $z$ with its reflection $z'$ in the lower bounding plane. For an absolute sufficiently small $\epsilon>0$, assume that in each such output family for arbitrarily large minimum period $M'$, every law $\xi$ satisfies
$$
  (V')^{-1}\sum_{z:\,m_z=1}
              \xi\{d(z,z')>\epsilon l\}
                \le h + A (d_{\Lambda'}(\xi)+1/M')                  \tag{1}
$$
with $A\ge1$ independent of the output volume. Then for any input law $\nu$
$$
 \boxed{\displaystyle
   \overline\nu\,{\bf1}_{|X|\ge a}
        \le C\left(e^{-a/l}+h+A(d_\Lambda(\nu)+b/M)+R/M\right).}    \tag{2}
$$
The input need not be reflection positive. The same proof works along an unbounded sequence of output volumes for each polynomial.

## 2. One signed comparison for each polynomial

Let $\psi(v)=\min(1,e^{(v-a)/l})$ for $v>0$, with $\psi(0)=0$. Define
$$
 W_P(X)=\psi(|X|)\,P(X)/N(X),\qquad
                 A_P(X)=W_P(X)^2-\eta\psi(|X|)^2,
       \qquad \eta=1/(24\cdot 27),
$$
with $W_P(0)=0$. The angular functions have magnitude at most one. The penalties have even reflection parity and $|A_P|\le1$. The rank inequality $N^2\le12\sum_P P^2$ therefore gives the **pointwise** bound
$$
           \mathbf1_{|X|\ge a}\le\psi(|X|)^2\le24\sum_P A_P(X).
                                                                     \tag{3}
$$
The individual terms on the right need not be nonnegative.

If $d(z,z')\le\epsilon l$ with $0<\epsilon<1/2$ and the smaller norm is at least $l$, align the two readings. The angular function of the two unit vectors differs by at most $C\epsilon$, and the ratio of the two radial factors belongs to $[e^{-\epsilon},e^\epsilon]$. If the smaller norm is below $l$, both factors are at most $e^{2-a/l}$. It follows that
$$
  |W_P(X(z))-W_P(X(z'))|^2
        \le C\epsilon^2\psi(|X(z)|)^2+C e^{-a/l}
                               +4\mathbf1_{d(z,z')>\epsilon l}.        \tag{4}
$$
There is no union over radial thresholds and the discontinuity at zero is harmless.

In (1) of the mirror comparison take the test $A_P$ and its slab mask, with positive parameter $\lambda$ to be set below. The resulting law $\rho$ satisfies the negative-correlation inequality (2) there for $W_P$. By (4), taking $\epsilon$ small enough that $C\epsilon^2<\eta$, we get at every marked center
$$
                \rho(A_P(X(z)))\le C e^{-a/l}
                                 +2\rho\{d(z,z')>\epsilon l\}.
$$
The subtraction paid for the same radial norm under the very law being tested. It is not necessary for all the different output tilts to agree.

In the variational upper bound retain the term $-d_{\Lambda'}(\rho)/\lambda$ and use (1). Choose $1/\lambda=4A$ so this negative term absorbs the positive coefficient of $d_{\Lambda'}(\rho)$. The remaining $2A/M'$ tends to zero as the output volumes grow at fixed input parameters. The mask has density at least $1/2$. Hence
$$
              \overline\nu A_P\le
                 C(e^{-a/l}+h+A(d_\Lambda(\nu)+b/M)+R/M).
$$
Sum using (3) to prove (2). Without the signed penalty it would be necessary to estimate a radial norm under a new tilt at every iteration. The subtraction permits a linear loss in the previous entropy coefficient.

