# Local Wilson observables through every fixed order

29 December 2026 · Proposed deduction for review · [Ordered estimates](WILSON_JOINT_POWER_COUNTING.md) · [Separated energies](WILSON_SEPARATED_PRICE_EXPANSION.md)

## 1. An expansion without a separation loss

Consider the [polynomial chart setting](WILSON_POLYNOMIAL_WILSON_CHARTS.md#1-claim). Let $A$ be a bounded scalar gauge-invariant function of a fixed number of links, smooth in a neighborhood of the tuple of identity elements. For example it can be a finite product of traces of Wilson words. Locations may vary in a cube of diameter $B^K$ for fixed $K\ge1$ with uniform sup and smooth neighborhood bounds. Write $\mathbf e$ for these locations with orientations. Then there are coefficients $d_j(A,\mathbf e)$, independent of $b$ and state and bounded uniformly in the locations at each fixed order, for which
$$
  \boxed{\displaystyle
  \left\|\mathbb E[A\mid\mathcal E]-\sum_{j=0}^J d_j(A,\mathbf e)b^{-j}
                                      \right\|_p\le C_{p,J,A,K} b^{-J-1}.} \tag{1}
$$
Here $J$ is an arbitrary nonnegative integer and $\mathcal E$ may use any exterior information beyond a sufficiently large fixed multiple of $B^{K+J+2}$ enclosing the list. The same expansion holds with no conditioning. In particular the coefficients for fixed physical words in lattice coordinates are independent of any selection of the periodic infinite-volume state at each coupling. The estimates do not apply to a word with a number of letters growing with $B$ under a fixed-length hypothesis.

## 2. Proof

On the chart evaluate $A$ at the exponential links $\exp(g a_e)$, using gauge invariance. Taylor expansion through $g^N$ uses precisely $n$ log fields in the coefficient of order $n$. Its zeroth term is $A(I)$ and subsequent polynomials are invariant under common proper color rotations. Use this as one combined insertion $h_s$ in [the joint local flow](WILSON_JOINT_LOCAL_FLOW.md#2-bare-functions-and-finite-polynomials). It has field degree at most $n$ in order $n$, by the derivative and force degree rules. At time $s$, $r=2^s$, it has support in a union of a fixed number of $O_N(r)$ neighborhoods. There is no linear scalar by color and ghost number, and no odd order has a constant since $(g,z)\mapsto(-g,-z)$ is a symmetry.

The ordinary polarized norm estimates of [the coefficient proof](WILSON_JOINT_POWER_COUNTING.md#1-claim-and-norms) therefore give, coefficient by coefficient,
$$
        N_r(h_s-h_s(0))\le C(1+\log r)^C r^{-2},\qquad
        |h_s(0)-d(g)|\le C(1+\log r)^C r^{-2} .
$$
Indeed the bare sources have bounded norm at one, each of the time sources in (6) of the joint flow uses a higher degree or a lower order of the mark after dropping constants, and the product cancels $r^3$ against the force. Use the degree factor $(u/r)^2$ from length $u$ since all nonconstant degrees are at least two. Bound the constant derivative by the degree-two norm and integrate it to define $d(g)$. This is the argument of [the product proof (5)](WILSON_SEPARATED_PRICE_EXPANSION.md#2-propagating-the-product) starting at unit length. Only the number of neighborhoods enters in the spatial maximum estimate. In particular the limiting coefficients of $d(g)$ are bounded uniformly in their relative locations.

Now apply the joint interpolation on a cube about the list through $R=B^{K+J+2}$ with $D_0=12(K+J+3)$, $N=\lceil4D_0+12\rceil$ and $\omega=1/20$ as in [the weak iteration](WILSON_JOINT_WEAK_ESTIMATE.md#1-parameters-and-claim). The integrated and Taylor errors are $O_p(B^{-D_0})$. For clarity the time-zero remainder is $O_p(B^{-(1-\omega)(N+1)})$ by the smooth derivatives. The derivative row at radius $r$ costs at most $C_p(1+\log r)^C r^3$ after ordinary substitutions, as each coefficient uses at most $n$ slots for $g^n$. Each residual term costs at most $C_p(1+\log r)^C B^{-(1-\omega)(N+1)}$. Thus the same time integral bounds as in [the actual product calculation](WILSON_SEPARATED_PRICE_EXPANSION.md#3-actual-products-and-exterior-information) suffice. At the terminal length, even dropping the gains $B^{-(1-\omega)n}$, the evaluated nonconstant cost and constant tail are $O_p((1+\log R)^C R^{-2})=O_p(b^{-J-1})$. Taking coefficients of $d(g)$ through $g^{2J}$ proves (1).

The leading coefficient is $d_0=A(I)$. For a fixed closed path $\gamma$, let $v_\gamma$ be its signed link counts, and take $A=1-\tfrac12\operatorname{Tr}U_\gamma$. Then
$$
                  d_1(A,\mathbf e)=\tfrac32 v_\gamma^t C v_\gamma .
$$
Indeed there are no bare terms below degree two in $g$, and the degree-two coefficient is half the square of the additive path integral of the scaled logs. This follows by expanding the quaternion product or differentiating its norm constraint at identity. At this order the interaction force cannot enter since it starts at positive order. Contracting with $C_s$ and taking the limit gives the formula. For conserved counts the longitudinal projection drops out, and the integral at zero momentum is finite in four dimensions. The estimates for a single plaquette after scaling by $b$ are sharper in [the separate mark argument](WILSON_ALL_ORDER_FACE_PRICE.md#1-statements).

