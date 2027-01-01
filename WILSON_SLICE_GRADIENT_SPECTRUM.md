# An energy-window bound for the gradient and its adjoint on physical slices

27 December 2026 · Proof for review · [One-slice proof](WILSON_PREDICTABLE_SLICE_GRADIENTS.md) · [Companion transfer](WILSON_GRADIENT_FURTHER.md)

## 1. The whole spectral subspace

Use the [stationary convention](WILSON_CUT_ROTATIONS.md#1-statement). Let $P$ act on the gauge-invariant part of $L^2(\pi)$. It is the positive one-tick Markov transfer. Write $E_{[0,\lambda]}$ for the projection onto eigenvalues of $P$ in $[e^{-\lambda},1]$, including the vacuum. At fixed spatial volume and coupling this is a finite-dimensional space of smooth functions by compactness and the smooth kernel. Write $Q$ either for $\Pi_d$ of [the degree estimate](WILSON_PREDICTABLE_SLICE_GRADIENTS.md#1-statement), or the direct sum of the projections in (3) there. It acts on gradients with the specified coordinate frames. It need not commute with gauge averaging.

For $\lambda\ge0$,
$$
   \boxed{\displaystyle
    \|Q\nabla E_{[0,\lambda]}\|_{\rm op}^2
                     \le B_d(b)(1-e^{-2\lambda}),\qquad
       B_d(b)=27[6b+(d+2\sqrt{12 d b})^2].}                          \tag{1}
$$
This follows by taking the full range of the spectral projection in (1)–(3) of the one-slice proof and using $\|P f\|\ge e^{-\lambda}\|f\|$ on that space. Equivalently the compression of the positive quadratic form $\nabla^*Q\nabla$ to the subspace is bounded above by $B_d(b)(I-P^2)$ there.

For a vector field $a$ in the range of $Q$ take the adjoint in $\pi$. When smooth it is $\nabla_\pi^* a=-\operatorname{div}a-2a\cdot\nabla\log h$ with $h$ the positive vacuum wavefunction. Project onto invariants by $\mathcal G$. Then
$$
 \|E_{[0,\lambda]}\mathcal G\nabla_\pi^* a\|_2^2
            \le B_d(b)(1-e^{-2\lambda})\|a\|_2^2 .                    \tag{2}
$$
This is the adjoint inequality and holds in weak pairing for all such $a$. In particular the sum of squared projections on **all** the orthonormal states in the window has this bound, with no factor from the rank. At fixed lattice the complete weighted sum over nonconstant physical eigenstates $f_j$ with $P f_j=t_j f_j$ satisfies
$$
        \sum_{t_j<1}
        \frac{|\langle \nabla f_j,a\rangle_\pi|^2}{1-t_j^2}
                       \le B_d(b)\|a\|_2^2 .                         \tag{3}
$$
To see this apply the one-slice inequality to arbitrary finite linear combinations of the eigenstates in the sum, and use the norm of a linear functional with diagonal weights. Pass to the increasing sum. Smoothness holds on the positive spectrum. There is no kernel on the invariant sector, since the positive dot-product kernel has a positive coefficient on every monomial in its expansion and polynomials are dense. Multiplication by the positive half weight and the vacuum conjugation preserve injectivity. The top state is constant in $\pi$ and contributes zero.

For the full sequence of iterates, for smooth invariant $f$,
$$
               \sum_{j=0}^{m-1}\|Q_j\nabla P^j f\|_2^2
                       \le B_d(b)(\|f\|_2^2-\|P^m f\|_2^2)           \tag{4}
$$
by telescoping, with any allowed choices of projections of degree at most $d$ at the different times. This also holds for all $L^2$ readings if the projected derivatives are defined by bounded continuation of the dual forms of the one-slice proof.

## 2. Physical units and a necessary condition

Let $D$ be ticks per unit of physical time, tending to infinity, and $b=O(\log D)$. The spatial periods are arbitrary. For any fixed $A>0$ and any integer sequence $d=o(\sqrt D)$,
$$
                  \|Q\nabla E_{[0,A/D]}\|_{\rm op}=o(1).           \tag{5}
$$
Indeed $B_d(b)\le27(6b+2d^2+96db)$, and $1-e^{-2A/D}\le 2A/D$. This is a uniform statement about derivatives in round lattice units. For example, no normalized state in that physical window can have order-one pairing with a unit-norm vector test of the stated degrees, including adaptive tests in the indicated ordered class. Equation (5) does not assert a lower bound on the pairing of a normalized non-vacuum state with any test.

For a smooth invariant reading $F$ of unit norm, any $Q$ as above, and $E=E_{[0,\lambda]}$, one obtains
$$
     \boxed{\displaystyle
       \|(I-E)F\|_2\ge
          \left(\frac{\|Q\nabla F\|_2}{\sqrt{B_d(b)}}-
                                      \sqrt{1-e^{-2\lambda}}\right)_+.} \tag{6}
$$
In fact the one-slice bound applied to $F$ and orthogonal spectral decomposition also give the stronger squared inequality
$$
         \|(I-E)F\|_2^2\ \ge\
              \left(1-e^{2\lambda}
                       \left(1-\|Q\nabla F\|_2^2/B_d(b)\right)\right)_+ .
                                                                         \tag{7}
$$
Use $\|P F\|_2^2\ge e^{-2\lambda}\|E F\|_2^2$. For (6) apply (1) to $EF$ and the full inequality to $(I-E)F$ and take the triangle inequality. In particular for polynomial $F$ of degree at most $d$, take the actual full gradient in (6)–(7).

## 3. The missing converse

For each nonconstant $P$-eigenfunction of positive eigenvalue $t$ the quotient
$$
           \frac{\|Q\nabla f\|_2^2}{B_d(b)\|f\|_2^2}
$$
is at most $1-t^2$, even after taking the supremum over degrees and the allowed ordered projections with their corresponding denominators. A converse lower bound of $c/D$ on this supremum for every non-vacuum state below a fixed physical ceiling at all large spatial sizes would consequently suffice for a positive physical energy bound on those states. No such lower bound is implicit in (5). Gauge invariance alone does not force energy to be detected by low degrees in the marginal law. In particular the estimates allow scalar readings with a long-distance component and large gradient contribution concentrated entirely in their high-energy part.
