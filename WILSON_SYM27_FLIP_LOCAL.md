# A finite dual certificate for the sym27 Hessian with one reversed pin

23 December 2026 AST · Proof and integer replay · [Competing configuration](WILSON_SYM27_FLIP.md) · [W27-1B](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE27_PILLAR4_SUBCRITICAL_3D_SMEARED_AND_WEIGHTED_SCORE_WARD.md) · [Integer verification](scripts/wilson_sym27_flip_local.py) · [Witness](data/wilson_sym27_flip_witness.json.gz) · [Results](data/wilson_sym27_flip_local.json)

## 1. All rectangular periods

Use one actual 79-path polar sym27 step from a fine Wilson field, with action (1) of [the two-star example](WILSON_SYM27_FLIP.md). All coarse periods $L_i$ are integers at least two. The target has one negative link $e$, all others positive. Let $D$ be the fine curl, $P$ the derivative of the block at the identity, and $A$ a real fine link variation. Work first in one color. Put
$$
 H_\alpha=D^*D+\alpha P^*P,\qquad
 H_\alpha^{\rm flip}=H_\alpha-2\alpha P^*ee^*P ,
$$
where $e$ also denotes the unit vector on the reversed link. These Hessians are in unit-quaternion angular coordinates. The positive and negative pins have opposite Hessian signs because a normalized path average has squared length one and its imaginary part has derivative $P$. The full Hessian splits into three identical copies, since the quadratic trace at a central background is a Euclidean inner product on the Lie algebra. The identity is stationary.

**Certificate.** As quadratic forms, uniformly in all the above rectangular periods,
$$
  H_{18}^{\rm flip}\succeq 0.0046038363\,H_{18},\qquad
  H_\alpha^{\rm flip}\succeq 0.0000770939\,H_\alpha
                             \quad(0<\alpha\le18.3).                \tag{1}
$$
Both bounds allow the gauge kernel. The latter consists exactly of gradients with potential zero at the retained vertices, up to an additive constant. Indeed $D A=0$ implies path integrals on homotopic paths with fixed endpoints agree. Thus $PA=0$ forces the integrals along all the straight doubled edges to vanish. These include paths giving all four holonomy periods by concatenation. Integrating the closed form gives a single-valued potential constant on the retained grid. The converse follows by telescoping.

Consequently the identity orbit is a strict local minimum modulo fine gauge transformations equal to the identity on the retained vertices. To see the local assertion directly, fix a spanning forest of the fine graph rooted at the retained vertices, with exactly one retained vertex in each tree. Setting each tree link to one gives a smooth slice by successive gauge choices. There is no nonzero residual gradient of the stated kind in the slice. Positivity there and ordinary finite-dimensional Taylor expansion prove strictness. The gauge rotations at the retained sites are not all symmetries of a fixed target.

This certifies local stability independently of the numerical Bloch extrapolation. The [two-star computation](WILSON_SYM27_FLIP.md) rules out the use of (1) as a global-minimum criterion.

## 2. Duality with a compactly supported witness

For a fine two-chain $c$ and coarse one-chain $y$ it suffices to verify
$$
      D^*c=P^*(e-y).
$$
Indeed
$$
  2\alpha |(PA)_e|^2
     =2\alpha|\langle c,DA\rangle+\langle y,PA\rangle|^2
     \le \underbrace{2(\alpha\|c\|^2+\|y\|^2)}_{\ell_\alpha}
                            \langle A,H_\alpha A\rangle .            \tag{2}
$$
The same proof applies on a torus after pushing the chains forward. The boundary and the translated path sums commute with the quotient. Coefficients that coincide after periodic identification must be added **before squaring**.

Here is the integer representation. The matrix $P_0=384P$ is integral. An offset having $k$ nonzero coordinates has each ordered path weighted $2^{-3-k}/k!$, so its integer multiplier is $2^{3-k}6/k!$. The script reconstructs oriented path incidence on all 79 paths per direction and checks the sum of multipliers. The witness uses $N=10^{10}$, $c=C/(384N)$, $y=Y/N$. The checked equality is
$$
        D^* C=P_0^*(N e-Y) .                                         \tag{3}
$$
All terms of (3) and (2) are computed with Python integers or rational fractions. Run `python3 -B scripts/wilson_sym27_flip_local.py` and compare with the stored record. The default replay requires only the standard library. The compressed proposed integers are rounded, and a deterministic integer chain filling corrects the residuals. Only the final equality, support checks and squared norms matter for the proof. In particular an error in the filling method cannot validate a false equality. The optional generation mode uses a floating point sparse solve to propose integers and runs the same exact verification.

## 3. Sizes and folding

For $e$ in direction zero from the origin, the principal witness uses the fine vertex box
$$
                 [-2,4]\times[-3,3]^3 .
$$
It has 8208 nonzero fine faces and 135 nonzero coarse links after the integer repair. The unwrapped sums of squares are
$$
 \sum C_p^2=111041995131810089052576,\quad
 \sum Y_f^2=36189580990326393574.
$$
The fine support has coordinate diameters at most six and the coarse support at most three. Hence a coarse period of four or more gives no identification on that coordinate of the corresponding chain. In each direction it suffices to fold at coarse periods $2,3,4$, the last representing every larger period. The script evaluates all $3^4$ combinations, with fine periods doubled. Both maxima below occur at $(4,3,3,3)$ up to the period convention.

| Penalty | Upper bound on $\ell_\alpha$ |
|---|---:|
| $18$ | $0.9953961637$ |
| $183/10$ | $0.9999229061$ |

Since $\ell_\alpha$ increases in $\alpha$, these bounds prove (1). Permuting and translating the witness handles every choice of link. The same file also has separate witnesses on the small equal-side tori. These give $\ell_{22.35}\le0.9998880188$ on side two and $\ell_{18.5}\le0.9994769416$ on side three. No claim about the exact zero of the determinant is needed.

The principal certificate also holds on the infinite lattice for compactly supported variations, without folding. The nonzero global minimizer question is nonlinear even on a fixed finite lattice. A single reversed pin is also a different test from simultaneous arbitrary coarse targets.
