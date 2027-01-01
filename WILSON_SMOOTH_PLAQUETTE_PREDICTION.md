# Ordered tests and changes of variables on a full spatial angle slice

27 December 2026 · Proof for review · [Local lift](WILSON_LOCAL_PLAQUETTE_LIFT.md) · [Scores](WILSON_DIRECTIONAL_ANGLE_FISHER.md) · [Linear translations](WILSON_ANGULAR_SHIFT_CONSEQUENCES.md)

## 1. Earlier data in every test

Use the complete spatial angles $r_i=h^{-1}\arccos\operatorname{Re}H_i$, the exterior $\mathcal O$, the local lifts $V_i$ and the real scores $\xi_i$ from the linked proofs. Choose any **fixed** order of the $n$ spatial faces and write $\mathcal F_i=\sigma(\mathcal O,r_1,\ldots,r_{i-1})$. For bounded $\mathcal F_i$-measurable $a_i$ one has
$$
    \boxed{\displaystyle
          \mathbb E\left|\sum_i a_i \xi_i\right|^2
                                  \le C\sum_i\|a_i\|_\infty^2 .}        \tag{1}
$$
For a smooth spatial link reading $g$, put $L_i g=h V_i\cdot\nabla g$ and $\mathcal V(g)=\mathbb E\operatorname{Var}(g\mid\mathcal O)$. The bound gives
$$
       \boxed{\displaystyle
         \sum_i\|\mathbb E[L_i g\mid\mathcal F_i]\|_1^2
                                        \le C\mathcal V(g).}            \tag{2}
$$
In particular for $g=\phi(r)$ with $\phi$ smooth on the angle range, $L_i g=\partial_i\phi(r)$. There is no restriction on the frequency or on the number of angles in $g$. If $g$ is a gauge-invariant unit vector of the stationary positive one-tick transfer with spectral support in $[e^{-\lambda},1]$, the right side is at most $C(1-e^{-2\lambda})$. In this case the squared sum tends to zero uniformly for any order as $\lambda$ goes to zero. The same is true for a smooth vector of that norm in the full spectral subspace, by the one-tick bound. At a fixed finite lattice all vectors in this subspace are smooth by the smooth kernel.

For the proof, let $B_i$ be the output links of $V_i$. Conditional on all spacetime links outside $B_i$, the divergence identity at $i$ gives
$$
         \mathbb E[\xi_i\mid X_{B_i^c},(r_j)_{j\ne i}]=0,             \tag{3}
$$
where $X_{B_i^c}$ here includes the exterior. Indeed test (2) of [the score proof](WILSON_DIRECTIONAL_ANGLE_FISHER.md#2-divergences-in-the-gibbs-measure) against an arbitrary smooth function of the other angles and the fixed links. Its derivative along the lift vanishes by the right-inverse identity. Extend to bounded functions by approximation. With an extra factor $g$ the same reasoning gives
$$
              \mathbb E[a_i \xi_i g]=\mathbb E[a_i L_i g].
$$
For $j<i$, the product $a_i\overline{a_j}$ uses only angles other than $r_i$ and exterior variables. Whenever $\xi_j$ uses no links of $B_i$, (3) makes the corresponding cross term in (1) zero. As in the score proof, each index has a bounded number of possible neighbors in either direction. Cauchy and the uniform second moments of the scores give (1). Apply this estimate to the pairing with $g-\mathbb E[g\mid\mathcal O]$, using (3). Choose the complex phases of $a_i$ to take absolute values after conditioning on $\mathcal F_i$, and optimize deterministic magnitudes in the unit $\ell^2$ ball. This proves (2).

## 2. Ordered shifts

Let $p_{\mathcal O}$ be the complete angle density on $\mathbb R^n$ at fixed exterior, with its zero extension. For each $i$ let $a_i$ be a real measurable function of $\mathcal O$ and the earlier real coordinates, defined everywhere with $|a_i|\le b_i$ for deterministic nonnegative bounds. For each exterior set
$$
         T_t(y)_i=y_i+t\,a_i(\mathcal O,y_1,\ldots,y_{i-1}).
$$
This is an invertible triangular transformation preserving Lebesgue measure by iterated translation. Then
$$
      \boxed{\displaystyle
       \mathbb E H^2((T_1)_\#p_{\mathcal O},p_{\mathcal O})
                    \le C\sum_i b_i^2,}                               \tag{4}
$$
also valid for the expected squared TV distance. We use $H^2(p,q)=\int(\sqrt p-\sqrt q)^2$ and TV the supremum over events.

In fact for any such ordered coefficients $c_i$ bounded by $b_i$, (1), the score identity and conditional Jensen give
$$
       4\mathbb E\int
          \left|\sum_i c_i(\mathcal O,y_{<i})\,
                                      \partial_i\sqrt{p_{\mathcal O}(y)}\right|^2dy
                        \le C\sum_i b_i^2 .
$$
No derivative of $c_i$ occurs. Set $c_i(\mathcal O,y_{<i})=a_i(\mathcal O,(T_t^{-1}y)_{<i})$. This is still ordered. With $u=\sqrt{p_{\mathcal O}}$, start with the identity
$$
           u(T_1 y)-u(y)=\int_0^1\sum_i a_i(\mathcal O,y_{<i})
                                         (\partial_i u)(T_t y)\,dt .
$$
It holds for smooth $u$ by the line segment formula and in $L^2$ for Sobolev $u$ by approximation, using preservation of Lebesgue measure at each $t$ and boundedness of the shifts at the fixed lattice. No differentiability of the shifts is required. Square, use Jensen in $t$, change variables by $T_t$ and apply the last score bound. The left side integrated in $y$ is the Hellinger square in (4) by $T_1$. This proves the claim.

The shift cost is a sum of squared coordinate bounds. It can grow with the number of coordinates for shifts of fixed size. Also (2) concerns conditional averages of derivatives. A lower bound on these averages for all proposed soft states has not been obtained.
