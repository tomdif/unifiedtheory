# Uniform Gaussian estimates for arbitrary stacks of APE2 and sym19 steps

25 December 2026 AST · Proof for review · [sym19 momentum formulas](WILSON_SYM19_ZONE.md) · [Earlier sym27 locality argument](WILSON_SYM27_LOCALITY.md) · [Application to the nonlinear posterior](WILSON_PIN_CASCADE.md)

## 1. Statement

At each dyadic step use either of the following averages before polar projection. The three weights are for the straight double, **each** signed one-axis staple and **each** ordered signed two-axis staple on distinct transverse axes. A staple follows its transverse steps, takes the double and retraces the transverse path in reverse order.
$$
          (w_0,w_1,w_2)=(4,1,0)/10
                        \quad\text{or}\quad (40,4,3)/136 .
$$
They are APE2 at relative weight $1/4$ and the sym19 map in Route B Wave 28. Let $P_i$ denote the flat linearization on link fields, so these path sums are now signed sums of links. Use counting norms and one color, or the direct sum of three copies. Write $d$ for curl and $\nabla$ for site gradient. The first estimate is
$$
 \boxed{\quad
      \|P_i^* v\|_2^2\le\kappa_i\|v\|_2^2
         \quad(\nabla^*v=0),\qquad
          \kappa_{\rm APE}=14/25,\quad
          \kappa_{\rm sym19}=9056/18496<1/2 . \quad}                \tag{1}
$$
It includes the constant modes and is independent of volume. [Section 7](#7-sharp-constants-and-a-momentum-saving) sharpens the second constant to $110/289$ and proves the leading constants there optimal.

Take any sequence of these maps with penalties $\alpha_-\le\alpha_i\le\alpha_+$ for fixed $0<\alpha_-\le\alpha_+<\infty$. For $j$ steps define the flat cost
$$
   \mathcal E_j(x)=\|d x_0\|_2^2+
           \sum_{i<j}\alpha_i\|P_i x_i-x_{i+1}\|_2^2 .
$$
Its minimum with $x_j=y$ fixed is $\langle y,K_j y\rangle$. The following constants are independent of the order, depth and grid sizes.
$$
  c\,d^*d\le K_j\le C\,d^*d,\qquad
          \sum_a e^{\rho |a|_1}\|K_j(a)\|\le C .                      \tag{2}
$$
An infinite-grid convolution is periodized for the finite claims. The exponential estimate uses the grid of $K_j$. In particular $\|d x_i\|_2^2\le C\mathcal E_j(x)$ at every earlier level. There is an exact triangular factorization of $\mathcal E_j$ in elementary fixed trees. Its diagonal inverse square roots, their inverses and the conditional interpolation matrices have uniform exponentially summable kernels on their own scales. In §6 we also prove a polynomial bound in the **number of steps** on the sup norms of products of these interpolation matrices.

These estimates are quadratic. In particular (1) acts on the adjoint of the direct linear observation. The conditional **minimum energy lift** and the projected coefficient $C_0$ of the zone test concern different operators.

[Extension with time reflection](WILSON_PIN_REFLECTION.md#2-sharp-constants-with-time-reflection). The conclusions (2)–(6) also allow Route B's full plane rule and the plane-preserving sym27 rule interleaved in any order. Their sharp constants in (1) are $3/4$ and $1/2$. Use $\kappa=3/4$ throughout the estimates for the enlarged family.

## 2. Combining the connectors

Write a coarse edge value as $v_\mu(a)$ at its base $a$ and set $\delta_\mu v_\mu(a)=v_\mu(a)-v_\mu(a-\hat\mu)$. Thus $\sum_\mu\delta_\mu v_\mu=0$. For edges of fine orientation $\mu$, group them by the parity of their transverse coordinates. For each such transverse position there is a positive $\mu$ edge leaving the even longitudinal layer and a positive $\mu$ edge ending on that layer. These are the two members of a pair.

At all transverse coordinates even, the straight contribution to the leaving edge is $w_0 v_\mu(a)$. The outward first steps of staples and their returns contribute
$$
     c_1\sum_{\nu\ne\mu}\delta_\nu v_\nu(a)
       = -c_1\delta_\mu v_\mu(a),\qquad c_1=w_1+4w_2 .
$$
Indeed after a specified first transverse step two other axes, each with both signs, are available. On the arriving edge the result is $w_0 v_\mu(a-\hat\mu)+c_1\delta_\mu v_\mu(a)$. Each member uses nonnegative combinations of translations of $v_\mu$ of total weight $w_0$ since $c_1\le w_0$. The squared cost of the pair is at most $2w_0^2\|v\|^2$ after summing orientations and bases.

With just coordinate $\nu\ne\mu$ odd, sum over the two coarse bases abutting that midpoint. At either base the leaving contribution is
$$
 w_1 v_\mu(a)+w_2\sum_{\ell\ne\mu,\nu}\delta_\ell v_\ell(a)
       =w_1 v_\mu(a)-w_2\delta_\mu v_\mu(a)-w_2\delta_\nu v_\nu(a).
$$
Here the connector uses $\mu$ as the second outward step. For the arriving edge start with $w_1 v_\mu(a-\hat\mu)$ and reverse the two difference signs. For either member and a fixed choice of abutting base, the first two terms have norm at most $w_1\|v_\mu\|$ after combining translations. The last has norm at most $2w_2\|v_\nu\|$. Sum first in the Hilbert direct sum over the ordered distinct pairs $(\mu,\nu)$ and both members. The two orientation arrays each repeat a component six times. Including both bases by the triangle inequality gives squared cost at most $24(w_1+2w_2)^2\|v\|^2$.

With exactly two odd transverse coordinates there are four abutting bases, two path orders and no connector terms. The cost is at most $2\cdot3(8w_2)^2\|v\|^2$. No other edge contributes. Thus
$$
             \kappa=2w_0^2+24(w_1+2w_2)^2+384w_2^2 .
$$
Substitution proves (1). The adjoint carries a divergence-free input to a divergence-free output because path differences telescope on gradients. In fact $P_i\nabla f=\nabla(f|_{\rm even})$. This makes the gain multiplicative along a stack, even with different choices of the map.

## 3. The minimum and its real spectral bounds

Use real midpoint coordinates for the Fourier symbols of [the zone calculation, §2](WILSON_SYM19_ZONE.md#2-four-dimensional-matrices). For coarse momentum $k$, set $r(k)_\mu=\sin(k_\mu/2)$, $S(k)=r^t r$, $\ell(k)=4 S(k)$ and $\Pi(k)$ equal to projection off $r$ at real nonzero $k$. The 16 aliases have $p=k/2+\pi e$, adjusted by whole periods as needed. Write $P(k,p)$ for the single normalized alias matrix. The $1/4$ in the orthonormal cell transform is included. The following simple facts suffice.

* $P(k,p)r(p)=r(k)/4$ with signs adjusted for the midpoint convention. This is the gradient identity.
* On the low branch $p=k/2$ near zero, $P(k,p)=I/2+O(|k|^2)$. The two longitudinal steps give the cosine factor, and the signed transverse sum makes the connector start at order two. Equivalently use the formulas of the zone proof with $g_{ij}=1/10$ for APE2 and its displayed $g_{ij}$ for sym19.
* The matrices are real on real momenta in these frames. Changes of a whole period on an intermediate grid give diagonal signs on the input and inverse signs on the output that cancel. The symbols are finite trigonometric polynomials in the input momentum in the corresponding frames.

At nonzero $k$ use a covariance representative $C_i$ whose compression to the transverse space is the inverse of $K_i$ there. The elementary quotient least-squares calculation gives
$$
 C_0(k)=I/\ell(k),\qquad C_{i+1}(k)=\alpha_i^{-1}I+
       \sum_p P_i(k,p) C_i(p) P_i(k,p)^t .                           \tag{3}
$$
To see this minimize the cost of an input and a free error of price $\alpha_i$ mapping to the transverse output. The least cost matrix is the inverse of the product of the map, inverse input price and adjoint on that space, with the error represented as another input. The remaining longitudinal output is attainable for free by extending site gradients from the retained grid. The same gradient identity makes the representative immaterial. At zero momentum constant links can be lifted for free by halving at each earlier step, giving $K_i(0)=0$.

Write $\kappa=14/25$. By (1) the compression of $\sum_p P P^t$ is at most $\kappa I$. The compression of
$$
                       \sum_p\frac{\ell(k)}{\ell(p)}P P^t
$$
lies between $(1-C_0'\ell(k))I$ and $(1+C_0'\ell(k))I$ for a fixed $C_0'$. Indeed close to zero the low term is $I+O(|k|^2)$ since $\ell(k)/\ell(k/2)=4+O(|k|^2)$, and all other terms are $O(|k|^2)$. Away from zero use compactness. Consequently for all $i$ on transverse vectors,
$$
              c I\le\ell(k)\Pi C_i\Pi\le(1+C\ell(k))I .
$$
The upper induction uses $C\ge(C_0'+1/\alpha_-)/(1-\kappa)$ and the lower one uses $0<c\le1$ with $cC_0'\le1/\alpha_+$. This proves the first part of (2).

## 4. A uniform complex strip

Here are details of the analytic step. A direct estimate on the rescaled array of all aliases in the [sym27 proof](WILSON_SYM27_LOCALITY.md) could grow with depth for the present constants. Instead split that array according to the last nonzero binary digit of the alias, reading from the output towards the input.

Let $R(k)v=r(k)\wedge v$. For any $a$ outer steps with alias frequencies $p=(k+2\pi l)/2^a$ write $L_{a,l}$ for their product from this alias, with $L_{0,0}=I$. Take in each coordinate $-2^{a-1}\le l<2^{a-1}$ at $a\ge1$. The normalized operator bound on the whole horizontal array is
$$
             \|[R L_{a,l}]_l\|\le 2\kappa^{a/2}                        \tag{4}
$$
at every real $k$, by (1) applied successively to the adjoint, since $R^t$ gives transverse vectors. One may use periodic grids and density in momentum to get this for all real points. At complex arguments in any bounded strip in imaginary directions the right side needs just a constant multiplier. Indeed the frequencies in each component of $k$ are uniformly bounded, by a finite constant times $1+\sum_{h=1}^a 2^{-h}$, and have a common rational denominator. For scalar matrix elements between unit vectors, write the Laurent polynomial in $\exp(i k_i/N)$ for a common denominator $N$. Multiplication by its maximal degree monomial in the appropriate direction and the disk maximum principle give a factor $e^{C|\Im k_i|}$, one coordinate at a time. This argument bounds the whole array without summing the columns. The signed conventions or the order of aliases do not change (4).

Unroll (3). The noise terms after multiplication by $R$ and $R^t$ are bounded by $C\sum_{a\ge0}\kappa^a$ in a fixed strip. They are analytic. The original field contribution has denominators $\ell((k+2\pi l)/2^j)$. Use
$|\Re k_i|\le\pi+\epsilon$, $|\Im k_i|\le\epsilon$ for small fixed $\epsilon$. For every $l\ne0$ choose the least $a\in[1,j]$ such that
$-2^{a-1}\le l_i<2^{a-1}$ for every component. At that alias the first $a$ matrices use exactly $L_{a,l}$, and all remaining $j-a$ matrices follow the branch of successive halvings starting at $(k+2\pi l)/2^a$. This follows also by reducing $l$ modulo $2^h$ at each earlier $h$. The tail has norm $\le C 2^{-(j-a)}$ by the low expansion and a geometric sum, since the starting momentum is bounded. Also
$$
      \Re\ell((k+2\pi l)/2^j)\ge c\,4^{a-j}.
$$
Indeed some $|l_i|\ge 2^{a-2}$ for $a\ge2$, and for $a=1$ some component is $-1$. Its real distance from $2^j 2\pi\mathbb Z$ before division is at least $c 2^a$, including the negative end of the representative interval. Use the real sine chord bound and $\Re\sin^2(u+iv)\ge\sin^2u-\sinh^2 v$ after division. The numerator tails and the reciprocal denominators therefore have bounded combined norm as a **block diagonal** between two arrays from (4). Each group costs $C\kappa^a$. This proves a uniform analytic bound for the sum over nonzero aliases after the two curls.

Thus locally around zero,
$$
      C_j=W/D+V,\qquad
      B=2^j L_{j,0},\quad W=B B^t,\quad D=4^j \ell(k/2^j),
             \qquad H=R V R^t
$$
where $H$ is uniformly bounded and analytic. Here $D$ denotes just this denominator. Also $B=I+O(|k|^2)$, $D=O(|k|^2)$ and $r^t W^{-1}r=D/4$, since $B r(k/2^j)=r(k)/2^j$. Away from a fixed real neighborhood of zero the same estimates give a uniform bound on $R C_j R^t$ on a narrower strip.

For precision at zero one needs to avoid division by a complex null quadratic. Use [the analytic lifting identity](WILSON_SYM27_LOCALITY.md#4-reconstructing-the-precision-through-zero) in the local coordinates $r$. The symmetric representative
$$
   \widehat V_{bl}(r)=\int_0^1 t^2(1-t)
              \sum_{a,c}(\partial_a\partial_c H_{ab,cl})(t r)\,dt
$$
has $R\widehat V R^t=H$ and is bounded on a smaller ball by Cauchy. For the identity, project a homogeneous degree $n$ part of $V$ off all $r f^t+f r^t$ in the inner product of squared monomial norms $\beta!$. This kills its divergence, preserving $H$. Applying the two divergences to $H$ then gives $(n+4)(n+3)$ times the projected matrix by the product rule and Euler's formula. The integral divides by this factor. The starting $V$ for any fixed finite depth is analytic there.

Set $U=W+D\widehat V$. The inverse transverse compression extended by zero is
$$
       K_j=D U^{-1}
          -\frac{4 U^{-1} r r^t U^{-1}}{1-4 r^t W^{-1}\widehat V U^{-1} r}.
$$
This follows by eliminating the gradient component from $D U^{-1}$ and using the identity for $W$. Both inversions are regular on a fixed ball. On the complement use $R^tR=S\Pi$ and invert $\Pi C_j\Pi+I-\Pi$, subtracting $I-\Pi$ afterwards. The real spectral bounds in §3 and the analytic estimates away from zero give a uniform complex neighborhood for this operation. The formulas agree by analytic continuation. In starting-site frames the symbol is periodic. Shifting Fourier contours now proves the exponential part of (2).

## 5. One square completion at each level

Use the intra-cell tree in each $2^4$ cell with its root at the even site of the next grid. Put the 15 tree entries to zero and let $E_i$ be the inclusion of the remaining entries by filling these zeros. This choice of representatives does not affect minimization over the previous level for any given next field. The discarded gradients vanish at the retained sites, so leave $P_i$ unchanged, and $K_i$ annihilates them. Let
$$
 H_i=E_i^t(K_i+\alpha_i P_i^t P_i)E_i,\quad
      T_i=H_i^{-1}\alpha_i E_i^tP_i^t,\qquad S_i=H_i^{-1/2}.
$$
Both sides of $c I\le H_i\le C I$ hold uniformly. In the tree, each free entry is a tree transport within the cell or between two neighboring anchors. The additive word reduces to zero or the straight double by finitely many square moves. The difference from the path mean is bounded by finitely many nearby curls. Hence $\|x\|^2\le C(\|d E_i x\|^2+\|P_i E_i x\|^2)$ by bounded overlap. Now use (2).

These matrices are periodic in the grid of the next-level cells. By (2) the symbols of $H_i$ are analytic and uniformly bounded on a fixed strip. This follows directly by reindexing pairs of fine sites into cell differences and corner labels. Thus $S_i,S_i^{-1},T_i$ have uniform exponential summability there. For example after scaling $H_i$ by a large constant, the norm of identity minus this multiple is uniformly below one on real momenta and remains so on a smaller strip by Cauchy. The binomial series then converge on that strip. The same holds for $(S_i-\eta I)^{1/2}$ with any sufficiently small fixed $\eta>0$ by the same argument applied to $S_i$.

For red variables $\xi_i$ and full fields $x_i=E_i\xi_i$ at $i<j$ the exact completion is
$$
      \mathcal E_j(x)=\langle x_j,K_j x_j\rangle+
          \sum_{i<j}\|S_i^{-1}(\xi_i-T_i x_{i+1})\|^2 .                \tag{5}
$$
To verify it complete the square with Hessian $H_i$ at each step. The minimized residual is $K_{i+1}$ by definition. In particular at $x_j=0$ the triangular map $\xi_i=T_i E_{i+1}\xi_{i+1}+S_i u_i$ whitens the action, with the first term omitted at the last step.

## 6. Sup norms along a chain

Put $J_i=E_i T_i$. For all $l<h$ on the infinite grids and by periodization,
$$
         \|J_l\cdots J_{h-1}\|_{\infty\to\infty}
                              \le C(1+h-l)^3 .                        \tag{6}
$$
Here the color-vector norm is Euclidean and the link norm is the supremum. To see this first take a finitely supported $y$ at level $h$, and extend down by all minimizing interpolations. The total energy from level zero is at most $C\|y\|_2^2$ by (2) and (5), so $\|d x_i\|_2$ and $\|P_i x_i-x_{i+1}\|_2$ are at most $C\|y\|_2$ for every $i<h$. The local word argument of §5 gives a pointwise estimate for each $x_{i,e}$. Its difference from **one** entry at level $i+1$, or from zero for an internal edge, is bounded by $C\|y\|_2$. In particular the coefficient on the inherited entry is one. Follow the unique parents to get $|x_{l,e}|\le C(1+h-l)\|y\|_2$.

For the row starting at $e$, measure distance from its position projected to the $h$ grid. Its absolute kernel sum with a fixed sufficiently small exponential weight is at most $C_1^{h-l}$ by multiplication of the one-step estimates of §5. In fact each step contributes its displacement in its own cells times a factor at most one when measured on the last grid. Thus beyond radius $C_2(1+h-l)$ the absolute row tail is at most $Ce^{-c(1+h-l)}$ by choosing $C_2$ large. Inside this radius the input of supremum norm one has $2$-norm at most $C(1+h-l)^2$. The preceding pointwise estimate proves (6). Periodization can only decrease absolute row sums. These arguments on the infinite grids follow either from Fourier Plancherel or from the finite tori followed by increasing the periods, since the number of matrices in any given product is finite.

The power in (6) is deliberately loose. It prevents an exponential loss in the number of scale changes when triangular coordinates are used in the [conditional comparison](WILSON_PIN_CASCADE.md).


## 7. Sharp constants and a momentum saving

One can improve (1) and quantify the equality case. Write $d_\mu v_\mu=v_\mu(\cdot)-v_\mu(\cdot-\hat\mu)$ and use $d_\nu$ on all components in the same sense. On divergence-free fields,
$$
 \boxed{\begin{aligned}
 \|P_{\rm APE}^*v\|^2
   &=\frac{14}{25}\|v\|^2-\frac1{100}
      \left(6\sum_\mu\|d_\mu v_\mu\|^2+
                           2\sum_{\nu\ne\mu}\|d_\nu v_\mu\|^2\right),\\
 \|P_{\rm sym19}^*v\|^2
   &\le\frac{110}{289}\|v\|^2-\frac1{18496}
      \left(672\sum_\mu\|d_\mu v_\mu\|^2+
                        288\sum_{\nu\ne\mu}\|d_\nu v_\mu\|^2\right).
 \end{aligned}}                                                       \tag{7}
$$
Both leading constants are attained by constant fields. This is an improvement over the coarse estimate of §2 and its upper bounds used in the proof.

Here is the computation in integer numerator units, before dividing by $10^2$ or $136^2$. Write $(a,b,c)=(4,1,0)$ or $(40,4,3)$ and $r=b+4c$. The pair of parity-zero terms in §2 costs exactly
$$
                  2a^2\|v\|^2-2r(a-r)\sum_\mu\|z_\mu\|^2,\qquad
                         z_\mu=d_\mu v_\mu .
$$
Use the squared norm of the two convex combinations of the forward and backward translates. For APE2 each one-odd term is a sum of two unit translations, so both members for the ordered pair $(\mu,\nu)$ cost $2(4\|v_\mu\|^2-\|d_\nu v_\mu\|^2)$. This proves the first identity.

For sym19 first bound the sum over the two abutting bases by twice the sum of their squares. The leaving and arriving expressions at one base have common half sum $b(v_\mu+v_\mu(\cdot-\hat\mu))/2$ and half difference $(b/2-c)z_\mu-cz_\nu$. Thus the total for parity one is bounded by
$$
        8\sum_{\mu\ne\nu}\left[
          16(\|v_\mu\|^2-\|z_\mu\|^2/4)+\|z_\mu+3z_\nu\|^2\right]
          =384\|v\|^2+96\sum_\mu\|z_\mu\|^2 .
$$
For the equality use $\sum z_\mu=0$, giving $\sum_{\mu\ne\nu}\|z_\mu+3z_\nu\|^2=24\sum_\mu\|z_\mu\|^2$. Parity zero has already saved $768\sum_\mu\|z_\mu\|^2$.

At parity two with odd coordinates $\nu,\rho$ the Fourier cost for component $\mu$ on a single mode is exactly
$$
               8 c^2 (4-x_\nu)(4-x_\rho)|v_\mu|^2,\qquad
                          x_\nu=4\sin^2(k_\nu/2).
$$
Indeed the four abutting bases give two independent translation sums, each with squared multiplier $4-x_\nu$ or $4-x_\rho$. Since $0\le x,y\le4$, one has $16-(4-x)(4-y)\ge2(x+y)$. Each transverse direction occurs in two of the three unordered pairs. This saves at least $288\sum_{\nu\ne\mu}\|d_\nu v_\mu\|^2$ out of $3456\|v\|^2$. Adding gives (7) since $3200+384+3456=7040$. All inequalities at constant input are equalities.

## 8. Independent checks

[Script](scripts/wilson_ape_cascade.py) · [Data](data/wilson_ape_cascade.json)

The integer stencil calculation constructs full ordered paths, checks all 64 oriented input positions of each map and restores the divergence terms to compare identities on **unrestricted** inputs. The separate Fourier and two-stage tree calculations compare all four kernel orders at two twists of a side-four cell. The largest precision discrepancy was below $2.7\,10^{-13}$ in Frobenius norm, and the relative cost residual was less than $4.4\,10^{-15}$ on forty trials. This checks (5) with nonzero terminal fields. Floating checks do not establish the uniform strip or any interacting-law estimate.

[Lean audit](UnifiedTheory/Audit/WilsonApeCascade.lean) · [Axiom replay](scripts/CheckWilsonApeCascade.lean). The 21 statements cover the parity identities, gradient savings, scalar recursions and several inequalities used in [the nonlinear extension](WILSON_PIN_CASCADE.md). The decomposition into stencils, analytic estimates and probabilistic argument are on paper.
