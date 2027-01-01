# Removing positive powers of length at arbitrary fixed order

29 December 2026 · Proposed proof for review · [Local flow](WILSON_JOINT_LOCAL_FLOW.md) · [Gauge identity](WILSON_REGULATED_GAUGE_IDENTITY.md) · [Use with sampled fields](WILSON_JOINT_WEAK_ESTIMATE.md)

## 1. Claim and norms

Use [the joint flow (4)](WILSON_JOINT_LOCAL_FLOW.md#2-bare-functions-and-finite-polynomials). Fix an arbitrary finite truncation order. Write $r=2^s$ and use $\lesssim_{\log}$ for inequalities allowing $C(1+\log r)^C$ with dependence on the fixed orders only. We claim the following bounds separately for each coefficient in $g$, $\tau$ and field degree, omitting the powers of $g,\tau$:
$$
 \boxed{\begin{aligned}
   N_r(F_s)&\lesssim_{\log} r^{-3},\\
   N_r([Qc]_s)+N_r([\tfrac12[c,c]_g]_s)&\lesssim_{\log} r^{-2},\\
   N_r([X_f]_s-[X_f]_s(0))&\lesssim_{\log} r^{-4}\quad(\tau=0).
 \end{aligned}}                                                       \tag{1}
$$
The degree zero coefficients of the price converge as $r\to\infty$ with error $\lesssim_{\log} r^{-4}$.

Take each component separately and polarize all slots of each species. This means ordinary multilinear coefficients, symmetric on bosonic slots and alternating within each kind of ghost, ordered for example by $x,c,\bar c$. Equivalently, for independent ordinary smooth inputs in odd slots give each a separate odd scalar and extract their ordered product. Factorials in either convention cost constants depending only on degree. Define $N_r$ by taking the supremum over output locations and these ordinary inputs with all differences of orders $j=0,1,2$ bounded by $r^{-1-j}$. Denote that input ball by $\mathcal B_r$. The ambient fields can be arbitrary in direction, with no transversality imposed. Use the infinite lattice, or a torus with side sufficiently large relative to $r$ and the fixed orders. For degree $k$,
$$
                N_r(h)\le (u/r)^k N_u(h),\qquad 1\le u\le r.         \tag{2}
$$

At time $v$ of length $u=2^v$ the following bounds apply to rows of local polynomials $h$ and fields of such polynomials $q$:
$$
 \begin{aligned}
  N_u(L_{\dot A_v}h)&\lesssim_{\log} N_u(h),\\
  N_u(\mathcal D_{\dot A_v}(h,q))&\le C u^3 N_u(h) N_u(q).
 \end{aligned}                                                       \tag{3}
$$
For the first inequality fill a contracted pair of slots by the same real Gaussian of covariance $\dot C_v$ or $\dot G_v$. For odd slots this uses one $c$ and one $\bar c$ with the prescribed sign. The supremum of the input norm on the required $O(u)$ neighborhood has fixed moments $O(\sqrt{1+\log u})$ by the variance bounds on differences through order two and a union bound. A smooth cutoff with differences $O(u^{-j})$ may be used outside that neighborhood. For the second inequality use the absolute derivative sums on $\dot A_v$. Each block maps a sup-norm-one field to $C u^3\mathcal B_u$. In particular the matrix row given by a derivative of $h$ followed by the corresponding covariance has absolute sum at most $C u^3 N_u(h)$ after all other polarized inputs are supplied. This follows by duality against arbitrary real sup-norm-one vectors. All reorderings and splits of the external slots in (3) cost bounded factors. Positivity of the odd algebra is never used.

We use two refinements of (2) for a multilinear form of range $C u$ at an output with center $o$. Coordinates of links use their midpoints. Each input in $\mathcal B_r$ can be locally written as
$$
                      x(y)=c+h\cdot(y-o)+w(y)
$$
with the three terms in $C(u/r)^j\mathcal B_u$, for $j=1,2,3$ respectively, on that neighborhood. The constant $c$ has size $O(1/r)$ and the slope size $O(1/r^2)$, chosen independently of $u$ with the same center. Use values and forward differences at the closest fixed base points for each species and direction, adjusting for the displacement as in [the affine estimate](WILSON_RUNNING_FORCE_BOUNDS.md#3-removing-the-constant-and-affine-parts). The error has differences bounded by $C u^{2-i} r^{-3}$ for $i=0,1,2$ by summation along coordinate paths. Smoothly extending the terms with cutoff at distance $O(u)$ proves the ball statements. Thus killing the all-constant contribution gains one factor $u/r$. If also every term with exactly one slope and otherwise constants vanishes, the gain is $(u/r)^2$. These gains apply to each **source** in time, including the bare value at $u=1$. When cancellation on constants holds only for the total at time $s$, we leave out the same constants for every source and restore the total on them at the end.

## 2. Induction for forces and the two insertions

Induct on the ordered pair $(n,e)$ of powers of $g,\tau$ as in [the support argument](WILSON_JOINT_LOCAL_FLOW.md#3-support-degree-and-symmetries). At that pair first handle both insertions (5) there. They start in positive $g$ degree, so each force used in their product terms has strictly smaller $g$ degree. All nonzero force orders are positive in the pair ordering. Within an order use decreasing field degree, so the contribution from $L$ is already bounded. By (3) every source has norm $\lesssim_{\log} u^{-2}$. The bare terms at unit scale have bounded norm. For degree $k\ge2$, (2) suffices after integration since $(u/r)^k u^{-2}\le r^{-2}$. For the two-ghost insertion there are no lower degrees by ghost number. A linear term of the link insertion has only a vertex ghost and kills constants by inversion about the output midpoint. This holds for all its sources since the output changes sign under inversion and the constant input does not. The first gain above gives the same bound after integration. This proves the second line of (1) at this order.

For the force use (3) with the strictly preceding orders in its products and the bound at the higher field degree for the $L$ term. Thus all time sources at the current degree have norm $\lesssim_{\log} u^{-3}$. The bare term is bounded at length one. For $k\ge3$ use (2), gaining at worst a logarithm on integration. For $k=2$ all sources kill constant inputs. For link output there are either two link inputs or a ghost and an antighost, so inversion changes the output sign only. For vertex output there is one link and one vertex input and inversion changes the input sign only. The additional factor $u/r$ gives the claimed $r^{-3}$ bound for $k=2$.

At degree one, inversion about the output kills the slope term for both types of output. In the vertex case the linear map on the incoming ghost kills constants as well. In fact the underlying action bilinear $\bar c^t J c$ satisfies $\mathbf1^t J=0$ componentwise in color by the constant antighost shift. Translation invariance gives $J\mathbf1=0$ too. Apply this to the action at time zero and its full time derivative, including at order $\tau$. This proves the estimate for linear vertex forces. The remaining linear link force $A x$ is a convolution of range $O(r)$. By integrating its sources after omitting constants we have already shown
$$
  |(Ax)_e-A(0)c_e|\lesssim_{\log} r^{-3},\qquad x\in\mathcal B_r,    \tag{4}
$$
where $A(0)$ is the zero momentum matrix and $c_e$ is the constant in the affine fit at link $e$ for each input direction. Here $A$ denotes only the linear coefficient of the indicated order, distinct from the covariance $A_s$.

## 3. The only missing constant

By common color rotations $A(0)$ is scalar in color in each pair of directions. Individual coordinate reversals force all off-diagonal direction blocks to vanish. Fix one direction $\mu$, a unit color $v$ and a wave with only momentum $p$ in direction $\mu$, $1/(2r)\le p\le 1/r$, on an arbitrarily large periodic cube. Put
$$
             \omega(y)=r^{-1}v\cos(p y_\mu),\qquad x=rD\omega .
$$
Then $\omega,x\in C\mathcal B_r$, $Hx=0$, and $|D\omega|_\infty\le C r^{-2}$. Furthermore the spatial average of $|x|^2$ is $2\sin^2(p/2)\ge c r^{-2}$. Only direction $\mu$ occurs and we may take $c_{e,\mu}=x_e$ for that output in (4).

Evaluate [the gauge identity (2)](WILSON_REGULATED_GAUGE_IDENTITY.md#1-statement) with external field $t x$ and test $\omega$. Extract the coefficient of $t$ and the current order in $(g,\tau)$. After division by the number of sites, each term other than $(Ax)\cdot D\omega$ has magnitude $\lesssim_{\log} r^{-5}$. Here are the bounds.

* In the product with $M B_s$ the force has strictly smaller $g$ order since $B_s$ starts with $g$. Use the induction bound $r^{-3}$, the absolute row sum $C$ of $M$, and the insertion bound $r^{-2}$. Coefficients in $t$ may be taken directly by field degree.
* For the first trace evaluate each output derivative on the corresponding **column of $M$**. This input lies in $C r^{-3}\mathcal B_r$ by the [filter estimates](WILSON_SMOOTH_LINK_SHELLS.md#2-bounds). Thus the response costs $\lesssim_{\log} r^{-2}r^{-3}$ per row. In particular there is no sum over unweighted input sites after this estimate. The second trace is the two-ghost insertion on $\omega$ and one such vertex column, with exactly the same bound. Cyclic order in the trace permits the column formulation.

Both insertion bounds at this very order were proved before the force estimate. Now let $a_\mu$ be the diagonal entry of $A(0)$ in direction $\mu$. By (4), the missing term per site is $a_\mu$ times the average of $|x|^2/r$, up to $O_{\log}(r^{-5})$. We obtain
$$
                         |a_\mu|\lesssim_{\log} r^{-2}.               \tag{5}
$$
This proves the linear link bound and finishes the induction. The argument uses no infinite-cutoff Taylor coefficient or interchange between a momentum limit and a divergent series.

## 4. A single plaquette

Set $\tau=0$ and let $h_s=[X_f]_s$. Integrate (6) of the joint flow by increasing $g$ order and decreasing degree. Since the force now starts in strictly positive $g$ degree, (3) gives bounds $\lesssim_{\log} u^{-4}$ at each step on all sources of positive degree in the fields. The constant part of $h_s$ is never needed in their products. Degrees at least four use (2). At degree three each monomial has odd link count by ghost number, so inversion about the face center kills constants. At degree two, inversion kills a single slope with the other slot constant. A ghost bilinear also vanishes on constants by the antighost shift. In all these applications the symmetry holds on each whole time source.

For the two-link part on constants use the force result at order $\tau$. For a constant array $c$ of link inputs, translation invariance and (4) of the joint flow give
$$
                  h_{s,2}(c,0,0)=\tfrac12 c\cdot A_{\tau}(0)c ,
$$
where the degree-two subscript refers to fields, the force matrix uses the orientation of $f$, and the inner product is over directions and colors at one site. Indeed the orientation sum of the marks is the $\tau$ coefficient of $V_s$ and its quadratic part is one half the pairing with the linear force. Divide by the number of sites. Thus (5) gives $\lesssim_{\log} r^{-4}$ on the fitted constants with sizes $O(1/r)$. Every other quadratic contribution gains $(u/r)^2$ beyond (2) by the affine estimate. This proves the third assertion of (1).

Finally the constant in the flow of $h_s$ comes only from $L_{\dot A_s}$ on degree two, since $F_s(0)=0$. Its absolute value at any fixed order is $\lesssim_{\log} r^{-4}$ by (1) and (3). Integrating in $s$ to infinity proves the claimed convergence. Constants of odd $g$ degree vanish by simultaneous sign reversal of $g$ and all fields, which preserves every covariance, the bare action and the price. At order zero the insertion is
$$
              \tfrac12|(dx)_f|^2+\tfrac32(d C_s d^*)_{ff}
$$
using the one-color matrix entry in the constant. Its limiting constant is $3/4$ by symmetry and rank of the free curl projection.

The constants in these estimates may depend arbitrarily on order. The proof only gives bounds for each fixed coefficient. Controlling the sum through a number of scales proportional to $b$ would require further estimates.

