# An explicit bound on the order dependence in the joint Wilson flow

29 December 2026 · Proposed proof for review · [Joint flow](WILSON_JOINT_LOCAL_FLOW.md) · [Fixed-order proof](WILSON_JOINT_POWER_COUNTING.md) · [Growing-order use](WILSON_UNIFORM_JOINT_ITERATION.md)

## 1. Quantitative claim

Take the same polynomials, symmetries and one orientation parameter $\tau$ as in [the local equations (6)](WILSON_JOINT_LOCAL_FLOW.md#2-bare-functions-and-finite-polynomials). Denote the force by $F$, the two gauge insertions $[Qc]$ and $[\tfrac12[c,c]_g]$ by $B,T$, and the single-face insertion $[X_f]$ at $\tau=0$ by $h$. In this note $B$ as an insertion is distinct from the coupling notation in later notes. At order $g^n\tau^e$, $e=0,1$, set
$$
 d=n+e\quad(F,B,T),\qquad d=n+1\quad(h).
$$
Here $d$ is an order index, not the curl. We exclude the identically zero $d=0$ terms. Let $k$ be total field degree, and take components homogeneous separately in links, ghosts and antighosts. In every case $k\le d+1$. Set
$$
 {\cal P}=2+d+s,\qquad r=2^s,\qquad
    \Delta_F=3,\qquad \Delta_B=\Delta_T=2,\qquad \Delta_h=4 .
$$
We claim the following absolute bounds for each such coefficient $U_{d,k}$ of $U=F,B,T,h$ with $k\ge1$, without formal prefactors, using the ordinary polarized norm defined below:
$$
  \boxed{\begin{aligned}
      \text{range}(U_{d,k})&\le C d r,\\
      N_r(U_{d,k}) &\le (C{\cal P})^{256d} r^{-\Delta_U}.
  \end{aligned}}                                                       \tag{1}
$$
The powers are conservative. For the face coefficient of order $g^n$, $d=n+1$, we also get
$$
 \boxed{\begin{aligned}
      |[g^n]h_s(0)-c_n| &\le (C{\cal P})^{300d} r^{-4},\\
      |c_n| &\le (C(2+d))^{300d}.
 \end{aligned}}                                                       \tag{2}
$$
Here $c_n$ is the limiting constant in the single face calculation and is zero for odd $n$. All estimates are uniform in the auxiliary torus once the ranges fit, with the limit taken at each finite time for (2).

Use coefficients written as multilinear forms on ordered slots for each species, symmetric in even slots and alternating within each kind of odd slot, summing over all indices with **no further factorial outside**. Thus the tensor is the polarized derivative divided by the product of the factorials of the three counts. Use the supremum taken with independent ordinary inputs of the [smooth unit ball](WILSON_JOINT_POWER_COUNTING.md#1-claim-and-norms) in these slots. Multiplication of polynomials uses a signed reordering then normalized symmetry or antisymmetry in each species. The averaging costs at most one by the triangle inequality. Differentiating in one slot costs at most its species count. The earlier proof used arbitrary fixed-order conventions. This one choice avoids counting factorials at each vertex.

At the bare time all coefficients are bounded by $C^d$ in this norm. Indeed at each output there are only boundedly many adjacent faces or links. Analyticity on a small fixed complex polydisc in the unscaled variables gives an exponential bound for the coefficients of the exponential, $\log\det R$ and $Q$. The degree shift by two for the action and the one derivative cost are absorbed by $C^d$. Each coefficient of a monomial can be assigned to an ordered list and symmetrized as above. The number of monomials on a fixed neighborhood of degree at most $d+1$ is at most exponential in $d$.

The range bound follows from the flow equations directly. A Hessian contracts slots without enlarging support. In each product a radius from the first factor is added to the covariance range $c_*r$ and a radius from the second. The order indices add and are positive on both factors. Thus a bound $(C d-c_*)r$ is preserved for $C$ large enough, including the bare terms. This argument precedes the gauge estimate and applies to the entire force in its original local representation.

## 2. Local costs in the fixed-order proof

We track bounds on $r^{\Delta_U}N_r$ at each step in [the coefficient argument](WILSON_JOINT_POWER_COUNTING.md#2-induction-for-forces-and-the-two-insertions). For a specified output of indices $d,k$, take $\mathcal P=2+d+s$ of the initial task as an upper bound throughout its calculation. Each of the following operations costs at most $(C\mathcal P)^{32}$ times the corresponding child estimate or product of child estimates. Here a source means the full homogeneous time derivative, or the bare value which enters the time integral.

* At length $u=2^v\le r$, a contraction with $L_{\dot A_v}$ uses at most $(d+1)^2$ differentiated pairs. The Gaussian input norm squared in expectation costs at most $C(1+\log(2+d)+v)$, since only $C(du)^4$ sites and finitely many differences are used. The Gaussian substitutions may use cutoffs in these neighborhoods. All other slots use globally defined inputs. A product in $\mathcal D_{\dot A_v}$ differentiates at cost at most $d+1$ and inserts a shell applied to a force. This costs $C u^3$ against the force norm, canceling $u^{-3}$. In each case signs and normalized averaging cost at most one. The bounds are per output row and the supremum over directions and colors costs only a fixed constant.
* For rescaling a source of degree $k\ge\Delta_U$ there is exactly the factor $(u/r)^k$ by inclusion of balls, with no factor exponential in $k$. At low degrees $k<\Delta_U$ we need at most three inputs. Use the constant, slope and remainder decomposition on the radius $C d u$. Their multipliers of the length-$u$ ball are at most $C(u/r)$, $C d(u/r)^2$, $C d^2(u/r)^3$, respectively. This follows by the same path and cutoff proof as in §1 of the fixed-order argument. Cutoffs of radius at least $u$ have differences bounded by $C u^{-j}$. These bounds hold also when $d u>r$. For the source with its vanishing terms removed, each contributing piece thus costs at most $C d^6 (u/r)^{\Delta_U}$. Inversion and the antighost shift are used on the **sum** before splitting the derivative into products, so only the resulting norm estimate on the source is required. In the two cases with an unknown total on constants, omit the all-constant term for all sources and treat the sum on constants separately as below.
* Time integration costs at most $1+s$. For a product the first $g$ degree, $\tau$ degree and the three species counts of its first factor determine the rest given the differentiated species and output. Thus at most $C(2+d)^4$ choices suffice. Contracted species and output types have a fixed number of possibilities. One may bound a sum by this number times the maximum over choices.
* At the linear link force the missing constant is bounded by [the wave test](WILSON_JOINT_POWER_COUNTING.md#3-the-only-missing-constant). This uses the other parts of the same coefficient estimated by the preceding sources and bare value. It adds single insertions of field degree three for the two traces, or products of a force and gauge insertion each of field degree one. Indeed extracting the linear coefficient in the background leaves one field, with one ghost test and one differentiated slot for the traces. In the product both factors have minimum degree one and there are just two inputs. The trace columns belong to $C r^{-3}\mathcal B_r$, the wave is in $C\mathcal B_r$ and its mean square is at least $c r^{-2}$. With the weights $r^{\Delta_U}$ already included, the comparison costs only an absolute constant per term. At the two-link price the remaining constant costs the linear force with one $\tau$ at the same $d$ by [the parallel-face calculation](WILSON_JOINT_POWER_COUNTING.md#4-a-single-plaquette). This uses only two constant inputs and a fixed multiplicity of directions.
* For the bare nonconstant contribution use the first two items with $u=1$ and the bound $C^d$ at one. No time factor is needed. Both gauge and price restorations are additions to the other estimates.

In particular one may use a fixed factor $C$ times powers $2,1,6,1,4$ of $\mathcal P$ for derivatives, Gaussian maximum, low-degree fitting, integration and choices, respectively. The exponent 32 covers their product and the bounded extra choices in restoring constants. The bounds also apply if the largest child comes from a different time, by taking the supremum of its weighted estimate up to the parent's time.

## 3. Counting dependencies

Use the integer
$$
                   w(U,d,k)=2(d+1-k)+3{\bf1}_{U=h}.
$$
It is nonnegative. In a bound for one task, take the largest contribution in §2 with its indicated multiplicity already paid there. Iterate this choice, or argue inductively by the pair $(d,w)$ ordered lexicographically. There are only the following possibilities.

1. A bare value. This is a leaf of positive weight $d$.
2. A single child of the same $d$ and strictly smaller $w$. A contraction increases $k$ by two. The linear force test can call a gauge insertion of degree three in place of degree one. The two-link price can call a linear force of the same $d$, decreasing $w$ by one.
3. Two children with $d_1+d_2=d$, both positive. The degrees satisfy $k_1+k_2=k+1$, since the first factor of a product is differentiated. This also holds in the product in the linear wave test. The indicator of the price is additive in these splits. Thus $w_1+w_2=w$.

There are at most $d$ leaves, since the leaf indices sum to $d$. Hence there are at most $d-1$ binary vertices. At most $w\le 2d+3$ single-child vertices can occur in the **whole tree**, by summing the decreases and using nonnegativity. The total number of vertices is at most $4d+2\le6d$. This also proves termination if the supremum over times in §2 is used instead of choosing a maximizing time. Multiplying the costs gives $(C\mathcal P)^{192d} C^d$ and proves (1) with spare powers. The argument does not expand the same marginal vertex without charging its degree or order.

For the constant part of $h$ use its derivative from the contraction of degree two, as in the end of the fixed-order argument. Its absolute value is bounded by $(C(2+d+v))^{260d}2^{-4v}$ at time $v$. For $P=2+d+s$ and $v=s+t$, $t\ge0$, one has
$$
             (P+t)^{260d}2^{-2t}\le (C P)^{260d}.
$$
Indeed the maximum is attained at zero or when $P+t=130d/\log 2$. Integrating the remaining $2^{-2t}$ gives the tail in (2). The bare coefficient at zero field is bounded by $C^d$, so setting $s=0$ also bounds the limit. This completes the proof.

These estimates allow a small positive power in the exponent of the length. The order constants are much too large for direct substitution of times of order $b$.

