# Time intervals in the regular Wilson cylinder

23 December 2026 · Research proof for review · [Flat potential](WILSON_SYM27_FLAT_POTENTIAL.md) · [Fixed-side reduction](WILSON_SYM27_FIXED_CYLINDER.md) · [Haar bridges](WILSON_SYM27_BRIDGE_COST.md)

## 1. Statement of the local estimates

Use the hypotheses and notation of the flat-potential calculation. Work at fixed sufficiently large terminal spatial size $m$, $n=2^k m$ and $b=b_k\to\infty$. All small errors as $b\to\infty$ are uniform in the earlier run. Constants below may depend on $m$. These estimates concern the **regular** terminal weight
$$
 w(U)=\mathbf1_{\max_p |1-U_p|\le\epsilon_0}
     \exp(-\mathcal L(U)),\qquad
       \mathcal L=b A_k+D_k+\sum_y(f_{k,y}+h_{k,y}).
$$
All Haar measures have mass one. Write $c_p=|1-U_p|$ for the chord, so a Wilson price is $c_p^2/2$. We take $\epsilon_0$ sufficiently small, as permitted by the regular reduction. We use that reduction at time periods with $\log T=o(b)$ and $T$ exponentially large in $\sqrt b$. The regular measure is related to the actual Wilson integral by [the repair and cylinder estimates](WILSON_SYM27_BRIDGE_COST.md#2-preliminary-estimates). The constants $K_k$ in that comparison are outside $w$. No transfer operator is assumed for $w$.

Let
$$
 q_b=(2\pi^2)^{-3m^3}(2\pi/b)^{9m^3/2}
                     \exp[-F_k(0)-H_k(0)],\quad
 R=\lceil(1+\log b)^3\rceil,\quad \ell=\lceil A\log b\rceil,\quad
 u=b^{-1/2+\zeta},\quad \zeta=1/50 .                                 \tag{1}
$$
Choose $A$ large enough for every fixed tail below. By a time block of length $r$ we mean $r$ steps with $R\le r\le2R$, including spatial and temporal faces **based** at its first $r$ times. A clean block has $c_p\le u$ on these faces. A block called dirty has at least one larger face. For spatial slice $l$ let $\theta_i(l)\in[0,\pi]$ be the average of the principal angles $\arccos(\operatorname{Re} U_{\rm line})$ of the $m^2$ straight windings in direction $i$. Use
$$
 d(l)=\mathrm{dist}_\infty(\theta(l),\{0,\pi\}^3).
$$
A spatial center operation reverses any chosen subset of the three angle coordinates about $\pi/2$. The use of **averaged** angles in this calculation is important for the kinetic constant.

We establish the following estimates. We give the conventions for retaining or omitting boundary interactions in §2. In an upper estimate a block input spatial slice and all time links are fixed and the $r$ following spatial slices are integrated. In a lower estimate we can pin endpoints to tiny caps and integrate temporal gauge frames.

1. On a clean block there is a commuting approximation at the input, with angle triple $\alpha$. Modulo independent sign changes and multiples of $2\pi$, it agrees to $o(1)$ with every $\theta(l)$ in this block. For a linear tilt $\lambda\sqrt b[\theta_i(r)-\theta_i(0)]$ **added to the log weight**, the upper integral bound is
$$
        q_b^r \exp\left[-\frac r m
                     \left(V_n(\alpha)-\lambda^2/2\right)+o(r)\right].\tag{2}
$$
   We require either $\lambda=0$ or $\theta_i(0)$ in a fixed compact subinterval of $(0,\pi)$ and $|\lambda|$ bounded. The additional upper bound on a dirty block is $q_b^r e^{-c b^{2\zeta}}$, also with such tilts or the Lipschitz tilts in §5.
2. On a long interval take a commuting spatial path in a common axis, of angles $\alpha(l/\sqrt b)$ and time links one. It has bounded speed and piecewise continuous velocity with a common modulus on each piece, with a bounded number of breaks. A stationary path is included. There is a lower integral about this path, including its endpoint caps in the sense of §6, of size at least
$$
 q_b^D \exp\left[-\sum_{l=0}^{D-1}
     \left(\frac{bm}2|\alpha((l+1)/\sqrt b)-\alpha(l/\sqrt b)|^2+
                     \frac{V_n(\alpha(l/\sqrt b))}{m}\right)
                            -o(D)-O_m(R+b^{2\zeta}\ell)\right] .       \tag{3}
$$
   Here $D$ is the number of steps. We use (3) for $D$ of order $\sqrt b$ and for stationary padding, also on a full long ring. Only finitely many interface collars with separate bridges are used, regardless of $D$. We will specify the treatment of much shorter intervals separately.

## 2. Boundaries and locality

On regular fields expand $A_k=S_k^++R_k$ using the [positive squares](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms) and [stationary words](WILSON_SYM27_CLASSICAL.md#1-statement). Anchor each square by its row, each direct term by the face and each word by its base. All the anchored functions may be chosen invariant under a global spatial center operation in any of the three directions. For the cover words, the smooth errors and the stationary interpolation this follows by applying a site gauge on the cover with central multiplier $-1$ under one spatial period. It produces the ordinary flip of that seam. For $h_i$ use (4) and (6) of [the cylinder recursion](WILSON_SYM27_CYLINDER.md#3-a-change-of-regular-anchoring-domain). A lifted output gauge of this kind induces on the input the same gauge at each cell root, repeated over its cell in the tree gauge. Its central multiplier under the doubled period is unchanged. Rotations of independent Lie algebra vectors are periodic because the extra multiplier acts trivially in the adjoint. The high interpolation and its anchored expectations are invariant by the change of variables. The assertion for the extra tilt follows inductively from $h_j=0$, since changes of the spatial location of a seam are ordinary periodic gauges. Time clamps used below preserve this symmetry. The regular cutoff is also invariant. All these assertions concern the regular weight, so no transformation rule for an arbitrary rough blocking decision is needed.

At time $l$ the change of the anchored contribution under changes beyond time distance $a$ costs at most $C_m b e^{-c a}$ by the path tails and the lift and clamp comparisons of [the switch proof](WILSON_SYM27_SWITCH.md#2-estimates-on-the-terminal-action). Here one can use the displayed square and word decomposition directly since every path extending that far has exponential cost. We will also use an action of **finite time range** $D_0$ obtained by evaluating each time anchor on the temporal clamp of radius $D_0$, acting on the whole spatial torus. Such clamping preserves regularity as in [§5 of the cylinder proof](WILSON_SYM27_CYLINDER.md#5-extensions-holes-and-closing-the-time-direction). The log cost on the full ring is at most $C_m b T e^{-c D_0}$. Take $D_0=C_0\sqrt b$ rounded up, with $C_0$ large enough for the periods under consideration. Use the original regular cutoff. The estimates below also hold for this truncated action.

For an interval with fixed spatial endpoints, the open spatial slices and all time links between the endpoints are interior variables. Use the anchors on the interval enlarged at both ends by $\ell$ and omit the other anchors when estimating the conditional integral. Assume the exterior guards, the faces wholly outside to distance $3\ell$ including the spatial endpoints, have chords $\le u$. Farther anchor contributions change by $O_m(b e^{-c\ell})$ in total when the interior changes. The same estimate applies if each exterior piece of several separated intervals is transformed by its own spatial center operation, by using the matching global flip in the locality bound at each exterior anchor. Multiply the error by the number of intervals in that application. This treatment of farther anchors does not estimate their values by zero. It compares them between the allowed completions, or with a clamp inside the unchanged segment. Near anchors inside a collar can read the interior.

In the enlarged interval truncate the paths in each squared row and the ordinary lengths in the words at $\ell/10$ up to a fixed small factor. The truncation costs $o_b(1)$ per anchor by the uniform exponential norms, taking $A$ sufficiently large. Face insertions extend the reading by at most a bounded distance beyond their bases. For the stationary remainder and $D_k$ the absolute costs in this region are at most $C b\sum c_p^3+C\sum c_p^2$ on the interval and its slightly enlarged collars. Indeed in a word with at least three insertions use the arithmetic mean of the cubes of three factors and bound the others by the regular radius. Use two factors for $D_k$. The exponential length and radius bounds pay the sum per involved face, including translates and periodic images. These terms on a dirty block can be absorbed by part of the direct Wilson price by choosing $\epsilon_0$ small and $b$ large. On clean blocks they cost $o_b(1)$ per step. In the exterior guards the resulting absolute errors and direct prices cost $O_m(\ell b^{2\zeta})$ in total. The same is true for any boundary strip of width $C\ell$ consisting only of such faces. The $f$ sum is $o_b(1)$ per step. The $h$ sum is bounded per step, and in the clean interior it will be evaluated more accurately.

For upper integrals keep the direct term on each block and the truncated squares based farther than $\ell/2$ from its ends, discarding the other nonnegative squares. This gives costs that are local to that block. For a lower integral also pay $C b\sum c_p^2$ on boundary strips of width $2\ell$ inside each block. This bounds the omitted squares by the row and column sums and Cauchy–Schwarz. We will pay this latter cost by a quadratic form supported on the strips, **not** by a worst-case price on every clean block. In both estimates the per-step errors just stated are uniform. On the exterior collars of a lower construction one uses the guard bound and the same strip charge on the inside. On a ring with no exterior there are no guard costs.

## 3. A clean block in temporal gauge

By transporting a straight spatial winding to the next time slice the chord change is bounded by the sum of its $m$ intervening temporal chords. The principal angle is distance to one in the sphere metric, which is at most $\pi/2$ times chord. Cauchy–Schwarz then gives
$$
       |\theta_i(l+1)-\theta_i(l)|
                    \le C_m\left(\sum_{p\ {\rm temporal\ at}\ l}c_p^2\right)^{1/2}.
                                                                         \tag{4}
$$
Thus a clean block has angle variation $O_m(r u)$. Fix the time links and gauge them to one successively from the initial slice. Spatial link increments are then bounded by $C u$. At the input use the ordered-path construction and common-axis approximation of [the bridge argument](WILSON_SYM27_BRIDGE_COST.md#3-a-path-between-two-fixed-spatial-slices). Use the same spatial gauge at every time. The initial slice $S$ differs linkwise from a constant commuting field $Z=Z_k(\alpha)$ by $C_m\sqrt u$. Every line angle differs from the corresponding principal value of $\alpha_i$ by this order. If $\theta_i(0)$ stays away from $0,\pi$, the approximation improves to $C_{m,\eta}u$: one winding has imaginary length bounded below, so projection onto the axis of the longest costs order $u$ by the two-winding commutator bound. Angles can be signed according to the common axis. Both $F_k$ and $H_k$ on these flat fields are unchanged by simultaneous reversal of the axis. For the calculation of $V_n$ all coordinate signs are immaterial.

Write spatial links at time $l$ as $\exp(X_l/\sqrt b) S$ entrywise, $X_0=0$. Then $|X_l|_\infty\le C_m r b^\zeta$ on the clean domain. The logarithmic Haar Jacobian differs from the constant density $(2\pi^2)^{-1}b^{-3/2}$ per link by log error $o(1)$ on the whole block. The scaled spatial imaginary faces and the temporal ones, to first order, are
$$
           \sqrt b\,\operatorname{Im} S_p+(d_{1,Z}X_l)_p,
                       \qquad X_{l+1}-X_l                           \tag{5}
$$
with orientation chosen for the second expression. Here $d_{1,Z}$ is the spatial covariant curl in left tangents about $Z$. Transports in the squared rows can use their flat values at $Z$. In the direct Wilson term use half the squared norm of (5). For these substitutions the total change in the scaled retained quadratic costs is $o(1)$ on a block. To check, the Taylor error of one scaled face versus (5) is bounded by
$C_m(r^2 b^{2\zeta-1/2}+r b^\zeta\sqrt u)$
using the distance of $S$ to $Z$. Each transport change costs $C_m$ times its length times $(\sqrt u+r u)$. The log cost is at most a polynomial in $r+\ell$ times
$C_m(b^{3\zeta-1/2}+b^{2\zeta}\sqrt u+b u^4)$,
using also the difference between the chord square and the imaginary square on the direct term. This tends to zero. Repeated spatial links on paths present no problem by the length moment. These calculations use trivialization by a site gauge on the block. All retained paths lie in that time interval.

At each anchor at distance at least $\ell$ from the ends the $h_k$ sum per slice equals $H_k(\alpha)+o(1)$. Clamp to half that distance or to $\lfloor\ell/2\rfloor$, use the exponential time tail and compare to the static field using the summed first derivative bound. Link distances in temporal gauge are $O_m(\sqrt u+r u)$, including the clamped spatial links. The arcs are inside the margin of the regular domain. Boundary anchors cost $O_m(\ell)=o(r)$ by boundedness. Thus this term is $r H_k(\alpha)+o(r)$ on the block. This comparison also works for a moving commuting reference that varies by $O_m(r/\sqrt b)$ across the block.

## 4. Gaussian normalization on an interval

The quadratic form from (5) is an affine square in $X_1,\ldots,X_r$ plus the direct contribution. Write its Hessian as $G$. Since all temporal differences are present with fixed positive direct coefficient, $G\succeq c r^{-2}I$ by the one-ended discrete Poincaré inequality. The upper bound is $C I$ by the uniform row sums. Compare with the flat temporal-gauge Hessian of [§2 of the potential calculation](WILSON_SYM27_FLAT_POTENTIAL.md#2-temporal-gauge-determinants) on the same number of spatial slices, antiperiodic in time. Truncating its rows to the same length first costs $O_m(r^3e^{-c\ell})$ in log determinant, by the same lower bound, the operator norm of the tail and dimension. After truncation the two Hessians differ by rank $O_m(\ell)$, since only the first and last $C\ell$ time slices can be involved. In particular replacing the antiperiodic boundary relation by $X_0=0$ changes only boundary rows. The determinant ratio has log size $O_m(\ell\log r)$: conjugate one matrix by the inverse square root of the other and count eigenvalues different from one, all between $c/r^2$ and $Cr^2$. By (3) there,
$$
                       \tfrac12\log\det G=r F_k(\alpha)+o(r).         \tag{6}
$$
These estimates are unchanged on adding a positive boundary strip charge of the kind in §2 with the linearized faces. They also hold with $X_r=0$ as well as $X_0=0$, interpreting the determinant on the $r-1$ free slices. Restricting the form removes just $9m^3$ coordinates and costs $O_m(\log r)$ in log determinant by the eigenvalue bounds and a Schur complement.

For an upper integral drop the clean restrictions after the pointwise comparisons and integrate the affine Gaussian on its entire Euclidean space. Its minimum is nonnegative. At zero tilt the answer is bounded by the centered determinant factor times the Haar powers and $e^{-r H_k(\alpha)+o(r)}$. Thus (6) and (1) of the potential proof give (2) for $\lambda=0$.

## 5. Tilting a displacement

Take $\theta_i(0)\in[\eta,\pi-\eta]$ for fixed $\eta>0$. In the coordinates of §3 there is a sign $\sigma_i=\pm1$ such that
$$
        \sqrt b[\theta_i(r)-\theta_i(0)]
             =\sigma_i m^{-1/2}\sum_{l=0}^{r-1} y_{l,i}+o(1),\quad
 y_{l,\mu}=m^{-3/2}\sum_x
                  e\cdot (X_{l+1,\mu}(x)-X_{l,\mu}(x)).              \tag{7}
$$
Indeed at the constant flat field the angle derivative on one winding is the signed sum of the axial components. All factors commute with the axis, and division by the sine of the principal angle cancels that sine from the derivative of the trace. Averaging the lines divides the sum over links by $m^2$. The derivative at $S$ differs by $O_{m,\eta}(u)$ and the second derivative is bounded in a fixed tube. The errors in (7) are $O_{m,\eta}(u r b^\zeta+r^2 b^{2\zeta-1/2})$. This is the reason to use the average of angles.

Under the **unrestricted** affine Gaussian of §4 the spatially constant, axial part is a separate real Gaussian. Indeed the quadratic terms at the flat field commute with spatial translations and with constant rotations about $e$, also after the time row omissions. The fixed vectors of both actions form a reducing subspace. There the three-dimensional spatial curl is zero and the variables $y_l$ of (7) are exactly the independent coordinates for temporal differences, since the initial slice is fixed. They need not be statistically independent. Write $J$ for the quadratic matrix in these coordinates. Its spectrum lies in $[c,C]$ by the direct term and the row upper bound.

For $v$ equal to the constant vector in time in direction $i$ (entries one in that direction, zero in the others), $\|Jv-v\|_2=O_m(\sqrt\ell+\sqrt r e^{-c\ell})$. Away from a boundary strip this follows by applying the two-form metric at zero momentum to the constant temporal face vector, since $M_k(0)=I$. Truncating rows there costs the tail bound. In the strip the result is bounded by the row sums on each of $O(\ell)$ entries. Consequently
$$
          \frac1m v^t J^{-1}v
                  =\frac r m+O_m(\sqrt{r\ell}+r e^{-c\ell})
                  =\frac r m+o(r).                                  \tag{8}
$$
To bound the mean, the spatially constant axial projection of each unscaled spatial face shift $\operatorname{Im} S_p$ in (5) is $O_{m,\eta}(u^2)$ after projection and averaging. Its linear Taylor term at $Z$ has zero projection by the spatial curl and its constant term is zero. All retained rows intertwine this projection, including on their output indices, by the same symmetries. The linear term of the Gaussian in $y$ therefore has Euclidean norm at most $C_{m,\eta}\sqrt r\sqrt b\,u^2$. Equation (8) and the inverse bound give an absolute mean of the linear expression in (7) at most $C_{m,\eta}r\sqrt b\,u^2=o(1)$. Taking the Gaussian exponential moment proves (2). Extending a tilted integral to the full Gaussian only uses the linear expression **after** the comparison on the clean domain.

Here is a version with a potential instead of a constant slope. Let $P_n$ on $[0,\pi]$ have bounded first derivative vanishing in fixed neighborhoods of both ends, and uniformly bounded second derivative. Add
$$
           \pm\sqrt b\,[P_n(\theta_i(r))-P_n(\theta_i(0))]
                                                                         \tag{9}
$$
to the log weight. By (4) the Taylor error is $O_m(\sqrt b\, r^2 u^2)=o(1)$ on clean blocks. Thus (2) holds with $\lambda=\pm P_n'(\theta_i(0))$. All bounds are uniform for such a family.

On a dirty block the direct positive cost left after the remainder estimates is at least $c b\sum c_p^2$. Use (4) and Young's inequality on each time increment to absorb any such tilt into half that cost plus $C_m r$. This also works for a change of sign of the tilt **inside** a dirty block. A larger-than-$u$ face then gives a price at least $c' b^{2\zeta}$. The time and spatial Haar measures cost at most one. The factors $q_b^{-r}$ and the remaining bounded additions cost $O_m(r(1+\log b))$ in log and can be absorbed. This proves the stated dirty estimate.

In particular, given a fixed $\rho\in(0,1)$, if
$$
       0\le P_n'(\theta)\le(1-\rho)\sqrt{2 v_n(\theta)},              \tag{10}
$$
the upper integrals with either sign in (9) on clean blocks cost at most $q_b^r e^{o(r)}$ and at most $q_b^r e^{-c_{\xi,\rho,m}r}$ when some $d(l)\ge2\xi$ on the block, for any fixed small $\xi>0$ and sufficiently large $b$. Indeed the clean angles differ from the values at the commuting approximation by $o(1)$ and (8) of the potential argument applies, uniformly in $n$. A dirty block also has this extra suppression. All these upper bounds can be applied by integrating consecutive blocks from the **last** one to the first. A block uses the input spatial slice as a parameter and integrates every subsequent spatial slice up to and including the last. A following upper bound is uniform over that last slice. Terminal constraints can be dropped for upper estimates when the corresponding variables are integrated. If the last spatial slice is fixed, one can instead omit one block with a crude cost $O_m(R\log b)$ in log. We will also use short clean end pieces covered by the guard estimate.

## 6. Lower integration on a moving path

Take the commuting path in §1. Write $Z_l$ for the spatial links $\exp(e\alpha_i(l/\sqrt b)/m)$ and use time links one. In temporal gauge put
$$
                      U_l=\exp(X_l/\sqrt b)Z_l .
$$
Divide the path into blocks of length in $[R,2R]$. At boundaries pin the spatial links in caps of chord $b^{-10}$ around the prescribed values. Fixed endpoint links already in the caps are allowed. On intervening slices restrict $|X_l|_\infty\le b^\zeta/C_m$ with a sufficiently large fixed constant. All these inputs meet the clean bound for large $b$, using the speed bound and the elementary four-link estimate. If necessary restrict the constant in the fluctuation bound further so the clean limit has slack. Boundary values in the caps may be treated as zero fluctuations in evaluating the action at cost $o(1)$ per block.

Here and in uses with arbitrary prescribed gauge frames, integrate time links as follows. Assign independent Haar site gauges on every free intermediate slice. With prescribed endpoint gauges the time links through the penultimate crossing are uniquely parametrized by these gauges applied to the template time links, as in [the integral comparison](WILSON_SYM27_BRIDGE_COST.md#4-comparing-the-two-conditional-integrals). The last time links are integrated in a cap of chord $b^{-10}$ about the prescribed final crossing, in those gauges. Upon undoing the site gauges the last crossing affects the estimates by $o(1)$ per block. On a full ring keep the gauge at a single time fixed and use this parametrization around the circle. The cap at one closing time costs $O_m(\log b)$ in log. One can also fix a separate endpoint frame at each block end with that same cost per block. The spatial boundary caps and any missing Gaussian power there cost $O_m(\log b)$ per block, which is $o(r)$. No factor of order $\log b$ per interior time arises.

Freeze the spatial field for evaluating the linear rows in a block at its initial $Z_l$. Use the same quadratic expansion as in §3, now with **zero spatial shift** and the deterministic temporal shift $\sqrt b\, e(\alpha_i((l+1)/\sqrt b)-\alpha_i(l/\sqrt b))/m$ at each step. The variation of the frozen background within a block is $O_m(r/\sqrt b)$. The estimates of §3, including those for transport, hold with this additional error, which costs at most $C_m\mathrm{poly}(r+\ell)b^{2\zeta-1/2}$ on each block. The exact scaled temporal imaginary face at zero fluctuation differs from its stated shift by $O_m(b^{-1})$. Use the strip cost of §2 for every missing square. All terms are bounded above by a quadratic form in the fluctuations, plus a real linear term and the value of the shifted form at zero, with errors $o(r)$. The Hessian has (6) by the two-endpoint and strip version there.

The value at zero of the shifted form equals
$$
       \frac{bm}{2}\sum_{l\ \mathrm{in\ block}}
                   |\alpha((l+1)/\sqrt b)-\alpha(l/\sqrt b)|^2 +o(r) \tag{11}
$$
on every block not meeting a break in velocity. Indeed the deterministic scaled temporal face is constant in space in the neutral direction. Its variation on a block tends uniformly to zero by the modulus of the velocity. The zero-momentum metric is identity, the omitted and added boundary terms cost $O_m(\ell)$, and there are $m^3$ entries per spatial direction of size $\sqrt b\,|\Delta\alpha_i|/m$. On each of the bounded number of blocks with breaks use $O_m(R)$ for the error. At the frozen background add $r H_k(\alpha)$ up to $o(r)$ as in §3. In the sum of this term and (6), replacing the flat difference by the sum of $V_n(\alpha(l/\sqrt b))/m$ has error $o(r)$ by (1) and the common modulus in (8) of the potential argument.

Integrate the centered Gaussian on the symmetric fluctuation restriction. The linear term cannot decrease its integral there, by averaging opposite arguments. The removed probability is $o(1)$ per block by the dimension and covariance bounds $O_m(r)$ and $O_m(r^2)$, respectively, and the cutoff $b^\zeta/C_m$. For example use the one-coordinate Gaussian tails and a union bound. Equations (6), (11) and the Haar powers now give (3), including the stated errors for separate guard collars and breaks. If stationary padding leaves a remainder shorter than $R$, merge it into an adjacent block when possible, or use identity caps of radius $c b^{-1/2}$ in a compatible frame for that remainder. The latter costs $O_m(R+\log b)$ relative to the corresponding power of $q_b$ by the same Haar parametrization. This completes the lower estimate.

## 7. A path with one change of sign

For every $\delta>0$ a path of duration at most $C_{\delta,m}\sqrt b$ steps changes one center sign at price at most $(S_n+\delta)\sqrt b+o(\sqrt b)$ relative to the same number of stationary steps. To construct it first use time $y=l/\sqrt b$. Fix two angles at central values and increase the other angle $x$ from $0$ to $\pi$ according to
$$
                  m\,\frac{dx}{dy}=\sqrt{2v_n(x)+\lambda}
$$
with small fixed $\lambda>0$. Use the inverse of the increasing time integral to define the solution. It has duration at most $\pi m/\sqrt\lambda$, bounded velocity and a common modulus for the velocity. Its action per $\sqrt b$ is
$$
 \int\left[\tfrac m2 \dot x^2+v_n(x)/m\right]dy
    =\int_0^\pi\frac{2v_n(x)+\lambda/2}{\sqrt{2v_n(x)+\lambda}}\,dx
       \le S_n+\pi\sqrt\lambda .
$$
Include constant end pieces as desired. Reverse the motion or use the other central signs by symmetry. The discrete sum in (3) divided by $\sqrt b$ converges to this integral uniformly by the common modulus, allowing a bounded number of endpoint breaks and rounding the final time. This proves the price bound after taking $\pi\sqrt\lambda<\delta$. At a central triple the constant spatial field is gauge equivalent to its central seam representative by a site gauge. Such a change of frame at a join is realized by one temporal layer with zero template curvature, up to the prescribed tiny caps. This observation will permit comparison of different choices of exterior signs.

## 8. Finite checks

The [replay](scripts/wilson_sym27_time_blocks.py) uses the 64-link sym27 cell matrices from the local Route D work. It eliminates the 15 tree links and compares the 49-link high log determinant plus the three spatial Schur coordinates with the determinant in fine temporal gauge. In a single complex Bloch fiber with time phase $\theta$ the real log-determinant difference after removing the four pin factors is $-7\log(4\sin^2(\theta/2))$, independently of spatial momentum. The factor seven is the difference between eight fine spatial sites per cell and one retained root in the temporal gauge change. The [record](data/wilson_sym27_time_blocks.json) has maximum shifted discrepancy below $7\cdot10^{-13}$ on 48 tests at two pin strengths. It also checks a finite section of the neutral increment precision and compares two formulas for $v_n$. For the latter, write the dispersion as a time-averaged log Laplacian, use the roots product in the shifted spatial direction and integrate the remaining continuous time variable. At $n=3,\ldots,32$ on the listed sides the direct and product evaluations differed by less than $1.1\cdot10^{-9}$. These are floating-point checks of conventions, with no assertion that they bound the nonlinear error.
