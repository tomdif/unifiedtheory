# Surface cost for a marked fluctuation integral

26 December 2026 · Proof for review · [Route A MH1AA §2.3 (Q-2b)](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1AA_QUANTUM_UV_BRIDGE_271_272_273.md) · [Exterior action](WILSON_EXTERIOR_MARKS.md) · [Earlier cut estimate](WILSON_SYM27_EXCISIONS.md) · [Running coefficients](WILSON_ISOTROPIC_COEFFICIENTS.md)

## 1. What is localized

Fix the geometry and constants of [the exterior inequality (2)](WILSON_EXTERIOR_MARKS.md#1-result-and-which-transition-it-uses). Its radius is $R$, its positive constant is $\epsilon$, and the observation uses the **repaired** input $Y$ and the normalized radial kernel. We give a one-step bound using a larger adjustable radius $L$ in output cells. It is important to distinguish the following costs.

* Separating a regular Gaussian determinant across a region $I$ costs at most $C|\partial I|$ in the logarithm. The same holds for the **actual nonlinear regular integral** with its compact factors.
* Replacing all the integrations inside $I$ by crude positive Gaussian majorants costs up to $C|I|$ in addition. The cost per cell here is bounded independently of $b$.
* Introducing that boundary in the **true marked action** can produce a mixed quadratic term too large to discard. Averaging over radii **before** bounding the exponential makes it a small Hessian perturbation costing at most $C L^3$ per center. The tail of the spatial taper carrying the factor $b$ can be absorbed in the mark price.

These assertions give the boundary comparison asked for in (Q-2b) for the exterior rule, at every level with the same constants. They do not replace the entire regular answer by a constant, or admit changing the region costs $O(|I|)$ into $O(|\partial I|)$. The distinction persists if everything is exactly Gaussian.

Here is the precise integral statement. Take arbitrary prescribed input marks $\Gamma$ and prescribed output $V,\Gamma'$ on a torus of $M$ coarse sites. Use a real gauge-invariant input correction $D$ with uniform bounds on anchored values, first and second derivatives and exponential locality, as for the clipped finite-order corrections. It may depend on $i$ and $b$. For now these are global bounds. An extension to corrections smooth only on the regular region is given in §6. Write $U(X)$ in the one-step tree coordinates of the exterior proof. The 49 free vectors per cell have $|X_f|\le\pi$ and center $U(0)=\widehat U_i(V)$. Let $T$ select a set of exceptional free links by the compact partition in §3. Require the prescribed mark decision, and allow arbitrary additional restrictions. Write $I_T$ for the resulting integral of
$$
                  e^{-b\mathcal B_i(U,\Gamma)-D(U)}
$$
against input probability Haar and the transition density relative to output probability Haar. Let $Z_A(V)$ denote the exact centered regular integral of §3 on the complement $A$ of a **fixed** collar of $\Gamma'$, with $Z_\varnothing=1$. We will use the following constants and counts:
$$
 \begin{aligned}
 n_* &=|\Gamma|+|\Gamma'|+|T|,\qquad D_*=\pi\Gamma\cup\Gamma'\cup\pi T,\\
 \mathcal N_b &= w(12b)^{-4M}(2\pi^2)^{-49M}(2\pi/b)^{147M/2},\\
 \mathcal J_A &=D(U(0))+\mathcal R_A(0)-\log Z_A .
 \end{aligned}
$$
$\mathcal R_A$ includes the radial normalizers on pins meeting $A$.

**Theorem.** For $L\ge L_0$, $b\ge b_0$ and all sufficiently large periods,
$$
 \boxed{\displaystyle
 I_T\le \mathcal N_b\exp\left[-b\mathcal B_{i+1}(V,\Gamma')
               -\mathcal J_A-c b n_*+
                     C_4 L^4 n_*+C_3 L^3 n_*\right].}                \tag{1}
$$
The constants here are independent of level, volume, $b$ and $L$ after fixing the exterior rule and regular domains. The surface term accounts for the split and the quadratic allowance. Interior replacements are in the fourth-power term. Take $L$ fixed sufficiently large, then $b$ sufficiently large to retain $c b n_*/2$. With no marks or exceptions, on the regular branch with the full compact term allowed there is **equality** with $\mathcal N_b\exp[-b A_{i+1}(V)-\mathcal J_A]$.

In (1) no extensive error on the unaffected cells is necessary, even at finite $b$. The reference $\mathcal J_A$ still depends on $V$. The estimate excludes no pattern of adjacent or distant marks. Section 7 explains why summing the bound in (1) without keeping local terms would still be insufficient for exponential volumes in the ultraviolet.

## 2. A surface inequality with no factor of the volume

We first prove the comparison for a general compact regular law. Assign the vectors to lattice cells, with a bounded number per cell, writing $d(f,g)$ for the periodic maximum distance of their cells. Allow an arbitrary subset of active cells. Integrate with product measure
$$
           \prod_f \chi(t y_f)\,\frac{d^3y_f}{(2\pi)^{3/2}},
                   \qquad t=b^{-1/2}.
$$
Here $\chi=e^{-\theta}$ on a fixed small ball of radius $r$, zero outside. Choose $\theta$ radial convex, zero up to $r/2$, tending to infinity at the boundary as in [the compact construction §1](WILSON_SYM27_COMPACT_REFERENCE.md#1-a-partition-of-the-actual-haar-integral). One can take $\chi\equiv1$ on all space for the Gaussian assertion. For a real potential $\Psi$ assume everywhere on the product of open balls
$$
 \Psi(0)=0,\qquad |\partial_f\Psi(0)|\le C,\quad
 \Psi''\succeq hI,\qquad
                |\Psi''_{fg}|\le C e^{-s d(f,g)},\qquad h>0 .         \tag{2}
$$
Constants can be changed by fixed factors in these hypotheses. Set
$Z_J=\int\exp[-\Psi(y_J,0)]\prod_{f\in J}\chi(t y_f)d^3y_f/(2\pi)^{3/2}$
for a subset $J$ of active cells. For a cut of the ambient lattice into $I,O$ write $\partial I$ for the set of nearest-neighbor edges with one end in each. Subscripts $I,O$ on active data mean intersection with the active set. Then
$$
 \begin{aligned}
   |\log Z_{\rm all}-\log Z_I-\log Z_O|&\le C'|\partial I|,\\
                    |\log Z_I|&\le C'|I|.                            \tag{3}
 \end{aligned}
$$
One can add $\sum_f z_f|y_f|^2$ in the exponent for $0\le z_f\le h/4$, with change of log bounded by $C'\sum_f z_f$.

For detail, any potential satisfying (2) has $\sup_f\mathbb E |y_f|^2\le C'$. Fix $f_0$ and put $w_f=e^{-\nu d(f,f_0)}$. Conjugation of each Hessian by $\sqrt w$ and its inverse changes its operator norm by at most $C_1\nu$ in the sense of the norm of the difference, by the row and column sums. Use $\nu$ small compared with $h$. Integration of $\sum_f w_f y_f\cdot\nabla_f$ by parts gives
$$
  3\sum_f w_f\ge \mathbb E\sum_f w_f y_f\cdot\partial_f\Psi(y)
             \ge \tfrac h4\sum_f w_f\mathbb E |y_f|^2-C_2\sum_f w_f.
$$
The barrier term is nonnegative and the boundary term vanishes. The last step integrates the Hessian on the segment from zero. The weight sum is uniformly bounded, including with holes, so the moment follows. The same reasoning applies to all interpolations below with a common lower bound.

Interpolate linearly between $\Psi$ and $\Psi(y_I,0)+\Psi(0,y_O)$. Both have the same constants in (2). Their difference is at most
$$
                C\sum_{f\in I,g\in O} e^{-s d(f,g)}|y_f||y_g|          \tag{4}
$$
by two integrations of the mixed Hessian. Its absolute mean is bounded by $C'|\partial I|$. Indeed for any displacement $v$ of shortest periodic representative, the number of starts in $I$ ending in $O$ is bounded by $|v|_1|\partial I|$. Follow the same coordinate path from each start. For each step a crossing edge determines the start up to orientation. Sum with the exponential. This proves the first inequality by differentiation of the log integral. To obtain the second interpolate to $\sum |y_f|^2/2$, whose single-vector log integrals are uniformly bounded at large $b$. Taylor's formula with (2) and the proved moment bound costs at most a constant per active vector. The $z$ assertion follows by the same differentiation with reduced $h$.

In particular for an ordinary positive pivot $H$ satisfying (2) as a quadratic potential, with integral on all of Euclidean space, (3) gives
$$
    0\le \tfrac12\log\frac{\det H_{II}\det H_{OO}}{\det H}
                                     \le C'|\partial I|.             \tag{5}
$$
The sign follows from the positive Schur complement. No smoothing of the artificial cut in the determinant is required. Whole discarded principal determinants need not have log of surface order.


## 3. Regular integral on the exterior

Use the actual exterior action and deterministic rule, with $V,\Gamma'$ fixed. If the transition is impossible there is nothing to prove. In particular every face chord $>\tau$ of $V$ is based within $7R/10$ of $\Gamma'$. Partition the free links in the input integral by inserting
$$
        \prod_{f\in T}(1-\chi(X_f))\prod_{f\notin T}\chi(X_f)
$$
and summing over $T$. Thus $|X_f|\ge r/2$ on $T$ and $|X_f|<r$ elsewhere up to null sets. Fix the cell trees at identity. The discarded gauges have integral one by simultaneous covariance of the filling and observation and gauge invariance of the decisions. Additional restrictions can be dropped. In these free coordinates the local Haar volume relative to $d^3X$ is $(2\pi^2)^{-1}J(X)$, $J(X)=(\sin|X|/|X|)^2$. Rescaling $X=t y$ as above gives precisely $\mathcal N_b$ after factoring out the four $w(12b)^{-1}$ per cell.

Use $A$ the cells of distance greater than a fixed $L_A$ from $\Gamma'$ (all cells if no marks). Write $A_i^{\rm ext}=\sum_y a_i(y;\cdot)$ for the clipped stationary action, and
$$
              S(X)=A_i^{\rm ext}(U(X))+p(U(X),V)
$$
for the **ordinary**, unrepaired price. For $J_0\subset A$ write $X^{J_0}$ for zeroing coordinates outside $J_0$, and put
$$
 F_{J_0}(X)=S(X^{J_0})-S(0)-
                   \sum_{f\in J_0}\partial_f S(0)X_f .
$$
Only pins meeting $J_0$ vary, so pins far inside the holes do not have to be differentiated. Let $\mathscr H_A$ be the set of output links whose ordinary stencil reads at least one free link in $A$. Set
$$
 \begin{aligned}
 \mathcal R_A(X)&=\sum_{h\in\mathscr H_A}
       \log\frac{w(bm(t_h(U(X))))}{w(12b)},\\
 \Psi_A(y)&=b F_A(t y)+D(U(t y^A))-D(U(0))\\
       &\quad+\mathcal R_A(t y^A)-\mathcal R_A(0)
                   -\sum_{f\in A}\log J(t y_f).
 \end{aligned}                                                        \tag{6}
$$
In (6), $y$ has free vector coordinates, while $t_h$ is the path mean length. $Z_A$ in (1) uses precisely $\Psi_A$ in §2. A restriction to $O\subset A$ sets the other coordinates equal to zero in this potential. In particular it gives $F_O$ without changing the subtracted Taylor rule.

Here are details ensuring uniformity of (2) on every such active region.

1. The clipped interpolation has exponentially small change at a link when changing data only beyond distance $u$, bounded by $C e^{-su}$ in output units. This follows from [the one-step stationary series](WILSON_STATIONARY_WORDS.md#2-one-step-series-with-spare-radius). Complete a cube of regular faces in the output to a regular lattice by folding all coordinates. On a smaller cube the center and all fixed stencil data agree up to that error. The center of the completion solves the stationary equations and has face chords and pin errors at most $C\tau$. Thus
   $$
       |\partial_f S(0)|\le C e^{-s_1 d(f,\Gamma')}\quad(f\in A),       \tag{7}
   $$
   with zero in the empty case. Use also the exponential tails of the clipped derivatives in this comparison. Take $\tau$ sufficiently small and $L_A$ sufficiently large. Every ordinary pin stencil meeting $A$ has $t_h\ge 3/4$ at zero and stays above $1/2$ on the product tube for sufficiently small $r$. No positive lower bound on $t_h$ is needed in the cores.
2. The Hessian $F_A''(0)$ has a uniform lower bound. On any globally regular completion this follows from [the exterior proof (5)](WILSON_EXTERIOR_MARKS.md#2-local-stationary-input) with $\chi=1$ by second variation, since the center realizes the stationary value. For a vector supported on $A$, localize to all translates of a cube of side $K$ using normalized indicators $\alpha_j$ with $\sum_j\alpha_j^2=1$. Then $\sum_j|\alpha_j(x)-\alpha_j(x')|^2\le C\min(1,d(x,x')/K)$. The form error on summing localized tests is at most $C/K$ times the squared norm by the exponential Hessian rows. Use periods larger than $10K$. On each cube meeting the active region, a completion with a further $K$ cells of regular collar changes the restricted form by $O(e^{-s_1K})$ in norm, again by marked exponential tails. Fix $K$ large first and $L_A$ larger still. Vectors vanish on the holes. This proves the lower bound for arbitrary configurations of the excised cells.
3. On the compact product the scaled classical Hessian differs from $F_A''(0)$ by $O(r)$ in exponential row sums by the third derivative bounds and smoothness on every varied stencil. The radial terms in (6) have bounded derivatives in $X$ on those stencils by [the endpoint estimate (3)](WILSON_ISOTROPIC_COEFFICIENTS.md#2-normalizer-and-local-graph-inputs). The other corrections have the same bounded-row property. In $y$ their Hessians are $O(1/b)$ and gradients at zero are $O(t)$. This verifies (2) after decreasing $r$ and then taking $b$ large.

The choices of regular thresholds can be made prior to choosing $R$ in the exterior proof. The constants measuring distance from a mark can depend on that fixed $R$.

## 4. Cutting the actual marked action

Put $I_j=\{x:d(x,D_*)\le j\}$ and $O_j=I_j^c$ for $L\le j<2L$. Take $L$ larger than all the fixed collars and decision ranges, in particular $L>L_A$. Then
$$
         |I_j|\le C L^4 n_*,\qquad |\partial I_j|\le C L^3 n_* .       \tag{8}
$$
A crossing edge lies on the boundary of at least one of the constituent cubes. The counts hold with periodic identifications and in the case $I_j$ is the whole lattice. If $D_*$ is empty use $I_j=\varnothing$.

In this section abbreviate $I=I_j$, $O=O_j$. Write
$$
 \Delta(X)=\mathcal B_i(U(X),\Gamma)+p(Y(U(X),\Gamma),V)
                                       -\mathcal B_{i+1}(V,\Gamma').
$$
The following is the essential cut inequality:
$$
 \begin{aligned}
 \Delta(X)\ \ge\ &
   \epsilon\left(|\Gamma|+|\Gamma'|+\sum_{f\in I}|X_f|^2\right)
       + F_O(X)\\
    &- C\sum_{f\in I,g\in O}e^{-s_2 d(f,g)}|X_f||X_g|
       - C e^{-s_2 L}(|\Gamma|+|\Gamma'|).                            \tag{9}
 \end{aligned}
$$

To see this, the input with $X$ replaced by $X^I$ has exactly the same repair tests, repair transports and incoming and outgoing mark decisions at fixed $\Gamma,V$. The exterior estimate allows arbitrary input fields for these given marks. In particular it does not require that the modified input arose in a previous step. It gives the first term on the right of (9) for $\Delta(X^I)$.

In $\Delta(X)-\Delta(X^I)$ the mark charges cancel. All varying pin stencils are ordinary, since every repair lies well inside $I$. Replacing $\theta_\Gamma a_i$ by $a_i$ in this difference costs at most $C e^{-s_2 L}|\Gamma|$. Indeed the missing coefficient at each price is bounded by the sum of the single-mark deficits, and its change when varying exterior coordinates by the sum of the exponential derivative tails over those coordinates. Convolving the two tails and summing at each mark gives the estimate with fixed reduced exponent. Thus the resulting difference of ordinary prices is $S(X)-S(X^I)$. Subtract $S(X^O)-S(0)$ from it. Mixed second derivatives of the extended input action have exponential bounds everywhere. Any pin touched by **both** subsets has a regular stencil near the cut, since all its free links are away from $T$ and from output marks. All other pin mixed differences vanish identically. Integrating these mixed derivatives along the two segments gives the pair term in (9), also when an interior vector is large. Finally (7) summed on $O$ bounds the discarded linear term by $C e^{-s_2 L}|\Gamma'|$.

For the correction terms at the actual links we have
$$
 \begin{aligned}
 D(U(X))&\ge D(U(X^O))-C|I|,\\
 \mathcal R_{\rm actual}(X)
    :=\sum_h\log\frac{w(bm(t_h(Y)))}{w(12b)}
      &\ge\mathcal R_A(X^O)-C|I|.                                   \tag{10}
 \end{aligned}
$$
The first estimate is a sum of absolute derivatives over the varied links. For the second, every summand on the left is nonnegative, even at zero mean. Except for $O(|I|)$ stencils the terms read by $\mathscr H_A$ agree exactly, since all repairs and replaced links lie inside $I$. The right summands on the remaining stencils are bounded by §3. This is where the use of a normalized radial rule needs care. A uniform derivative bound on the exact log normalizer at arbitrary mean is neither used nor true at the same scale.


## 5. Averaging and integration

Average (9) over the $L$ choices of $j$. Using $2|uv|\le |u|^2+|v|^2$ in the pair terms gives a common penalty $\sum_f z_f|X_f|^2$ with
$$
                     0\le z_f\le C/L,\qquad
                       \sum_f z_f\le C L^3 n_* .                    \tag{11}
$$
The distances to $D_*$ are 1-Lipschitz. Thus each pair is separated by at most $d(f,g)$ cuts. The first bound follows by summing the exponential times this distance from $f$. For the second, first sum at each cut by the displacement path argument of (4), then apply (8). The coefficients depend only on the discrete sets.

Choose $L$ so $C/L<\min(\epsilon/4,h/4)$, where $h$ is the common lower Hessian bound in (2) for (6). Take $C e^{-s_2 L}\le\epsilon/4$ as well. Allocate the common penalty according to whether a link is in $I_j$ or $O_j$ at each cut. All of $T$ is in every $I_j$ and each of its squared displacements is at least $r^2/4$. Thus for $c>0$ independent of $L$,
$$
 \Delta(X)\ge c n_*+\frac1L\sum_{j=L}^{2L-1}
       \left\{\frac\epsilon2\sum_{f\in I_j}|X_f|^2
           +F_{O_j}(X)-\sum_{f\in O_j}z_f|X_f|^2\right\}.             \tag{12}
$$
For example $c=\min(\epsilon/2,\epsilon r^2/16)$ works. Multiplication by $b$ leaves a term proportional to $b$ only in the actual energy comparison and the desired suppression. In particular the last tail in (9) was absorbed **before** multiplication.

Take the exponential with minus sign and apply Jensen to the average in (12). At each cut use (10). Drop the restrictions and the compact factors in the interior, keeping $\chi$ on all exterior vectors. The inequalities need hold only where the original restrictions were satisfied. The bounds on the enlarged integration sets follow after the variables have separated. Relative to $\mathcal N_b$, the remaining integral per interior vector is bounded by
$$
               \int e^{-\epsilon |y|^2/2}\frac{d^3y}{(2\pi)^{3/2}}
                          =\epsilon^{-3/2},
$$
using $J\le1$ and enlarging to all of $\mathbb R^3$. The exterior integral is $Z_{O_j}$ with additional exponent $\sum_{f\in O_j}z_f|y_f|^2$. The common constant factor is $\exp[-D(U(0))-\mathcal R_A(0)]$.

By (3) and (11) the last exponent costs at most $C L^3 n_*$ in the log. Further, with the active sets understood inside $A$,
$$
              \log Z_{O_j}
                 \le\log Z_A-\log Z_{I_j\cap A}
                                      +C|\partial I_j|.               \tag{13}
$$
Equations (8) and (3) now give (1) after taking the average. In (13) the boundary of the ambient cut suffices even if $A$ has many holes. An edge along the boundary of a hole need not be counted unless it separates opposite sides of that cut in the ambient lattice. The estimate works also if all cells are excised. With no marked or exceptional links all the steps are identities on the full compact term. In that case $F_A$ is the true classical change and the linear term vanishes by stationarity.

This argument uses no estimate on the smallest eigenvalue of the Hessian with arbitrary rough background links in its stencil. The coercivity for large displacements comes from the deterministic comparison for the *entire* cut input. Inserting a separate regional inequality without this comparison would require boundary data that a global variational lower bound alone does not supply.

## 6. A more general incoming correction

For the use of (1) with errors known only on a regular neighborhood we give the precise variant. Keep $D$ as above and add a sum $\mathcal F(U)=\sum_y f_y^\#(U)$. Assume the following.

* On a common regular domain the translated $f_y$ are uniformly bounded with first and second derivative arrays summable with an exponential in the maximum distance from $y$ of the slots. They and their first derivatives agree up to $Ce^{-s d}$ in the inner half of a common regular cube of radius $d$ when evaluated on two regular completions. For this conclusion one may instead assume the corresponding continuity when the inputs are exponentially close there.
* At general fields use bounded regular completions at $y$ on the largest admissible centered cube (or zero if none). They agree with the original links on that cube. The choice may use a fixed common cap on radii. Use the same convention under all comparisons with that cap. One such construction clamps the arguments to a cube on the cover, sending an edge crossing the boundary to the corresponding boundary edge or to identity if collapsed. The clamp preserves plaquette bounds. Use a fixed quiet threshold well within the regular domain, chosen before decreasing $\tau,r$.

In $\Psi_A$ replace the new tilt by
$$
       \sum_{y\ {\rm active}}
           f_y(\text{fixed clamped completion of }U(t y_{\rm vec}^A))
$$
where $y_{\rm vec}$ denotes all fluctuation vectors. Here the bases are outside a fixed extra collar of $A^c$ and the cube radius is a small fixed fraction of the distance from the projected base to $A^c$, capped as above. If $A^c$ is empty use the entire field or the common cap. The radii are independent of the integrated vectors. All these arguments are regular by §3. Subtract the same sum at zero in $\Psi_A$ and add it to $\mathcal J_A$. The derivative bounds in (2) are preserved. Indeed clamping cannot increase distances of slots from their base. Multiplicities for a repeated edge are already counted by the sums over the original slots. Exponential summation over the bases gives the Hessian row estimate after rescaling.

For (10), sites projecting inside $I_j$ and in a fixed enlargement cost $C|I_j|$ by boundedness. At the others the actual and prescribed completions agree on the smaller of the common cap and a cube of radius a fixed fraction of the distance to $I_j$. All faces there have the regular margin and the exterior arguments agree. If the cap is the smaller, both use the same clamped cube there. Otherwise the difference is exponentially small in that distance. Summation costs at most $C|\partial I_j|$ by summing the exponential from boundary witnesses. With empty $I_j$ use agreement on the full quiet field. This proves the variant without differentiating the input decision about its largest admissible cube.

## 7. Interpreting the result

With fixed $L$ take $b$ large as in §1. Summing (1) over all $T$ and input marks at fixed output gives at most
$$
    \mathcal N_b \exp[-b\mathcal B_{i+1}-\mathcal J_A
                             -c b|\Gamma'|/2+C M e^{-c b/2}].          \tag{14}
$$
This uses at most $49M$ free vector labels and $16M$ input mark labels, with product upper bounds. If there must be a specified set of choices, keep their factors before summing the others. The $C M e^{-c b/2}$ is an upper bound, **not** an identified vacuum density common to two shapes. For example the ratio of positive weights $1+e^{-c b}g(V_p)$ and 1 at each cell, with $0\le g\le1$ nonconstant on regular fields, obeys the same scalar upper bound and changes the action. Its log cannot be replaced by a field-independent constant to error $o(M e^{-c b})$ uniformly at all prescribed fields. Also, when $M$ grows faster than $e^{c b/2}$, (14) need not be a small relative error.

Thus the surface estimate removes the bulk determinant mismatch in (Q-2b) **at a prescribed step**, including all nonlinear regular factors. To iterate to exponential accuracy one must retain and transport the local contributions from disconnected choices, with the true reference normalization. The example radii and values of $\epsilon$ in MH1AA cannot be used as certified constants of (1). The large fixed exterior radius, the displacement reserve and the later cut width are successive choices. The bound does not prove convergence of an assumed full word expansion for the quantum remainder.

