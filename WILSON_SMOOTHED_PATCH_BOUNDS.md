# Closing three smoothing estimates on successively larger open cubes

29 December 2026 · Proof for review · [Notation and tests](WILSON_SIGNED_PATCH_ROWS.md) · [Transport comparison](WILSON_PATH_INSERTION.md)

## 1. Result and curvature recurrence

With [the setting (1) and the three quantities (3)](WILSON_SIGNED_PATCH_ROWS.md) we have, uniformly through the walls of the patch,
$$
             F_p(P)+A_p(P)\le C_p,\qquad Q_p(P)\le C_p\ell^C.        \tag{1}
$$
The number of fixed-scale enlargements allowed by the period constant can be chosen depending on $\sigma$, independently of the fixed moment order. Throughout $x=gL\le C B^{-\sigma}$.

Take $P^+$ a fixed sufficiently large concentric enlargement of $P$. We first prove
$$
        F_p(P)\le C_p+C_p\ell^C x
                      \big(1+F_q(P^+)+A_q(P^+)\big).              \tag{2}
$$
Use one orientation $\mu\nu$ at a time with $\mu$ as time. Split the tested $\nu$ links into the two parities on a spectator coordinate, for each calculation reserving those of the opposite parity and both other spatial directions for paths. Take a common spatial root on the reserved parity. In each slice first walk along $\nu$, then along the other two spatial coordinates, each monotonically to its desired coordinate. The time prefix on a common line can start at the earliest tested time. All paths, their midpoint alternatives and the interior stencils at tested faces can fit in $P^+$, with fixed room, even at a wall of $P$.

By [the many-step estimate (2)](WILSON_TIME_TRANSPORTED_CURVATURE.md#2-paths-of-untested-links) with [the deterministic attenuation correction](WILSON_QUIET_PATHS.md#3-correcting-the-auxiliary-attenuation), the sum $\sum_i w_i P_i F_i^+$ transported by these **noiseless normalized midpoint** paths has norm at most $C_p r^{-2}$. Indeed $g^2 L=o(1)$ keeps the deterministic factors bounded, so the squared weight budget is $O(r^{-4})$ and the periodic cost is bounded by the stated time margin. The transverse slots along each single path are distinct. The replacement error in the corrected conditional mean costs $O_p(g^4 L)\le C_p r^{-2}$ even at the new sizes. The properties of the attenuation used here are single-slot estimates, and the chord bounds on the two inputs follow from the current chart. Overlap between paths is immaterial. Rotations common to a sum can be changed without changing its norm.

Use [the transport estimate (1)](WILSON_PATH_INSERTION.md#1-comparison-of-frames) first to remove the paths in $P^+$, and then, with both frames rerooted together in the intersection, to pass from $P^+$ to $P$. Multiplying by $r^2$ and adding the two parity parts proves (2). The larger cube in the second comparison is the working cube, so that only its quantities occur on the right.

## 2. Adjoints for potentials up to the walls

Let $O_i=r_i(r_i^+)^{-1}$, using a common root $o$ in $P$. In the open inverse $a=T da$ on $P$ expand $da=F+g Q_{\rm loc}+O_p(g^2)$ as in [the row argument (4)](WILSON_SIGNED_PATCH_ROWS.md#2-three-quantities-to-be-estimated). The nonlinear contribution at any $l$ costs at most $C_p(g\ell Q_p(P)+g^2 L)$ by dyadic shells of $K_3(l,i)$.

For $F_i=O_i F_i^+$ apply [the comparable force (1)](WILSON_COMPARABLE_FORCE.md#1-formula) to every $F_i^+$ of $P$ in the enlarged chart. Moving $O_i$ inside each adjoint has cost $C_p(g^2+gx K_2(i,o))$ per $i$ by [the two-frame self derivative (2) and its correction](WILSON_PATH_INSERTION.md#2-derivative-on-the-same-transport). The same estimate holds with $O_i$ in place of $I-O_i$, by linearity. After multiplication by $T$ the cost is at most $C_p(g^2 L+g x)$ by bounded $K_3*K_2$. For each component with color index $\alpha$ we obtain
$$
 \begin{aligned}
 a_l^\alpha&=\delta V_l^\alpha+E_l^\alpha,\\
 V_l^\alpha&=\sum_{i,h} T(l,i)(O_i)_{\alpha h} V^+_{i,u_h},\\
 \|E_l^\alpha\|_p&\lesssim_\ell L^{-1}\left(
       1+F_q(P^+)+x^2 A_q(P^+)+x Q_q(P)\right).                    \tag{3}
 \end{aligned}
$$
Here $u_h$ denotes the color basis and the last bound uses the absolute row sum $C L$ of $T$ on the force residual including the terminal. All cutoff changes use the earlier negligible-error convention. This is an unconditional estimate. The velocities in (3) can reach outside $P$.

## 3. The quadratic recurrence

We claim
$$
     Q_p(P)\lesssim_\ell
                 1+F_q(P^+)+x^2 A_q(P^+)+x Q_q(P).                 \tag{4}
$$
For a component $Y$ of $\sum_l w_l\,a_l\times a_{j(l)}$ use (3) on the first log in one factor of $\mathbb E Y^{2n}$. The residual is bounded by the right side of (3) in sufficiently high moments, up to constants for the other log. The moving entries of the combined insertion for $a_l$ have bounds
$$
       C_p K_2(l,e) \quad\text{from the leading part},\qquad
       C_p g K_1(l,e)\quad\text{from the correction}.
$$
These are the absolute convolutions of $K_3$ with $K_3$ and $K_2$, respectively. The second is at most $C_p x K_2(l,e)$.

When the derivative hits $a_{j(l)}$ in that same factor, only links $e$ in $P$ contribute. For the leading entry at $i,h$ the first vector in the cross product is $O_i u_h$ and the leading derivative is $P_1(j(l),e)O_e u_h$. It is enough to estimate $O_e-O_i$, at cost $C_p g(1+|i-e|_\infty)$ by a path in the common cube. The resulting sum costs at most
$$
   C_p g\sum_{i,e}K_3(l,i)K_2(i,e)K_4(j(l),e)
           \le C'_p g \sum_e K_1(l,e) K_4(j(l),e)\le C''_p g.
$$
The leading derivative paired with the correction costs at most the same order by its $g K_1$ bound. For the derivative remainder use the rooted bound $C_p g\ell(K_3(j(l),e)+K_3(o,e))$ against $C_p K_2(l,e)$, with total cost $O_{p,\ell}(g)$. These estimates hold at the walls and are bounded by $C_p\ell^C/r$ at the test scale.

The partner term has first coefficient at $e$ bounded by $C_p\sum_l |w_l|K_2(l,e)\le C'_p/r^2$ in fixed moments. The sum over $e$ of the norms of $D_eY$ costs $C_p\ell^C$ by the rooted derivative rows. The moment inequality proves (4) after multiplication by $r$ and use of $r\le C L$.

## 4. Finite iteration

Put $M_p(P)=1+F_p(P)+A_p(P)+Q_p(P)$. By [the potential row inequality (4)](WILSON_SIGNED_PATCH_ROWS.md#2-three-quantities-to-be-estimated),
$$
          A_p(P)\le C_p(1+F_p(P)+x\ell Q_p(P)).
$$
Use (2) on $P$ in this inequality. Also use (2) on $P^+$ for the $F_q(P^+)$ on the right of (4). This gives, increasing $q$ as necessary,
$$
        M_p(P)\le C_p\ell^C
                \left(1+x\max_{P'\in\{P,P^+,P^{++}\}}M_q(P')\right).
                                                                    \tag{5}
$$
The same inequality holds on any of the enlarged cubes with changed fixed constants. Choose an integer $N>2/\sigma$. Iterate (5) exactly $N$ times. Only $2N$ successive enlargements are needed. Every moment order reached is finite and independent of $B$. The final term costs at most $C_p\ell^C x^N L^2=O(1)$ by the trivial estimate from individual moments. All the other terms are bounded by powers of $\ell$. Thus $M_p(P)\lesssim_\ell1$. Apply this result also at $P^+$ and return to (2) to obtain $F_p(P)\le C_p$, since $x\ell^C=o(1)$. Returning to the potential row inequality removes the logarithms from $A_p(P)$ as well. Allow the one extra enlargement and any fixed margins in the period constant. This proves (1).

In particular the residual in the [comparable force formula](WILSON_COMPARABLE_FORCE.md#1-formula) **after** the terminal average is $O_{p,\ell}(g/L)$, and the terminal itself is $O_p(L^{-2})$. The [transport comparison](WILSON_PATH_INSERTION.md#1-comparison-of-frames) now has error $O_{p,\ell}(x r^{-2})$ in the original scale of the weights. These are local statements in the original ensemble. No uniform estimate with the boundary links prescribed arbitrarily has been used.

